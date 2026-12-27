import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s28513 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178789) (lf 90117) (lf 90117)) (node (lf 11611218085) (lf 819742003264143390) (lf 11611218085) (lf 11611218085)) (node (lf 4228341791) (lf 9298239977124063477814) (lf 4228341791) (lf 4228341791)) (node (lf 7449944167) (lf 129754184122416) (lf 7449944167) (lf 7449944167))) (node (node (lf 84122371432583) (lf 107214866432035) (lf 84122371432583) (lf 84122371432583)) (node (lf 8560118009301034107016) (lf 6862900447727854010392) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729796874309) (lf 950363984375562252) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104396091627) (lf 1153035865225297962) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731956871) (lf 819744752982736926) (lf 9731956871) (lf 9731956871)) (node (lf 16174686381) (lf 9150341752166807830558) (lf 16174686381) (lf 16174686381)) (node (lf 8191291231262545068174) (lf 1004410480183771174) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9445818464107210014896)) (node (node (lf 31337759301653) (lf 1080963973643681827) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515577) (lf 8855274917277769089064) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 1071984269629177960) (lf 1827037) (lf 1827037)) (lf 1024123))) (node (node (node (lf 1335435) (lf 3178801) (lf 1335435) (lf 1335435)) (node (lf 12282290311) (lf 1080956279210246184) (lf 12282290311) (lf 12282290311)) (node (lf 35738356228145) (lf 9298276008120105762874) (lf 35738356228145) (lf 35738356228145)) (node (lf 66527500754985) (lf 12751192124) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7379382255801213173892) (lf 100065222246435) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304007577771) (lf 837764098891923480) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262138234951729288) (lf 1004417075643023374) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9298240007368015970476) (lf 1062947375842558002) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 97316511015049) (lf 1135014319085289502) (lf 97316511015049) (lf 97316511015049)) (node (lf 132504104607889) (lf 8855256897381701435422) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178595533) (lf 1071979318270083114) (lf 132505178595533) (lf 132505178595533)) (lf 8389599349)) (node (node (lf 7969822186296669536392) (lf 1116994970222805027) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288719513) (lf 1080963977670688822) (lf 106115288719513) (lf 106115288719513)) (node (lf 2072797) (lf 6493992579054663139336) (lf 2072797) (lf 2072797)) (lf 68727664902204))) (node (node (node (lf 10000343173) (lf 3293509) (lf 10000343173) (lf 10000343173)) (node (lf 31339370061861) (lf 927841588460765238) (lf 31339370061861) (lf 31339370061861)) (node (lf 565315) (lf 9298086864632337252424) (lf 565315) (lf 565315)) (node (lf 136904835899561) (lf 127557308317776) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476787339) (lf 131951059927107) (lf 11476787339) (lf 11476787339)) (node (lf 16040468651) (lf 7084387477402337886232) (lf 16040468651) (lf 16040468651)) (node (lf 44535388872717) (lf 14966734898) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 8560226106682844512324) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 1135014319756378152) (lf 10403094675) (lf 10403094675)) (node (lf 12416606357) (lf 7600959365160463040542) (lf 12416606357) (lf 12416606357)) (node (lf 1728659) (lf 1004407182454145074) (lf 1728659) (lf 1728659)) (lf 8121147447)) (node (node (lf 10335977612) (lf 918844288233209928) (lf 10335977612) (lf 10335977612)) (node (lf 34638710399027) (lf 1080973873275338824) (lf 34638710399027) (lf 34638710399027)) (node (lf 1925351) (lf 7674593209172499939340) (lf 1925351) (lf 1925351)) (lf 141304224751809))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (node (lf 101716168335497) (lf 1135012668878323776) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412634141899923931268) (lf 1004407179635572744) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040960235) (lf 1153018272636338212) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743109) (lf 837753098071392280) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040583311) (lf 9298059816646293913624) (lf 16040583311) (lf 16040583311)) (node (lf 8707800064226900869260) (lf 1004400584444756004) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507192107241)) (node (node (lf 1677910023) (lf 112163273670732) (lf 1677910023) (lf 1677910023)) (node (lf 31339772796967) (lf 900814494748966952) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728663) (lf 122609505796156) (lf 1728663) (lf 1728663)) (lf 66528238960696)) (node (node (lf 999903581552459918) (lf 1117024662070427760) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9224227823600260169882) (lf 9297996782744185028662) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 17181212708) (lf 7315693637) (lf 7315693637)) (lf 3350935)))) (node (node (node (node (lf 548871) (lf 3309861) (lf 548871) (lf 548871)) (node (lf 15369347237) (lf 918821195066474526) (lf 15369347237) (lf 15369347237)) (node (lf 106115691405471) (lf 8855301948771138011194) (lf 106115691405471) (lf 106115691405471)) (node (lf 6912794663) (lf 11945869362) (lf 6912794663) (lf 6912794663))) (node (node (lf 110511187370119) (lf 89620399390744) (lf 110511187370119) (lf 110511187370119)) (node (lf 1342130965958639626) (lf 7600770210677578252312) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 360328107062231048) (lf 1071979316256817164) (lf 360328107062231048) (lf 360328107062231048)) (node (lf 139104396091621) (lf 1153025970023153712) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892722831) (lf 864780749256523806) (lf 13892722831) (lf 13892722831)) (node (lf 12953460881) (lf 864785697058848798) (lf 12953460881) (lf 12953460881)) (node (lf 1712209) (lf 1071979318001647654) (lf 1712209) (lf 1712209)) (lf 9445818463007429755056)) (node (node (lf 30788003479572) (lf 1116999922186387510) (lf 30788003479572) (lf 30788003479572)) (node (lf 31339772715033) (lf 7527136365566029725736) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810587) (lf 1099008066416705644) (lf 1810587) (lf 1810587)) (lf 1007723))) (node (node (node (lf 1089541) (lf 3309873) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 102266125287482) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738289111088) (lf 9150485886046581620800) (lf 35738289111088) (lf 35738289111088)) (node (lf 66528037642281) (lf 16375513148) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7379454317793767399556) (lf 102265521307706) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390243469) (lf 927836091439497240) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302231115) (lf 14966489108) (lf 5302231115) (lf 5302231115)) (node (lf 7584211051) (lf 7674728341350577111096) (lf 7584211051) (lf 7584211051))) (node (node (lf 114910844559501) (lf 819747502097350696) (lf 114910844559501) (lf 114910844559501)) (node (lf 11289920813158002606098) (lf 7379535385880762466334) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 132505178595473) (lf 122607358148656) (lf 132505178595473) (lf 132505178595473)) (lf 139104933028083)) (node (node (lf 2080595987) (lf 900825483422728227) (lf 2080595987) (lf 2080595987)) (node (lf 136901614297241) (lf 900822191598796858) (lf 136901614297241) (lf 136901614297241)) (node (lf 876645) (lf 8560036922513145774088) (lf 876645) (lf 876645)) (lf 1153060609606975724))) (node (node (node (lf 11074117765) (lf 3195235) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999397) (lf 864793392700719162) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630403) (lf 9298239989218691383372) (lf 1630403) (lf 1630403)) (node (lf 136904835670185) (lf 17181573200) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1155085) (lf 136352529252472) (lf 1155085) (lf 1155085)) (node (lf 12819243151) (lf 8855274908481676066840) (lf 12819243151) (lf 12819243151)) (node (lf 486432745389113356) (lf 14966833214) (lf 486432745389113356) (lf 486432745389113356)) (node (lf 62129856946257) (lf 1153055658179723332) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1677893651) (lf 107214598930486) (lf 1677893651) (lf 1677893651)) (node (lf 16443138197) (lf 7600977379558972555294) (lf 16443138197) (lf 16443138197)) (node (lf 950292) (lf 122607895019576) (lf 950292) (lf 950292)) (lf 16712130803)) (node (node (lf 120956615032972) (lf 1080973874818842696) (lf 120956615032972) (lf 120956615032972)) (node (lf 34638576115755) (lf 1080976072298594380) (lf 34638576115755) (lf 34638576115755)) (node (lf 1925315) (lf 7674674273965792755724) (lf 1925315) (lf 1925315)) (lf 1157563659344281792))) (node (node (node (lf 11208351879) (lf 3342703) (lf 11208351879) (lf 11208351879)) (node (lf 97318121808009) (lf 1117002668415320136) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302198343) (lf 1071979315988381704) (lf 5302198343) (lf 5302198343)) (node (lf 16846250155) (lf 1153049058962374692) (lf 16846250155) (lf 16846250155))) (node (node (lf 11610988677) (lf 900809545872900120) (lf 11610988677) (lf 11610988677)) (node (lf 1071961176731369614) (lf 9150512885654113337368) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1695823) (lf 1004410480049553444) (lf 1695823) (lf 1695823)) (lf 132507192074449)) (node (node (lf 10268893331) (lf 136352529481848) (lf 10268893331) (lf 10268893331)) (node (lf 4353710855362368028694) (lf 1116987276863143976) (lf 4353710855362368028694) (lf 4353710855362368028694)) (node (lf 2023623) (lf 134155384815676) (lf 2023623) (lf 2023623)) (lf 141303956283577)) (node (node (lf 319523) (lf 711652313672171544) (lf 319523) (lf 319523)) (node (lf 1423205656265465914) (lf 8855301946572114755638) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6778560549) (lf 114360350015526) (lf 6778560549) (lf 6778560549)) (lf 3293449)))) (node (node (node (node (lf 1106053) (lf 3227943) (lf 1106053) (lf 1106053)) (node (lf 10847144912192706764834) (lf 1134993977180651550) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12819325111) (lf 8855337977568157040698) (lf 12819325111) (lf 12819325111)) (node (lf 15638257831) (lf 12348522552) (lf 15638257831) (lf 15638257831))) (node (node (lf 110510650499205) (lf 89620802043934) (lf 110510650499205) (lf 110510650499205)) (node (lf 15772000427) (lf 774711505085333528) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035269) (lf 1004392886386851854) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104396091565) (lf 8707800048277673082928) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671480967) (lf 900806791725080606) (lf 10671480967) (lf 10671480967)) (node (lf 97318390276241) (lf 1080958479173025822) (lf 97318390276241) (lf 97318390276241)) (node (lf 5436465225) (lf 1004400584847409194) (lf 5436465225) (lf 5436465225)) (lf 549504033510809650)) (node (node (lf 84122774184073) (lf 878307492936286266) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524816023593) (lf 9150485872852442087464) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056403) (lf 76974940848136) (lf 2056403) (lf 2056403)) (lf 16980598971))) (node (node (node (lf 4630585349) (lf 3227955) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 113261241565262) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197695665) (lf 9298077853035035983936) (lf 141300197695665) (lf 141300197695665)) (node (lf 108807456308923179341512744) (lf 127556100358206) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2885787659) (lf 105562780491840) (lf 2885787659) (lf 2885787659)) (node (lf 792728653582860428) (lf 6863008534118911098904) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15772262603) (lf 1004399483859370004) (lf 15772262603) (lf 15772262603)) (node (lf 7584211023) (lf 1062953972912341052) (lf 7584211023) (lf 7584211023))) (node (node (lf 7674638247921714299016) (lf 878307491728326696) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12282388627) (lf 9297996769550045495326) (lf 12282388627) (lf 12282388627)) (node (lf 132505178546321) (lf 950373882396278832) (lf 132505178546321) (lf 132505178546321)) (lf 16980582645)) (node (node (lf 1269907) (lf 918839888039215168) (lf 1269907) (lf 1269907)) (node (lf 12416524441) (lf 1116994973712973882) (lf 12416524441) (lf 12416524441)) (node (lf 876611) (lf 7674728314962298044424) (lf 876611) (lf 876611)) (lf 1153060609204256988))) (node (node (node (lf 13221798021) (lf 3342691) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128457) (lf 1080966174814896186) (lf 57727649128457) (lf 57727649128457)) (node (lf 55530505183301) (lf 14966390792) (lf 55530505183301) (lf 55530505183301)) (node (lf 9150634525732254580904) (lf 17181818990) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1207006482449645572) (lf 734173610880778264) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11476983951) (lf 7527136356769936703512) (lf 11476983951) (lf 11476983951)) (node (lf 121510062301381) (lf 15571083368) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856716849) (lf 9003074071839315427408) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268876947) (lf 107214867365946) (lf 10268876947) (lf 10268876947)) (node (lf 16443023509) (lf 9150512888952648220702) (lf 16443023509) (lf 16443023509)) (node (lf 7919419414) (lf 1044957721445335096) (lf 7919419414) (lf 7919419414)) (lf 16577781943)) (node (node (lf 17044175241230) (lf 1135017070347386952) (lf 17044175241230) (lf 17044175241230)) (node (lf 4501284810151336165402) (lf 1117024660526923888) (lf 4501284810151336165402) (lf 4501284810151336165402)) (node (lf 1597603) (lf 114358739402766) (lf 1597603) (lf 1597603)) (lf 1157563659344281792))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447385737) (lf 1080977169931173966) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512007) (lf 14966423564) (lf 13490512007) (lf 13490512007)) (node (lf 68726792478797) (lf 8560118003799113007142) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1171471) (lf 1080953530968047640) (lf 1171471) (lf 1171471)) (node (lf 62126769446953) (lf 774711505487986718) (lf 62126769446953) (lf 62126769446953)) (node (lf 61028197523471) (lf 1099000915631702052) (lf 61028197523471) (lf 61028197523471)) (lf 132507057856721)) (node (node (lf 10671546515) (lf 138551552737404) (lf 10671546515) (lf 10671546515)) (node (lf 101717107859607) (lf 7379517376979811090472) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711885001) (lf 1044957721847988286) (lf 16711885001) (lf 16711885001)) (lf 141303956054201)) (node (node (lf 1368227) (lf 864774701003046936) (lf 1368227) (lf 1368227)) (node (lf 35738356244535) (lf 7600959378354602573878) (lf 35738356244535) (lf 35738356244535)) (node (lf 15638241445) (lf 104465013653546) (lf 15638241445) (lf 15638241445)) (lf 3293453)))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 1597573) (lf 1597573)) (node (lf 11342766215) (lf 864783497096069160) (lf 11342766215) (lf 11342766215)) (node (lf 864796144299327646) (lf 8855364999165921312826) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 9076870068535266164902) (lf 127555697705016) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 110511187435657) (lf 92368640958504) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772115115) (lf 7379454317788934766616) (lf 15772115115) (lf 15772115115)) (node (lf 128107132035209) (lf 1004403881503293454) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127393965) (lf 1153049059767681072) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7600770206283894702214) (lf 927848736225869854) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 132503030833297) (lf 7084369466302363254814) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843418185) (lf 1004410480452206634) (lf 62127843418185) (lf 62127843418185)) (lf 2007157)) (node (node (lf 119309428007061) (lf 900827140340645946) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953526455) (lf 864791195556511798) (lf 12953526455) (lf 12953526455)) (node (lf 2056347) (lf 127552476479496) (lf 2056347) (lf 2056347)) (lf 2072701))) (node (node (node (lf 2483200005) (lf 3244349) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128487) (lf 837769595913191478) (lf 57727649128487) (lf 57727649128487)) (node (lf 140750441922736) (lf 9298276011418640646208) (lf 140750441922736) (lf 140750441922736)) (node (lf 136904835915977) (lf 127556503011396) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403029131) (lf 112163273441356) (lf 10403029131) (lf 10403029131)) (node (lf 1062946280693858444) (lf 7600878297068635340824) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1679437) (lf 14966620196) (lf 1679437) (lf 1679437)) (node (lf 16175194347) (lf 140753326932028) (lf 16175194347) (lf 16175194347))) (node (node (lf 1204243) (lf 1080971124227833896) (lf 1204243) (lf 1204243)) (node (lf 102816619585683) (lf 8855301933377975222302) (lf 102816619585683) (lf 102816619585683)) (node (lf 1080978823360086160) (lf 1071979318672736304) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2023543)) (node (node (lf 10671579275) (lf 1080971125838446656) (lf 10671579275) (lf 10671579275)) (node (lf 136902151184553) (lf 927847087897952320) (lf 136902151184553) (lf 136902151184553)) (node (lf 1925349) (lf 101164465455116) (lf 1925349) (lf 1925349)) (lf 8188182590))) (node (node (node (lf 4764803079) (lf 3309929) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402149) (lf 918839886764146752) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681079912863791333380) (lf 1004399483054063624) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449976939) (lf 8560036937906308562980) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787531) (lf 819744752580083736) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040419471) (lf 9298023787849274884120) (lf 16040419471) (lf 16040419471)) (node (lf 130305886822541) (lf 2097363) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129454063665) (lf 9003074085033454960744) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268876933) (lf 107215270019136) (lf 10268876933) (lf 10268876933)) (node (lf 134152365310100) (lf 9298275992726942973982) (lf 134152365310100) (lf 134152365310100)) (node (lf 2023641) (lf 140751649833016) (lf 2023641) (lf 2023641)) (lf 66528306077753)) (node (node (lf 279240221072211982) (lf 1135019269370642508) (lf 279240221072211982) (lf 279240221072211982)) (node (lf 1126004372998078634) (lf 7527109351664846848054) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852597349) (lf 127553281785876) (lf 7852597349) (lf 7852597349)) (lf 3227907))) (node (node (node (lf 22541666164741) (lf 107212584542232) (lf 22541666164741) (lf 22541666164741)) (node (lf 6789194545579406164104) (lf 1135043455203901560) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8486430125394151096454) (lf 1004399483322499084) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110016824881924623630630988) (lf 1153049059096592422) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 87420906365067) (lf 1135014318682636312) (lf 87420906365067) (lf 87420906365067)) (node (lf 167133284139057) (lf 7379454321087469649950) (lf 167133284139057) (lf 167133284139057)) (node (lf 495439944778039310) (lf 1004400584578973734) (lf 495439944778039310) (lf 495439944778039310)) (lf 141303419314385)) (node (node (lf 12282159239) (lf 878307492667850806) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 9150404808059149271080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007691) (lf 1062972120760156228) (lf 1007691) (lf 1007691)) (lf 9187586568371679461560)) (node (node (lf 1315073083908046852) (lf 1116976280136253464) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 4362592311) (lf 8855355989767643299894) (lf 4362592311) (lf 4362592311)) (node (lf 16443547845) (lf 101166881374256) (lf 16443547845) (lf 16443547845)) (lf 3244303))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 155653) (lf 155653)) (node (lf 11342749829) (lf 837756401773658142) (lf 11342749829) (lf 11342749829)) (node (lf 4228309023) (lf 9298276005921082507318) (lf 4228309023) (lf 4228309023)) (node (lf 7047274567) (lf 130853695766576) (lf 7047274567) (lf 7047274567))) (node (node (lf 92918464454791) (lf 113262784528419) (lf 92918464454791) (lf 92918464454791)) (node (lf 1400875) (lf 7084261376612771282968) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 1004407179904008204) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057873069) (lf 1153049059365027882) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113809185431687) (lf 878301993499017246) (lf 113809185431687) (lf 113809185431687)) (node (lf 12953460905) (lf 9297915704756752678942) (lf 12953460905) (lf 12953460905)) (node (lf 8781650092566125297806) (lf 1004417077253636134) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8892402629997261095088)) (node (node (lf 31337759301641) (lf 1080963977066709046) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737953558569) (lf 9150422822457658785832) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810643) (lf 1099005867393450088) (lf 1810643) (lf 1810643)) (lf 8389615731))) (node (node (node (lf 1597579) (lf 3211569) (lf 1597579) (lf 1597579)) (node (lf 15503646887) (lf 1116985076229275688) (lf 15503646887) (lf 15503646887)) (node (lf 35738222010417) (lf 7527172407557188288576) (lf 35738222010417) (lf 35738222010417)) (node (lf 62129454227529) (lf 13153894460) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7379454313395251101828) (lf 100066498052150) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 95119232770189) (lf 864785696656195608) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560262142083443769480) (lf 1044957718626762766) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9298226494919463764140) (lf 8707718984583891894322) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114908697059465) (lf 94569275613224) (lf 114908697059465) (lf 114908697059465)) (node (lf 8855301943827363070096) (lf 9150404802561591132190) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 114912858316945) (lf 140752455024682) (lf 114912858316945) (lf 114912858316945)) (lf 8121131109)) (node (node (lf 972878684850667656) (lf 1116994970222878778) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 136902151184567) (lf 1116992774689718326) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827023) (lf 8560027915313891016712) (lf 1827023) (lf 1827023)) (lf 141304224768237))) (node (node (node (lf 11074084997) (lf 3342661) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 1080963975791640630) (lf 26940786647049) (lf 26940786647049)) (node (lf 581699) (lf 9298239987019668127816) (lf 581699) (lf 581699)) (node (lf 136905372803273) (lf 129756331606096) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476885643) (lf 131954482741360) (lf 11476885643) (lf 11476885643)) (node (lf 12819243175) (lf 7379535382582227583000) (lf 12819243175) (lf 12819243175)) (node (lf 59928551661581) (lf 14161477688) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080995317913796814) (lf 1153035866970128452) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12013707411) (lf 100067101294627) (lf 12013707411) (lf 12013707411)) (node (lf 16443187379) (lf 8855337962174994251806) (lf 16443187379) (lf 16443187379)) (node (lf 7852302357) (lf 1004410480989077554) (lf 7852302357) (lf 7852302357)) (lf 974963)) (node (node (lf 120956615032972) (lf 927851485340483656) (lf 120956615032972) (lf 120956615032972)) (node (lf 34638710399019) (lf 1117002670294368328) (lf 34638710399019) (lf 34638710399019)) (node (lf 1990887) (lf 1153014972490792972) (lf 1990887) (lf 1990887)) (lf 141304224686273))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160359) (lf 918844284810657864) (lf 128105521160359) (lf 128105521160359)) (node (lf 1026930679425286276) (lf 1004417075240370184) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726091) (lf 8560118002699601379364) (lf 15906726091) (lf 15906726091))) (node (node (lf 11611021453) (lf 878304192119652376) (lf 11611021453) (lf 11611021453)) (node (lf 855780697633505422) (lf 8855355973274968883224) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8707854109071898132620) (lf 1004403882979688484) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 141303419363565)) (node (node (lf 3691192343) (lf 113262785298510) (lf 3691192343) (lf 3691192343)) (node (lf 34638441930791) (lf 918828893258481704) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827015) (lf 127558314950716) (lf 1827015) (lf 1827015)) (lf 141303956300009)) (node (node (lf 999903581552427150) (lf 1135039058432458864) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 68723839311931) (lf 7379562420672666271798) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693605) (lf 97867675353126) (lf 7315693605) (lf 7315693605)) (lf 3178761)))) (node (node (node (node (lf 548875) (lf 3326245) (lf 548875) (lf 548875)) (node (lf 8412490009117514285188) (lf 927828394321231902) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575607) (lf 9150449853951027707962) (lf 12953575607) (lf 12953575607)) (node (lf 16040927463) (lf 104465550524466) (lf 16040927463) (lf 16040927463))) (node (node (lf 110512261111943) (lf 83572547936280) (lf 110512261111943) (lf 110512261111943)) (node (lf 10994736881380117200906) (lf 8855148807692109463576) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 468418346611163144) (lf 1099000914021089292) (lf 468418346611163144) (lf 468418346611163144)) (node (lf 132507057823949) (lf 7674728336952530599984) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671480971) (lf 878307491057238046) (lf 10671480971) (lf 10671480971)) (node (lf 16174817457) (lf 900814494077878302) (lf 16174817457) (lf 16174817457)) (node (lf 44535523156041) (lf 1099000915765919782) (lf 44535523156041) (lf 44535523156041)) (lf 1990771)) (node (node (lf 252215324504653832) (lf 1135007172595253302) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 66524279136297) (lf 8855301938875533361192) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827019) (lf 140753327874156) (lf 1827019) (lf 1827019)) (lf 1007675))) (node (node (node (lf 872488965) (lf 3326257) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 105564660170816) (lf 1384489) (lf 1384489)) (node (lf 35738154893360) (lf 9298059838636526469184) (lf 35738154893360) (lf 35738154893360)) (node (lf 62129453998121) (lf 2097212) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1138699) (lf 102264245608506) (lf 1138699) (lf 1138699)) (node (lf 130304007577765) (lf 1080958478770372632) (lf 130304007577765) (lf 130304007577765)) (node (lf 5167996939) (lf 1004392886789505044) (lf 5167996939) (lf 5167996939)) (node (lf 62129856929871) (lf 1153029269094957112) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 114910844559497) (lf 819747495654899752) (lf 114910844559497) (lf 114910844559497)) (node (lf 11289920815357025861650) (lf 7527109338470707314718) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 132505178579145) (lf 1004407182319927344) (lf 132505178579145) (lf 132505178579145)) (lf 16712114419)) (node (node (lf 2080595979) (lf 900825489529700416) (lf 2080595979) (lf 2080595979)) (node (lf 12953526441) (lf 918836590108311610) (lf 12953526441) (lf 12953526441)) (node (lf 942181) (lf 8560081958509419560968) (lf 942181) (lf 942181)) (lf 1153060609606975708))) (node (node (node (lf 13221601413) (lf 3228003) (lf 13221601413) (lf 13221601413)) (node (lf 57727112224777) (lf 900822189719748666) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663171) (lf 1004379691844468744) (lf 1663171) (lf 1663171)) (node (lf 9150666052579048063176) (lf 130857453863016) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 147335430619140) (lf 138548129792067) (lf 147335430619140) (lf 147335430619140)) (node (lf 16040583345) (lf 9150422813661565763608) (lf 16040583345) (lf 16040583345)) (node (lf 486431095920295948) (lf 14966882372) (lf 486431095920295948) (lf 486431095920295948)) (node (lf 62129856946225) (lf 8707908152260916215888) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1677893637) (lf 102266124582947) (lf 1677893637) (lf 1677893637)) (node (lf 12416491669) (lf 8855355976573503766558) (lf 12416491669) (lf 12416491669)) (node (lf 974919) (lf 1004407182856798264) (lf 974919) (lf 974919)) (lf 16712130791)) (node (node (lf 14765162636) (lf 1117002669690388552) (lf 14765162636) (lf 14765162636)) (node (lf 2287666513556575436826) (lf 1135019267827138636) (lf 2287666513556575436826) (lf 2287666513556575436826)) (node (lf 1925283) (lf 1153022669072302092) (lf 1925283) (lf 1925283)) (lf 141304157634752))) (node (node (node (lf 13355835527) (lf 3195253) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289445) (lf 1135017066924834888) (lf 128104984289445) (lf 128104984289445)) (node (lf 6912860231) (lf 1099000913752653832) (lf 6912860231) (lf 6912860231)) (node (lf 9224444023324234301610) (lf 6789194543922755797030) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13758472325) (lf 900827138058944536) (lf 13758472325) (lf 13758472325)) (node (lf 1071961176731336846) (lf 9150666008041444212760) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 61028331806735) (lf 1044957720103157796) (lf 61028331806735) (lf 61028331806735)) (lf 132507192074417)) (node (node (lf 10671562903) (lf 138550008840227) (lf 10671562903) (lf 10671562903)) (node (lf 105015777091763) (lf 1135001675372658728) (lf 105015777091763) (lf 105015777091763)) (node (lf 1630359) (lf 17181696060) (lf 1630359) (lf 1630359)) (lf 136905641238713)) (node (node (lf 352291) (lf 94568201715736) (lf 352291) (lf 352291)) (node (lf 173731159187514) (lf 9150449851752004452406) (lf 173731159187514) (lf 173731159187514)) (node (lf 15906709733) (lf 17181229094) (lf 15906709733) (lf 15906709733)) (lf 3178765)))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 1138821) (lf 1138821)) (node (lf 10847144904496058220550) (lf 94569275457576) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 105015911309471) (lf 9150485882748046737466) (lf 105015911309471) (lf 105015911309471)) (node (lf 16040911015) (lf 104465953177656) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001325701) (lf 86871082819614) (lf 92919001325701) (lf 92919001325701)) (node (lf 102815948431499) (lf 6715371531134182948888) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912455598217) (lf 1004393985898496014) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057627309) (lf 8781587024572645507120) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113810124955783) (lf 900827138461597726) (lf 113810124955783) (lf 113810124955783)) (node (lf 132503030833321) (lf 1116987276192055326) (lf 132503030833321) (lf 132503030833321)) (node (lf 62127843434569) (lf 1004403883382341674) (lf 62127843434569) (lf 62127843434569)) (lf 16443662515)) (node (node (lf 101715094462613) (lf 900822184887795747) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524816023577) (lf 9298059825442386935848) (lf 66524816023577) (lf 66524816023577)) (node (lf 1728667) (lf 101164197019656) (lf 1728667) (lf 1728667)) (lf 16846315707))) (node (node (node (lf 1409392645) (lf 3211577) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 131952939237488) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115624272048) (lf 9298086860234290741312) (lf 106115624272048) (lf 106115624272048)) (node (lf 136905372803303) (lf 134153170223166) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885804043) (lf 107215269789760) (lf 2885804043) (lf 2885804043)) (node (lf 1062946280693907620) (lf 7084369463003828371480) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13758980235) (lf 122605479100436) (lf 13758980235) (lf 13758980235)) (node (lf 7449960527) (lf 140750239547452) (lf 7449960527) (lf 7449960527))) (node (node (lf 936845489248256140) (lf 900827139132686376) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 16308953267) (lf 7379562407478526738462) (lf 16308953267) (lf 16308953267)) (node (lf 1080978823360118984) (lf 1004417077924724784) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16712114405)) (node (node (lf 1269899) (lf 918841539252813888) (lf 1269899) (lf 1269899)) (node (lf 16711622825) (lf 1135009372222488634) (lf 16711622825) (lf 16711622825)) (node (lf 942147) (lf 1153035862943596552) (lf 942147) (lf 942147)) (lf 7986864191))) (node (node (node (lf 1105927) (lf 3178857) (lf 1105927) (lf 1105927)) (node (lf 57728185999369) (lf 1116994971833925690) (lf 57728185999369) (lf 57728185999369)) (node (lf 6778593349) (lf 1004392885984198664) (lf 6778593349) (lf 6778593349)) (node (lf 9150666052579047833768) (lf 17181868148) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 147339658502148) (lf 711652308504789016) (lf 147339658502148) (lf 147339658502148)) (node (lf 16040419495) (lf 7600923333064909127704) (lf 16040419495) (lf 16040419495)) (node (lf 130306155323589) (lf 15839518828) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722695761) (lf 1153051260938453072) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220755) (lf 105564659515427) (lf 1220755) (lf 1220755)) (node (lf 101167016476820) (lf 9298086841542593069086) (lf 101167016476820) (lf 101167016476820)) (node (lf 1777875) (lf 1062972119954849848) (lf 1777875) (lf 1777875)) (lf 1117028513516142774)) (node (node (lf 34086941048854) (lf 927853686511222860) (lf 34086941048854) (lf 34086941048854)) (node (lf 105015911276715) (lf 1135043457082949752) (lf 105015911276715) (lf 105015911276715)) (node (lf 8929278100447367282850) (lf 17181032462) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162371))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 101716705222793) (lf 1117005966950203470) (lf 101716705222793) (lf 101716705222793)) (node (lf 15503843527) (lf 1004392886252634124) (lf 15503843527) (lf 15503843527)) (node (lf 68727060930661) (lf 1153022670817132582) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 43432789794827) (lf 1080971123154092056) (lf 43432789794827) (lf 43432789794827)) (node (lf 167130062790696) (lf 6715371534432717832222) (lf 167130062790696) (lf 167130062790696)) (node (lf 495439944778072134) (lf 140752454975524) (lf 495439944778072134) (lf 495439944778072134)) (lf 132507057856689)) (node (node (lf 12282159251) (lf 837769597188259894) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 7527091329569755938856) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564270233) (lf 1062972120357503038) (lf 14564270233) (lf 14564270233)) (lf 9445854497302812360920)) (node (node (lf 1400995) (lf 900803498022076440) (lf 1400995) (lf 1400995)) (node (lf 35738356244511) (lf 8855337975369133785142) (lf 35738356244511) (lf 35738356244511)) (node (lf 16443613413) (lf 114360618450986) (lf 16443613413) (lf 16443613413)) (lf 3326221)))) (node (node (node (node (lf 1138823) (lf 3260715) (lf 1138823) (lf 1138823)) (node (lf 15503532199) (lf 900812294115098664) (lf 15503532199) (lf 15503532199)) (node (lf 1581121) (lf 9150512904345811009594) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 129754720993336) (lf 1908841) (lf 1908841))) (node (node (lf 110512261177481) (lf 107213659177000) (lf 110512261177481) (lf 110512261177481)) (node (lf 8633913990596238000266) (lf 9150341748868272947224) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769540) (lf 122605076447246) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9298240007368016167116) (lf 8781713125362212110384) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 79724190736521) (lf 1080953531370700830) (lf 79724190736521) (lf 79724190736521)) (node (lf 106114751733905) (lf 7379517371482252951582) (lf 106114751733905) (lf 106114751733905)) (node (lf 7583965261) (lf 1004417077522071594) (lf 7583965261) (lf 7583965261)) (lf 68727597867123)) (node (node (lf 828746454143238280) (lf 918841538850160698) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639145) (lf 900819992575541302) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956932425629850) (lf 129751499767816) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 68727329366077))) (node (node (node (lf 4630683653) (lf 3277117) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174537) (lf 864791193677463606) (lf 31338833174537) (lf 31338833174537)) (node (lf 1153027620231119024) (lf 7600977402648716738632) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136904835915945) (lf 129755526299716) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476770955) (lf 113259361976387) (lf 11476770955) (lf 11476770955)) (node (lf 11879669927) (lf 8855256894083166552088) (lf 11879669927) (lf 11879669927)) (node (lf 59928551710789) (lf 14966636582) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194343) (lf 1153029269497610302) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422724115) (lf 1116985077504344104) (lf 3422724115) (lf 3422724115)) (node (lf 133603213631667) (lf 9150449838557864919070) (lf 133603213631667) (lf 133603213631667)) (node (lf 1080978823225868432) (lf 1099000916437008432) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 8121147507)) (node (node (lf 12550660251) (lf 1116999922857476160) (lf 12550660251) (lf 12550660251)) (node (lf 136902151184537) (lf 1080969475228827712) (lf 136902151184537) (lf 136902151184537)) (node (lf 1990885) (lf 104463000387596) (lf 1990885) (lf 1990885)) (lf 7919747134))) (node (node (node (lf 2617368583) (lf 3342697) (lf 2617368583) (lf 2617368583)) (node (lf 101716705222823) (lf 927847086018904128) (lf 101716705222823) (lf 101716705222823)) (node (lf 112713432342661) (lf 1004400582565707784) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315742795) (lf 1153012775078117412) (lf 7315742795) (lf 7315742795))) (node (node (lf 11610988683) (lf 878301993096364056) (lf 11610988683) (lf 11610988683)) (node (lf 12819161231) (lf 7600959361861928157208) (lf 12819161231) (lf 12819161231)) (node (lf 130306960629901) (lf 2097375) (lf 130306960629901) (lf 130306960629901)) (node (lf 508967238281003088) (lf 1153051262549065832) (lf 508967238281003088) (lf 508967238281003088))) (node (node (lf 1220741) (lf 109962706092067) (lf 1220741) (lf 1220741)) (node (lf 134152767963284) (lf 819749701456150568) (lf 134152767963284) (lf 134152767963284)) (node (lf 1777815) (lf 140752455139384) (lf 1777815) (lf 1777815)) (lf 66528373276776)) (node (node (lf 105014031999119) (lf 1080977173353726030) (lf 105014031999119) (lf 105014031999119)) (node (lf 1126004372998078618) (lf 7600896327959819272246) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047258181) (lf 17181081620) (lf 7047258181) (lf 7047258181)) (lf 3252619))) (node (node (node (lf 40133852209157) (lf 107212987195422) (lf 40133852209157) (lf 40133852209157)) (node (lf 8560118009301034123428) (lf 6198817661073102192664) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 1004400582834143244) (lf 1646665) (lf 1646665)) (node (lf 13429788193594314408036) (lf 8707664936990316838954) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956875) (lf 878294296917508126) (lf 9731956875) (lf 9731956875)) (node (lf 11879686313) (lf 7527028273677414498334) (lf 11879686313) (lf 11879686313)) (node (lf 495439394686681102) (lf 1004403883113906214) (lf 495439394686681102) (lf 495439394686681102)) (lf 141303419314353)) (node (node (lf 6715326495144419672198) (lf 900827140072210486) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 9297978760649094119464) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 614427) (lf 1099000917779185732) (lf 614427) (lf 614427)) (lf 9445854497302006923448)) (node (node (lf 1315106069458231330) (lf 1134990678645768216) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 4362592287) (lf 9298077847537477845046) (lf 4362592287) (lf 4362592287)) (node (lf 16443547813) (lf 11811651632) (lf 16443547813) (lf 16443547813)) (lf 3293455))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 90119) (lf 90119)) (node (lf 15369314469) (lf 864777999537930270) (lf 15369314469) (lf 15369314469)) (node (lf 106115691405495) (lf 7379562422871689527354) (lf 106115691405495) (lf 106115691405495)) (node (lf 7047274535) (lf 17181311024) (lf 7047274535) (lf 7047274535))) (node (node (lf 110510650499207) (lf 138551552344099) (lf 110510650499207) (lf 110510650499207)) (node (lf 1342104577679573002) (lf 7379409281792660979736) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 57729259970569) (lf 1004410478438940684) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639757) (lf 8560118009296671146032) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10671497359) (lf 837759151492251678) (lf 10671497359) (lf 10671497359)) (node (lf 11879653521) (lf 819749700785061918) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092566125265038) (lf 1044957720237375526) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9445818464107209818288)) (node (node (lf 31337759285257) (lf 1080963973643788342) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558553) (lf 9297996775047603634216) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810635) (lf 140753059438696) (lf 1810635) (lf 1810635)) (lf 8389615675))) (node (node (node (lf 1597587) (lf 3244337) (lf 1597587) (lf 1597587)) (node (lf 15503515783) (lf 1134999474738790440) (lf 15503515783) (lf 15503515783)) (node (lf 35738289143864) (lf 7600959383852160712768) (lf 35738289143864) (lf 35738289143864)) (node (lf 66527500738633) (lf 13959299132) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7379454317793297612932) (lf 100065222352950) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739125925) (lf 900814493675225112) (lf 130303739125925) (lf 130303739125925)) (node (lf 8560262142083443753096) (lf 1062972117136277518) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9298240007367613317292) (lf 1153035865762168882) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 97316510998665) (lf 107213927809064) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466419) (lf 9297978755151535980574) (lf 1466419) (lf 1466419)) (node (lf 132505178595529) (lf 1004400585250062384) (lf 132505178595529) (lf 132505178595529)) (lf 8389566565)) (node (node (lf 972878684850651272) (lf 1116999922454822970) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717107875993) (lf 1135007173199233078) (lf 101717107875993) (lf 101717107875993)) (node (lf 1826975) (lf 1153011673687425032) (lf 1826975) (lf 1826975)) (lf 141304224719085))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128485) (lf 1116992772810670134) (lf 57727649128485) (lf 57727649128485)) (node (lf 614467) (lf 9298276015816687157320) (lf 614467) (lf 614467)) (node (lf 136905372803241) (lf 130855843250256) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 13624500363) (lf 136350381768824) (lf 13624500363) (lf 13624500363)) (node (lf 11879637135) (lf 7527109335172172431384) (lf 11879637135) (lf 11879637135)) (node (lf 486432745389113412) (lf 14966784056) (lf 486432745389113412) (lf 486432745389113412)) (node (lf 1974385) (lf 1153049061109858372) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 100067102187574) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12013838485) (lf 9150485867354883948574) (lf 12013838485) (lf 12013838485)) (node (lf 950340) (lf 1044957721042681906) (lf 950340) (lf 950340)) (lf 974951)) (node (node (lf 14765211796) (lf 927851487487967304) (lf 14765211796) (lf 14765211796)) (node (lf 34638710399003) (lf 1135017068803883080) (lf 34638710399003) (lf 34638710399003)) (node (lf 1892547) (lf 6789194529629104635916) (lf 1892547) (lf 1892547)) (lf 141303956250817))) (node (node (node (lf 13355786375) (lf 3211631) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402121) (lf 927851484065415240) (lf 128104447402121) (lf 128104447402121)) (node (lf 1026932878448541828) (lf 1044957718224109576) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726059) (lf 1153022670682914852) (lf 15906726059) (lf 15906726059))) (node (node (lf 13758505101) (lf 864780748853870616) (lf 13758505101) (lf 13758505101)) (node (lf 1071961176731369638) (lf 9150503878454858579992) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8707854107422429315212) (lf 122606552842276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507192107217)) (node (node (lf 2080563219) (lf 131952938975267) (lf 2080563219) (lf 2080563219)) (node (lf 4353710855362368126998) (lf 927836092513239080) (lf 4353710855362368126998) (lf 4353710855362368126998)) (node (lf 2023647) (lf 129757338239036) (lf 2023647) (lf 2023647)) (lf 141303956299961)) (node (node (lf 8191210140077751713934) (lf 1135039060579942512) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 173727132655674) (lf 7527136373262611120182) (lf 173727132655674) (lf 173727132655674)) (node (lf 7852564549) (lf 101166210285606) (lf 7852564549) (lf 7852564549)) (lf 3211529)))) (node (node (node (node (lf 548883) (lf 3162407) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 1080950781652107294) (lf 1368103) (lf 1368103)) (node (lf 106115691372703) (lf 9298023806540972556346) (lf 106115691372703) (lf 106115691372703)) (node (lf 16577798375) (lf 114361155321906) (lf 16577798375) (lf 16577798375))) (node (node (lf 84122371432581) (lf 107212585435160) (lf 84122371432581) (lf 84122371432581)) (node (lf 12550774955) (lf 9150296712871999160344) (lf 12550774955) (lf 12550774955)) (node (lf 468418346611146760) (lf 140752454778892) (lf 468418346611146760) (lf 468418346611146760)) (node (lf 132507057823917) (lf 1153029268558086192) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113810124955787) (lf 900806791724818462) (lf 113810124955787) (lf 113810124955787)) (node (lf 16174686353) (lf 918828892587393054) (lf 16174686353) (lf 16174686353)) (node (lf 5436465229) (lf 140752454991910) (lf 5436465229) (lf 5436465229)) (lf 7986913395)) (node (node (lf 30788003479560) (lf 1135014320695902262) (lf 30788003479560) (lf 30788003479560)) (node (lf 66524279136281) (lf 9150449844055423057960) (lf 66524279136281) (lf 66524279136281)) (node (lf 2056415) (lf 140753462091886) (lf 2056415) (lf 2056415)) (lf 16980599027))) (node (node (node (lf 1409359877) (lf 3162419) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 109962706681928) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197744825) (lf 8855355995265201438784) (lf 141300197744825) (lf 141300197744825)) (node (lf 66527500509225) (lf 107764890763326) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1006739467) (lf 107214867136570) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 1116987275789402136) (lf 130304007577741) (lf 130304007577741)) (node (lf 7181295691) (lf 1004393986301149204) (lf 7181295691) (lf 7181295691)) (node (lf 7584211047) (lf 1153049060304551992) (lf 7584211047) (lf 7584211047))) (node (node (lf 792713258540826760) (lf 878301994170105896) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 92487031319406406267060242) (lf 8855274911780210950174) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 114912724066449) (lf 950367285326413872) (lf 114912724066449) (lf 114912724066449)) (lf 16980549875)) (node (node (lf 3959676955) (lf 900825483422752832) (lf 3959676955) (lf 3959676955)) (node (lf 12953526425) (lf 927843789363068986) (lf 12953526425) (lf 12953526425)) (node (lf 876647) (lf 1153018270757289992) (lf 876647) (lf 876647)) (lf 1153060609606910172))) (node (node (node (lf 11074183301) (lf 3260771) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061833) (lf 918836588229263418) (lf 31339370061833) (lf 31339370061833)) (node (lf 1613893) (lf 1004380791356112904) (lf 1613893) (lf 1613893)) (node (lf 9150666052579048063144) (lf 17181769832) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1207006482449645572) (lf 138551552508028) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16040468623) (lf 9297996766251510611992) (lf 16040468623) (lf 16040468623)) (node (lf 486432745389064204) (lf 14161674320) (lf 486432745389064204) (lf 486432745389064204)) (node (lf 62129856913489) (lf 8781695128555888640080) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1243006692703223812) (lf 102266125443130) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16443187365) (lf 9150503881753393463326) (lf 16443187365) (lf 16443187365)) (node (lf 581655) (lf 1004410481391730744) (lf 581655) (lf 581655)) (lf 16712130743)) (node (node (lf 1302559) (lf 1117002671837872200) (lf 1302559) (lf 1302559)) (node (lf 4501284810151336230954) (lf 1080977171810222158) (lf 4501284810151336230954) (lf 4501284810151336230954)) (node (lf 1990851) (lf 1153049057351761932) (lf 1990851) (lf 1990851)) (lf 141304157569216))) (node (node (node (lf 11208417415) (lf 3228021) (lf 11208417415) (lf 11208417415)) (node (lf 101716168319113) (lf 927853683088670796) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893181639) (lf 140752454746120) (lf 13893181639) (lf 13893181639)) (node (lf 1941613) (lf 8560081975002093977638) (lf 1941613) (lf 1941613))) (node (node (lf 13758734477) (lf 918841536568459288) (lf 13758734477) (lf 13758734477)) (node (lf 1071961176328683662) (lf 9298239960631389061144) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 43435743043599) (lf 1062972118612672548) (lf 43435743043599) (lf 43435743043599)) (lf 141303419363537)) (node (node (lf 10268893319) (lf 138550009159804) (lf 10268893319) (lf 10268893319)) (node (lf 105015777091751) (lf 6863008542915004121128) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023575) (lf 1004410481794383934) (lf 2023575) (lf 2023575)) (lf 141303956185305)) (node (node (lf 417827) (lf 819738704729260056) (lf 417827) (lf 417827)) (node (lf 173731159212093) (lf 9298023804341949300790) (lf 173731159212093) (lf 173731159212093)) (node (lf 16443580645) (lf 97867943788586) (lf 16443580645) (lf 16443580645)) (lf 3195149)))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 1204357) (lf 1204357)) (node (lf 10847144912192639614982) (lf 819747500822282280) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819325087) (lf 9298059835337991585850) (lf 12819325087) (lf 12819325087)) (node (lf 16577781927) (lf 107764488110136) (lf 16577781927) (lf 16577781927))) (node (node (lf 110511187370117) (lf 107212988088350) (lf 110511187370117) (lf 110511187370117)) (node (lf 129204227498123) (lf 6862945483724127797272) (lf 129204227498123) (lf 129204227498123)) (node (lf 128106595131529) (lf 1004396184921784334) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590605) (lf 8707908134668730171440) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13892706439) (lf 918823944785068062) (lf 13892706439) (lf 13892706439)) (node (lf 106114751766673) (lf 1135001674701570078) (lf 106114751766673) (lf 106114751766673)) (node (lf 7583965263) (lf 122606955495466) (lf 7583965263) (lf 7583965263)) (lf 16846315699)) (node (node (lf 101715094462601) (lf 900822190994817082) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524279021593) (lf 9298077839840896450600) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056395) (lf 9127297032) (lf 2056395) (lf 2056395)) (lf 16846250171))) (node (node (node (lf 2483134469) (lf 3178813) (lf 2483134469) (lf 2483134469)) (node (lf 31339370061863) (lf 136350985748600) (lf 31339370061863) (lf 31339370061863)) (node (lf 1153027620231119024) (lf 9150666030031676768320) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 132506789404873) (lf 17181425726) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5033517067) (lf 109964250185800) (lf 5033517067) (lf 5033517067)) (node (lf 1062946280693907596) (lf 7379517368183718068248) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893197963) (lf 1004410478975811604) (lf 13893197963) (lf 13893197963)) (node (lf 7449927759) (lf 140751447654460) (lf 7449927759) (lf 7449927759))) (node (node (lf 936845489248256136) (lf 918841537642201128) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12550824083) (lf 7527136360068471586846) (lf 12550824083) (lf 12550824083)) (node (lf 941365585509941392) (lf 1044957720908464176) (lf 941365585509941392) (lf 941365585509941392)) (lf 16980549861)) (node (node (lf 1532059) (lf 927848738507571264) (lf 1532059) (lf 1532059)) (node (lf 16711622809) (lf 900825490133680192) (lf 16711622809) (lf 16711622809)) (node (lf 106994141370981130044981282) (lf 1153049057083326472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 8188248174))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1006706695) (lf 1006706695)) (node (lf 101716168335525) (lf 1135009370343440442) (lf 101716168335525) (lf 101716168335525)) (node (lf 6778626117) (lf 1004393985495842824) (lf 6778626117) (lf 6778626117)) (node (lf 9150666052578913616040) (lf 6494001601647080685604) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9731940491) (lf 878288798956634136) (lf 9731940491) (lf 9731940491)) (node (lf 12819193999) (lf 8855301930079440338968) (lf 12819193999) (lf 12819193999)) (node (lf 114912724033677) (lf 15973736558) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722695729) (lf 1153052360450097232) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268876933) (lf 105564660326464) (lf 10268876933) (lf 10268876933)) (node (lf 134152768077988) (lf 9150666011339979096094) (lf 134152768077988) (lf 134152768077988)) (node (lf 1827033) (lf 1071979319209607224) (lf 1827033) (lf 1827033)) (lf 2039929)) (node (node (lf 34086941048846) (lf 1080976073842098252) (lf 34086941048846) (lf 34086941048846)) (node (lf 138001260109995) (lf 7084387493895012302902) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 9932603412) (lf 1876069) (lf 1876069)) (lf 3187075))) (node (node (node (lf 22541666164743) (lf 3219847) (lf 22541666164743) (lf 22541666164743)) (node (lf 128105521225897) (lf 1117024658647875696) (lf 128105521225897) (lf 128105521225897)) (node (lf 13893165191) (lf 1004393985764278284) (lf 13893165191) (lf 13893165191)) (node (lf 68727060930637) (lf 1044926379994873894) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43432789794823) (lf 1116999920173121560) (lf 43432789794823) (lf 43432789794823)) (node (lf 1369155863667154984) (lf 6862945487022662680606) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 360331405865566222) (lf 1004396186532397094) (lf 360331405865566222) (lf 360331405865566222)) (lf 141303419347153)) (node (node (lf 10671546503) (lf 878304194132918326) (lf 10671546503) (lf 10671546503)) (node (lf 7010591510958326464662) (lf 7600878305864728363048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711884953) (lf 1071979319612260414) (lf 16711884953) (lf 16711884953)) (lf 9445854497302812360888)) (node (node (lf 1466531) (lf 927825095786348568) (lf 1466531) (lf 1466531)) (node (lf 4362592315) (lf 9150485880549023481910) (lf 4362592315) (lf 4362592315)) (node (lf 15906676933) (lf 17181261866) (lf 15906676933) (lf 15906676933)) (lf 3162383)))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 1204359) (lf 1204359)) (node (lf 100616656707719) (lf 918826692624613416) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738356260921) (lf 9150666026733141884986) (lf 35738356260921) (lf 35738356260921)) (node (lf 62129454243913) (lf 130854232637496) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 110512261243017) (lf 11544060048) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390292645) (lf 9297915701458217795608) (lf 97318390292645) (lf 97318390292645)) (node (lf 7969930299079227113608) (lf 1004407180038225934) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9298240007368016167084) (lf 1153051258790969392) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 97316511015053) (lf 1080971123556745246) (lf 97316511015053) (lf 97316511015053)) (node (lf 132504104607913) (lf 7527091324072197799966) (lf 132504104607913) (lf 132504104607913)) (node (lf 7583965257) (lf 1044957720505810986) (lf 7583965257) (lf 7583965257)) (lf 8121131123)) (node (node (lf 972861642219094152) (lf 927848738104918074) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12416639129) (lf 918834391085056054) (lf 12416639129) (lf 12416639129)) (node (lf 16980353229) (lf 17180983304) (lf 16980353229) (lf 16980353229)) (lf 68727664967788))) (node (node (node (lf 4630814725) (lf 3326269) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999399) (lf 900819990696493110) (lf 57728185999399) (lf 57728185999399)) (node (lf 140750441873584) (lf 9298077857433082495048) (lf 140750441873584) (lf 140750441873584)) (node (lf 136905372803301) (lf 130855037943876) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624254603) (lf 113262785069134) (lf 13624254603) (lf 13624254603)) (node (lf 12819243179) (lf 9150404799263056248856) (lf 12819243179) (lf 12819243179)) (node (lf 42336231399437) (lf 14966669354) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194319) (lf 1153049060707205182) (lf 16175194319) (lf 16175194319))) (node (node (lf 225194276496244755) (lf 1116999921246863400) (lf 225194276496244755) (lf 225194276496244755)) (node (lf 8929061901273685835922) (lf 9298023791147809767454) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728707) (lf 140752455073840) (lf 1728707) (lf 1728707)) (lf 991351)) (node (node (lf 12550627475) (lf 1135012670153392192) (lf 12550627475) (lf 12550627475)) (node (lf 9150449853405433495704) (lf 1116998272247857216) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1876163) (lf 114358605185036) (lf 1876163) (lf 1876163)) (lf 67078129041470))) (node (node (node (lf 4765048839) (lf 3178861) (lf 4765048839) (lf 4765048839)) (node (lf 97318121824393) (lf 1080969473349779520) (lf 97318121824393) (lf 97318121824393)) (node (lf 1026932878649893058) (lf 1004403881100640264) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7315742763) (lf 6789194542823244169252) (lf 7315742763) (lf 7315742763))) (node (node (lf 13758472331) (lf 837753097467224088) (lf 13758472331) (lf 13758472331)) (node (lf 16040583335) (lf 8855337958876459368472) (lf 16040583335) (lf 16040583335)) (node (lf 8707854109071898132676) (lf 1004393987374891044) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 508967238280806448) (lf 1153055660595642472) (lf 508967238280806448) (lf 508967238280806448))) (node (node (lf 1237015) (lf 109964250415176) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 837764099965665320) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 122608700391484) (lf 1728711) (lf 1728711)) (lf 66528373276728)) (node (node (lf 999886538786652302) (lf 1117005970372755534) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1126004372998013082) (lf 8855274924974350483510) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047258149) (lf 97867541135396) (lf 7047258149) (lf 7047258149)) (lf 3260675))) (node (node (node (lf 40134926082057) (lf 107213658325027) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 774706007527112728) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 40136939708425) (lf 1004403881369075724) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429734148749317144652) (lf 1062942977796046890) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 113809185431691) (lf 94568940027934) (lf 113809185431691) (lf 113809185431691)) (node (lf 12953460909) (lf 7600815249972386922526) (lf 12953460909) (lf 12953460909)) (node (lf 131405666967695) (lf 122606687060006) (lf 131405666967695) (lf 131405666967695)) (lf 132506789224625)) (node (node (lf 1253401) (lf 918841538581725238) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 7084387486198430908456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007643) (lf 1062972121565462608) (lf 1007643) (lf 1007643)) (lf 9445854496202495295672)) (node (node (lf 10773348921001831055364) (lf 756691608480841758) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 34638576148511) (lf 9298086854736732602422) (lf 34638576148511) (lf 34638576148511)) (node (lf 15369543845) (lf 104465416306736) (lf 15369543845) (lf 15369543845)) (lf 3326223))))) (node (node (node (node (node (lf 286727) (lf 3260709) (lf 286727) (lf 286727)) (node (lf 11611185285) (lf 900806796556959774) (lf 11611185285) (lf 11611185285)) (node (lf 12953575611) (lf 7527136375461634375738) (lf 12953575611) (lf 12953575611)) (node (lf 7449927719) (lf 101167015591986) (lf 7449927719) (lf 7449927719))) (node (node (lf 92919001325703) (lf 83572547674136) (lf 92919001325703) (lf 92919001325703)) (node (lf 1342130966965346338) (lf 7526983234382605828120) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 468418346611163204) (lf 1044957718492545036) (lf 468418346611163204) (lf 468418346611163204)) (node (lf 139104127639725) (lf 936845484885508144) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 113810124972175) (lf 878304192522305566) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686377) (lf 837764099294576670) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092016033906830) (lf 1062972118746890278) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9445818464106941382832)) (node (node (lf 13745371906056) (lf 1080971125167358006) (lf 13745371906056) (lf 13745371906056)) (node (lf 66524816023607) (lf 7379562412976084877352) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056413) (lf 1071986468652433516) (lf 2056413) (lf 2056413)) (lf 1007731))) (node (node (node (lf 7158066364012550996100) (lf 3260721) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298439) (lf 100067102031926) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738289143856) (lf 8855337980866691924032) (lf 35738289143856) (lf 35738289143856)) (node (lf 66528037642313) (lf 15570108476) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7379454317793767399558) (lf 107214598701110) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130303739125901) (lf 918828892184739864) (lf 130303739125901) (lf 130303739125901)) (node (lf 1663051) (lf 1071979316391034894) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 140749836877880) (lf 1957999) (lf 1957999))) (node (node (lf 114908697043081) (lf 819747494782369827) (lf 114908697043081) (lf 114908697043081)) (node (lf 11289668611578869858322) (lf 7084387480700872769566) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 114912858284177) (lf 1004403883784994864) (lf 114912858284177) (lf 114912858284177)) (lf 13724936103172250681444)) (node (node (lf 1269787) (lf 1135014320964337722) (lf 1269787) (lf 1269787)) (node (lf 136901614297257) (lf 864793394579767354) (lf 136901614297257) (lf 136901614297257)) (node (lf 843877) (lf 6494001586253917896712) (lf 843877) (lf 843877)) (lf 9445872513900345131228))) (node (node (node (lf 10000375941) (lf 3162467) (lf 10000375941) (lf 10000375941)) (node (lf 31338833158153) (lf 1135007171320184886) (lf 31338833158153) (lf 31338833158153)) (node (lf 1614019) (lf 9298086866831360507980) (lf 1614019) (lf 1614019)) (node (lf 132506789159081) (lf 134154378182736) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7453250302387237781643) (lf 136349106503747) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040468647) (lf 7600896311467144855576) (lf 16040468647) (lf 16040468647)) (node (lf 360330306353922060) (lf 1826876) (lf 360330306353922060) (lf 360330306353922060)) (node (lf 62129856946281) (lf 1153051260133146692) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 100067101401142) (lf 1220629) (lf 1220629)) (node (lf 16443138213) (lf 9298059819944828796958) (lf 16443138213) (lf 16443138213)) (node (lf 557076) (lf 1071979318806954034) (lf 557076) (lf 557076)) (lf 974903)) (node (node (lf 14765211788) (lf 1080973872671359048) (lf 14765211788) (lf 14765211788)) (node (lf 33539064487979) (lf 927853684967718988) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892515) (lf 1153018271025725452) (lf 1892515) (lf 1892515)) (lf 141304157634800))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (node (lf 101716705222821) (lf 1080973871396290632) (lf 101716705222821) (lf 101716705222821)) (node (lf 1630279) (lf 1062972116733624328) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 7674728330355460833316) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552868493) (lf 878307490654584856) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071953479747289230) (lf 9298077831044803428376) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8707854109071898083468) (lf 1004407181514620964) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 141303419363561)) (node (node (lf 3691241495) (lf 131954482970736) (lf 3691241495) (lf 3691241495)) (node (lf 4353683833214512447510) (lf 1080958479844114472) (lf 4353683833214512447510) (lf 4353683833214512447510)) (node (lf 1826967) (lf 130856849883196) (lf 1826967) (lf 1826967)) (lf 141303956283625)) (node (node (lf 303139) (lf 1135043458626453624) (lf 303139) (lf 303139)) (node (lf 1423205656265465914) (lf 7600923349557583544374) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7852564517) (lf 104464745218086) (lf 7852564517) (lf 7852564517)) (lf 3227913)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928731713944436742) (lf 1116979578671136798) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12953575583) (lf 7600959380553625829434) (lf 12953575583) (lf 12953575583)) (node (lf 15638257863) (lf 17181327410) (lf 15638257863) (lf 15638257863))) (node (node (lf 92918464454789) (lf 86871082557470) (lf 92918464454789) (lf 92918464454789)) (node (lf 11611234443) (lf 9297870665461944008728) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 14966439950) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091597) (lf 8560226095687728234544) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13892706443) (lf 900809546275553310) (lf 13892706443) (lf 13892706443)) (node (lf 106114751766697) (lf 927836091842150430) (lf 106114751766697) (lf 106114751766697)) (node (lf 62127843434573) (lf 1004399485335765034) (lf 62127843434573) (lf 62127843434573)) (lf 7852679219)) (node (node (lf 30788003463176) (lf 864793393975787578) (lf 30788003463176) (lf 30788003463176)) (node (lf 35737953443865) (lf 9298023796645367906344) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826971) (lf 140753864745076) (lf 1826971) (lf 1826971)) (lf 16980599019))) (node (node (node (lf 2483101701) (lf 3195187) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 112161729937484) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197744817) (lf 9150503900445091135552) (lf 141300197744817) (lf 141300197744817)) (node (lf 108807751488355205487820840) (lf 114361960628286) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1812045835) (lf 105564056191040) (lf 1812045835) (lf 1812045835)) (node (lf 130303739076749) (lf 1135001674298916888) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893214411) (lf 1004396185324437524) (lf 13893214411) (lf 13893214411)) (node (lf 62129856897103) (lf 1153055657374416952) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 936828446616682632) (lf 878304193193394216) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12550856883) (lf 9150422816960100646942) (lf 12550856883) (lf 12550856883)) (node (lf 132505178579089) (lf 1004410480854859824) (lf 132505178579089) (lf 132505178579089)) (lf 139104933028069)) (node (node (lf 1302683) (lf 900827140743299136) (lf 1302683) (lf 1302683)) (node (lf 16711688377) (lf 1080966176693944378) (lf 16711688377) (lf 16711688377)) (node (lf 843843) (lf 140746615652360) (lf 843843) (lf 843843)) (lf 1139548161054703836))) (node (node (node (lf 13221666949) (lf 3309923) (lf 13221666949) (lf 13221666949)) (node (lf 57728186064937) (lf 927843787484020794) (lf 57728186064937) (lf 57728186064937)) (node (lf 5167980613) (lf 1004384089891045384) (lf 5167980613) (lf 5167980613)) (node (lf 8855486620552901755048) (lf 130857722298476) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 147339658502154) (lf 711652306357305368) (lf 147339658502154) (lf 147339658502154)) (node (lf 12819194023) (lf 7379562404179991855128) (lf 12819194023) (lf 12819194023)) (node (lf 130305886871693) (lf 14966980688) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856913457) (lf 8781713142954398154832) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268876947) (lf 102266124656698) (lf 10268876947) (lf 10268876947)) (node (lf 16443187349) (lf 9298077834343338311710) (lf 16443187349) (lf 16443187349)) (node (lf 974871) (lf 950373882933149752) (lf 974871) (lf 974871)) (lf 16577880247)) (node (node (lf 34636696870927) (lf 1135017068199903304) (lf 34636696870927) (lf 34636696870927)) (node (lf 4501284810151336230938) (lf 1135020367338766414) (lf 4501284810151336230938) (lf 4501284810151336230938)) (node (lf 1990819) (lf 101164599672846) (lf 1990819) (lf 1990819)) (lf 141303889133760))) (node (node (node (lf 13356032135) (lf 3277173) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160357) (lf 1080976070419546188) (lf 128105521160357) (lf 128105521160357)) (node (lf 15503794375) (lf 1004380791624548364) (lf 15503794375) (lf 15503794375)) (node (lf 62129722712141) (lf 1153018272770555942) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7527046280383705464964) (lf 927848735823216664) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 9298275989428408090648) (lf 1450033) (lf 1450033)) (node (lf 61028197556239) (lf 1071979317867429924) (lf 61028197556239) (lf 61028197556239)) (lf 141303419347177)) (node (node (lf 12282175639) (lf 138550008840259) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091735) (lf 7084369471799921393704) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002143725928598) (lf 1004417078864248894) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 141303956185273)) (node (node (lf 1351843) (lf 837753103238774808) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 7527172402059630149686) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 101166478721066) (lf 15638241477) (lf 15638241477)) (lf 3244301)))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 1335429) (lf 1335429)) (node (lf 12282306727) (lf 837761899331797032) (lf 12282306727) (lf 12282306727)) (node (lf 12819292319) (lf 9150503897146556252218) (lf 12819292319) (lf 12819292319)) (node (lf 15503777959) (lf 114361557975096) (lf 15503777959) (lf 15503777959))) (node (node (lf 92919001391241) (lf 92369916657704) (lf 92919001391241) (lf 92919001391241)) (node (lf 12550758539) (lf 7084306412609045069848) (lf 12550758539) (lf 12550758539)) (node (lf 119311039013001) (lf 1004399483456716814) (lf 119311039013001) (lf 119311039013001)) (node (lf 139104127590573) (lf 8781695110963702595632) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13892837519) (lf 918841536971112478) (lf 13892837519) (lf 13892837519)) (node (lf 132504104607917) (lf 6863008537417445982238) (lf 132504104607917) (lf 132504104607917)) (node (lf 5436448841) (lf 1004407181917274154) (lf 5436448841) (lf 5436448841)) (lf 9224480056519836713138)) (node (node (lf 101715094446217) (lf 900822184887869498) (lf 101715094446217) (lf 101715094446217)) (node (lf 11511308769138242404392) (lf 837769597792239670) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1663131) (lf 114358336749576) (lf 1663131) (lf 1663131)) (lf 1135045111048913082))) (node (node (node (lf 4630618117) (lf 3195197) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 138550009004156) (lf 26940786663433) (lf 26940786663433)) (node (lf 140750441922744) (lf 9298239982621621616704) (lf 140750441922744) (lf 140750441922744)) (node (lf 132506789404841) (lf 114362363281476) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9597722763) (lf 112159850332227) (lf 9597722763) (lf 9597722763)) (node (lf 1062944631225090188) (lf 7527091320773662916632) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8634004080183119200394) (lf 1044957719029415956) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503521126143666995278) (lf 140753058463804) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 936845489248239752) (lf 927848736896958504) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16308986035) (lf 7600923336363444011038) (lf 16308986035) (lf 16308986035)) (node (lf 1080978823360118928) (lf 1062972119417978928) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1135043461982863588)) (node (node (lf 10671579283) (lf 1080969474624847936) (lf 10671579283) (lf 10671579283)) (node (lf 106115288604825) (lf 918839888643194944) (lf 106115288604825) (lf 106115288604825)) (node (lf 1892581) (lf 1153051256106614792) (lf 1892581) (lf 1892581)) (lf 8188248126))) (node (node (node (lf 2617319431) (lf 3228009) (lf 2617319431) (lf 2617319431)) (node (lf 92919941079177) (lf 900825488254632000) (lf 92919941079177) (lf 92919941079177)) (node (lf 5167947781) (lf 1004396184519131144) (lf 5167947781) (lf 5167947781)) (node (lf 1925227) (lf 6789149506826970382372) (lf 1925227) (lf 1925227))) (node (node (lf 95117487743115) (lf 107213927677976) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040583339) (lf 9150449835259330035736) (lf 16040583339) (lf 16040583339)) (node (lf 130306155323533) (lf 16376389748) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722499121) (lf 8781713156148537688168) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1253525) (lf 105564659540032) (lf 1253525) (lf 1253525)) (node (lf 134152768077972) (lf 9298239963929923944478) (lf 134152768077972) (lf 134152768077972)) (node (lf 1777863) (lf 1099000916973879352) (lf 1777863) (lf 1777863)) (lf 66528440393785)) (node (node (lf 34086941016078) (lf 1117004870861127756) (lf 34086941016078) (lf 34086941016078)) (node (lf 855786745484361882) (lf 7379535399074901999670) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315726437) (lf 114359142055956) (lf 7315726437) (lf 7315726437)) (lf 3195139))) (node (node (node (lf 40133852209159) (lf 10939924547) (lf 40133852209159) (lf 40133852209159)) (node (lf 128105521160329) (lf 1135039057157390448) (lf 128105521160329) (lf 128105521160329)) (node (lf 15503777927) (lf 1004396184787566604) (lf 15503777927) (lf 15503777927)) (node (lf 68726792429645) (lf 7674728331454972461094) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1216014781350232070) (lf 1134996726496591896) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 167133284016168) (lf 7084306415907579953182) (lf 167133284016168) (lf 167133284016168)) (node (lf 495439944778072078) (lf 1004399485067329574) (lf 495439944778072078) (lf 495439944778072078)) (lf 141303419347121)) (node (node (lf 12282224791) (lf 864791194952532022) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 8855256902879259574312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006106264) (lf 1099000917376532542) (lf 136354006106264) (lf 136354006106264)) (lf 9445854497302812229816)) (node (node (lf 1351717) (lf 1080947483117223960) (lf 1351717) (lf 1351717)) (node (lf 35738356211743) (lf 9298059833138968330294) (lf 35738356211743) (lf 35738356211743)) (node (lf 15906676901) (lf 97868346441776) (lf 15906676901) (lf 15906676901)) (lf 3211535)))) (node (node (node (node (lf 1597575) (lf 3326251) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 927833891879370792) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356260913) (lf 9298239979323086733370) (lf 35738356260913) (lf 35738356260913)) (node (lf 66527500755017) (lf 17181376568) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 6198790635083801870468) (lf 13087637648) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318390292621) (lf 819749700382408728) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560226109437932765320) (lf 1004410478573158414) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8855504637150434525356) (lf 1153055656837546032) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 114908697059469) (lf 1116999920575774750) (lf 114908697059469) (lf 114908697059469)) (node (lf 132503030800529) (lf 7600878300367170224158) (lf 132503030800529) (lf 132503030800529)) (node (lf 114912858317001) (lf 1062972119015325738) (lf 114912858317001) (lf 114912858317001)) (lf 8389566579)) (node (node (lf 972878684850667668) (lf 1080971125435793466) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16711622839) (lf 927841590339813430) (lf 16711622839) (lf 16711622839)) (node (lf 1810637) (lf 6125057697579801018376) (lf 1810637) (lf 1810637)) (lf 68727664967740))) (node (node (node (lf 9463472261) (lf 3350935) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 918834389206007862) (lf 57727112241161) (lf 57727112241161)) (node (lf 1597507) (lf 9150512912042392404040) (lf 1597507) (lf 1597507)) (node (lf 132506789388457) (lf 17181474884) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10403045515) (lf 131952335257712) (lf 10403045515) (lf 10403045515)) (node (lf 11879669903) (lf 9297978751853001097240) (lf 11879669903) (lf 11879669903)) (node (lf 59928820162629) (lf 14966718512) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943823) (lf 1153051259730493502) (lf 16040943823) (lf 16040943823))) (node (node (lf 10134659219) (lf 1134999476013858856) (lf 10134659219) (lf 10134659219)) (node (lf 12416606373) (lf 7527172388865490616350) (lf 12416606373) (lf 12416606373)) (node (lf 1990867) (lf 1004403883919212594) (lf 1990867) (lf 1990867)) (lf 8121147495)) (node (node (lf 12550627467) (lf 1135014321366990912) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 1135012670757371968) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 17181016076) (lf 1876131) (lf 1876131)) (lf 141304224751857))) (node (node (node (lf 9597689991) (lf 3195245) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289447) (lf 1116998270368809024) (lf 128104984289447) (lf 128104984289447)) (node (lf 918844288368394372) (lf 122604673794056) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449960491) (lf 8560081973902582349860) (lf 7449960491) (lf 7449960491))) (node (node (lf 9731940485) (lf 837759151089598488) (lf 9731940485) (lf 9731940485)) (node (lf 16040386703) (lf 9150485864056349065240) (lf 16040386703) (lf 16040386703)) (node (lf 8117504253868195217548) (lf 1004399484933111844) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 508966138500743216) (lf 1153055660864077932) (lf 508966138500743216) (lf 508966138500743216))) (node (node (lf 2080579607) (lf 112161729380387) (lf 2080579607) (lf 2080579607)) (node (lf 34638441930803) (lf 864785697729937448) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023635) (lf 116012436029500) (lf 2023635) (lf 2023635)) (lf 66528373178424)) (node (node (lf 999903581552459926) (lf 1135020368882270286) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1126002723126591642) (lf 9150422830154240180278) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7852630117) (lf 114360215797796) (lf 7852630117) (lf 7852630117)) (lf 3293443))) (node (node (node (lf 9740205152082650513412) (lf 107214597963811) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8560118009301034123400) (lf 6715326495137909162008) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259986953) (lf 122604942229516) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788191944845590604) (lf 8707718980185845383210) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 87420906365063) (lf 107213927727134) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879686289) (lf 8855193846986918133790) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297862) (lf 1004407181648838694) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141303419117745)) (node (node (lf 13745439023113) (lf 927848737836482614) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653868811560468630) (lf 7379535391378320605224) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8187887642) (lf 1062977070374420584) (lf 8187887642) (lf 8187887642)) (lf 2056315)) (node (node (lf 1315106069256880132) (lf 94568604368926) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 4228341815) (lf 9150666024534118629430) (lf 4228341815) (lf 4228341815)) (node (lf 1892455) (lf 114361021104176) (lf 1892455) (lf 1892455)) (lf 3227925))))))
set_option maxRecDepth 524288 in
private def p28513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e9a31ec6330c7a1e343d54fdb9fb62d7a7fac5290a093f6e7188e1f1fea2a441c28b5b1fb62bc41fd815f1f3238d42088b5c9fb738c470f8ff515220e145ad84171fb53fd671887690aea1ddc2b687a782ae067a31ec63d0f4e174a7f9c54d030d2d962d287470f6e1ed41f783ff0d622d745b281bb022e07827f8c40f086d3fbe2278e368f4f1a043c787a69dd716942048eea9fdb057c0e94feb865e1d3420883789fd310545ae4fe788263baa7f2c4031c6538c61d78e309fc716643d54fe18cea3b7a7efc74b0e92174a719ce331f413f762d087910f5538c65af8e3115e23f7c1fd8fad1c6715f405e4e319fba1dbc2d28b5f07021da43aa8fe11dca05dc5ad83f91f5a38cc71887810f0e1e2c21285d907d61c9c41c886d90e221b27f0c41516ba1e2c7d68fdf873e2d6a7eecb5f1fb610545ae878b1f5a105c5ad4fdb8b4a3b9471a817707f22d6a7c2c5a5082a3e127ecc16307fa3e5a7ebc51b0a2e2d9c3218b609fab041c2804fd381ca167c29184af09bd3f460b38f989bfb384c2118dfc9f9f129c2724fcd873e1dda054c15f1f31029e053801101513c4630585eb1e211cae39587330ba53f2e19783d69f930cbc1ed4f938aea067a3b4c7691f2510362d2840d02ee077a3b4c76916ba1c647de8b5f0f161e7c1d78fc715e206bc3ce85490a8a051c0e2859f16c6113c25d867516c215fc5b385710c860f143e287b70e721dea7e3c78b1f8b10047e1c1ad1f213f06040808d1e193efe2ba8f8c9f7b0f8c7c34b0182ea2c027dcc1b901f207723b4cf930ed22bc47dc87190e663ecc5ad8549028e0cbc49181b50c2e161c7ddc41107b5185e0e4861706a53e8e7d181889f731da45788731073e2dac7d98b5a9f6f15c4321877a9f6b05a40b680269f671e047d04fb18b3a1a3c3d64faf8e9a05dc197839f06f13eb63a383f90f6d1da60dd87190ed22dac2d08fab8a923e8e0a381c48ed33e8c2d28f8515223bac0bb8b5b0ed22d7c3a381bb03c21e0408b8b651f5610dc21c8343057e0f5a7d5c7c516ce3ea635887b48ed30e141fc8e350ed2384a7d1c7811f453e9e3a387b69f4b055c0e24fa387de104c3db874716b53e863a384030f6d3e7e14c85d29f3b104c0bb8eea9f3705540a780269f330fcc7cbc1ad03a53e562ba83bb1f1d3e4e3988b6a9f233c0c0e94f8f82d6067a7c6c16f033d3e2e19783789f131ca439785d29f0f1e043cf4f8582d63baa0fec03d03f93e0e1c9818c901b01fc40688730fc5185e024820a8c2b185c30a856e80df07c430b806e9f030a442e94f7f8bd619327bec5ed0c993dee2f5869e9ef3011c0134f758cca02ec153829a90c70bcc4318802902f197c7ba45a780b6079c40b82130b4e16b40fd8f6d1ee9205e0f3880d101e21cc43a8801102e07ec2d48f749eef219c41d4f7581660a227b9c74d1ee315c432487789edf16843d54f6d902a2002420c84510813dae7a5880083ff079c0ff44db899e136c2cd4f698f3619ea7b3c6c71ea13d962388026900b079c0598285103221c440281fe9ebb02cc7ae4ee38cbe3b8a7b1c80310c60bd27b0c1e70bce07ea7afc0ad01953d760f382849e231b84327406f80de08a23bec04f1e211dd63ba85590ef93d6e412885790e2215a0dfc1bf037a009a79cc1eb0786107c79c4f5988460bd23f6c8750fd91f4e3e9800e8faf1f5c00747ff8ffe21c441c4f578c023d56367862e88cb111c26c84649ea720c443888189ea31964300867b0b6a217443988468f531ea42c387b09e9f00cc065406b80d615ba7a6c44708c921be433886e9e6f3cdc1f3486390ea208a3f0c7e110c53d2e439880c9e930b7c38148118c161d9c32647db8fb62042428c5b50fc221427a3c65d050d3d1640688731041089e2e98027044e174c01387511e8705e41be4f4190420bda79fc80f105b21d440b47d58faa20b279ec13b064d1f563ea883507c93cee0da83da9e7302c41f282851e6f205441a4f35860e0c2c5af4f33902a1faa798c44700a217f4231421183d2084240ac873102920be4078875105d139e3a6837b0ab61de2270c4e70b0a1382797cf0d03911fc642287f09e5b02c40684f2b83de01442fe820a9e5321c44024f278bc600e40ff46a58fb6212c2da46a18d4216e43524f2587220e1c1c98a929e470e2c1ca8ab29e43015c302821297872da43158bc29e3f081c0ad835a818b06cc062859a9e3b1c4c2f687369e370eac21e4f198e7a1d7a32ac65515f22d143148b42960303fc78b46558caa2c043138afe8cab18ac3168b548ca719542db86529b4708e41168da29e2f06bc0ee4efb8b463bea696cd2f1a5a15ba640cc81190615ba78ac3df1e271e543c985d29de33bc40f284a58372009a24fc4a50aae127a788c4470bf21192787c57303413c360d881b3004d3c2e2b981a29e1306e40634f078952131a782c4b50a0d3c0e2a787b69e03168c23684af0a3e140277fc7911dfb0a341ee4efb88da141277cc7910f5d3bde2d081ca9deb0ea42ba81a287b306b40ea41a58b1a1e3c2b787510ba5066e0d2855b03350f5e1ec859907ad3bce32e867a9de305c40db81e49ddf17042db869581ca038c34f46858d0a1a542e94eed8d0e1a5c2e94eeb8376077a774c38d0eb93b9e1fb80bc9dcb06bc0ef40bd82ce074a05cc0b9017a166a771c1eb07860a1a770c1e703f9) (q (ReplayFast.packedGroup 6 0x209e01f809e834b0694851876915462ef41ca882710762efc8348eae904f2ef45518769104e2ef441dc5a1154625544ac873d0c422c2451581af0ab6155458081c51f7240ea310c15f1f8e2bc45d383ef080606d48168b98834b1da45518bbd214606943108827977e41a43e846219546428c0d28bbd0f9e1cf436287990ed22a8c1ca895312ae1d743af871d0e46188470883ed107220ec43888671096209c2da87890f6a3d4470d86f705f237e20d2c769177a0e540d28bbf21263abe5de8769177618a47568bbf0e423abc2f687370b8619327eac5850b3e3f545db850d1771424e3b49069872a1c842a2875d0ec211342a7861b031a01cc849849e834b06945de4d598f1641dc3db8b9902ee41a20d2c769072a06945dd87b18c523c620d2c5a1072a25544ac8d590ada157c2b487390f621d7438c8fdd0f562e9c3c681a51fb62e626acc5a1072a356c4aa89590e7a35643d8875d0e323f743d58ba7210a3f1c7ed846f16122e640bb856ea1472ed45de8aa320ce1da23d8c6890e6a1ec2850cffd038e054c0ad80d5004d427e2d1846d0add42763c087cd0f3e190c84dc7190ef142660cf819b0ada01cc3bc861b09193ee62d28fb8891f123c2b75097889e2eda84ac5f10c9d3fae1da816f1fd503fe8338bb481f303e407f8026a12714c45155067872a01f43169066a1230e2c847c7410eb9423603e818ca117144483250898e621dda843c62d0ebd42163c7878d0ba5420e2c490818b321eba83fc5d31f121d243b9507b8d1241ea83ec07d1459419e833818ca0f71a042e9507982d602640ce483190e220c27e6c74d0e623f3283bc78b20eb0ffc7d350738e620ed43ba4fcf8db613cc3368fce9fab169423685271fa941c61c5906f8e821d7a836c107177141ae286862d089e11a424350698b4a0fbc08281e2a0cf153c3af4bc18c5218b45e0506588d2122a82ac7af06aa0d5c0269054a0c70bc42145061889e121a780c51b0a3a14545db8bb51e022ee282fc3fb20bb1cf482dc15f15e11f7e00788450fbd41660af8188a0af0c342988134a0ab17dc1055053882240b2828c1470a91413e39c87410ade05bc5cc504d8ad60672825c7910e621eaa824c55b0ada1dda823c7350f5d41162e28026a08705ac2d281dd0346067c07c90429f631efc7d8504382a24082820c5251df540fe1f98424a07b10040e9503b82a640e60ad8026a06f16940bb81bb03c940d63e1830b086940ce0da902c96bb03ac0e44b5b8f021eda578c1d30afa1eda30bc61706ae17ec1a94923865e0dde1eb82bb06eb0dd42b683768ed3248c5ad8fd715e21da47e38b5c8ed3248c5ad8769080a40cc1cc8b67086e0c2c3e35033924606d45ad9031880a40b63c88fc89fcf161c2c483da9f3b1c842a44b69895e14ea5b0c5a51f392d7e0a38a91836a0712509c7211f79248e5af8fe715e2248c548815f14263e645ae4a139fce2bc44918a9102be2d7c3b48b6907262d84492c1b51f45248e5ad8923124a0e740ab902d033606cc0d89021142540be0b7839d0f4d40b65b08fa49fcf2d6c2d281771fce3b945ae876916d2409e1f78b6b8e7a2d8e3c587b696c32d7c3b48b690b42167c5b58b630e4215142278b61204e2a44815c39320531cf43ae50278ed22da43908549028e2d6c0b78573073a067a812c32f073a0d5a810c08d0102009a80ec7c31ff70c8421e4b5ba04a2bc43b48b6916b61d0480e90211ff540765ad901d16d61da45b487410b3e2d8c39085450a923ba43ae844f028e2a441c08b61033602645095025835e1da45b48b5b0e8240947fdc1c51ff6055c7748a90a04b1da45b4901d16d62d6c3a0859f16c61c842a285490eba3ba4227814707022a445b0816b0ae6067a811c44f0a893fee80e8ffb16d540763b48b690b422d6c80e8af102ce40840e281472002405c548502196b6100c0d380bca03f0d3c0e2501d8ed22da42d08b5b035e40440e28a912037051c80cc163202f0e340c44fe98b42055c1d68fe9033604940e54fc19f82066a80ac157202706d47fe50118b4206bc7d2500f88d21542806c32506c9402e795835aa01306d420c5007828e0622802c7210eb9400e0da8fa4a003055c7fe4fff87c610927fec5a103893fee3b4872116d13fe620180bc9fef0eb40cd4fe9875a10f27edc7410f163f161ff87b69c6304140f04b658c4e1d7a3b4cfdb0ed21f045b5878116ca2bc47188fa116b63f145ae8b670612284a5b3c40508652d967ed87690f822dac3c087c516ce2d945ad8fd7835e10327cfc4111f153bbe789841107b60f7419d8f9e9c671844327476996be3fa457883fb1c662d6c7fb8a9102be1da42ad8f9916ba10443a68e311f151da67f48af11fee2a440af8fdb16be0fec7198b5b0e9a38c43b487791dde2dac3e687810df2190c37d8b6103ae1edc078854b1426186c099813501ca01cc5b18fd709153c5605c80269ddf2d7c7f48af107f6284c7ed87bf1c662d6c3a68e310ed21de449189251dde2d743c58fc29ddf16840da8791038e1ebc0728eef0bd61a7c332832f1e293fde7f48af116be0fec7198b5b1c62055c7df4fe98b4a3fa47f8c177082e3b927f4cb5f1c622d6c1fc8ff715220e147d68e130f163fa27edcfdb1c623fc45788ff916b63f1c21b840516b93fe67f88fe515e13fc67ed8e311fe13fde718857502d6) (ReplayFast.packedGroup 6 0x189686287e521822ef407f822b1c2e365c13b826d04e6026c7208ddf1bfe2ed431280390c4e3d8c77050c9895213d2863c1af1ff942ce2ee8ee08fcb43045de87e5161206bc85990c5954603fc70b818902c60e6c5cc50b3954603fc0a38e1707363ff45cc90b1177d1f968608bbd154603fc0af8e1703120e6c5cc87412166154407280df00b22edc3f2844f08f6117c71b50c382e2051284cc547089a11741028bb7176a167c0728fd309be42640978bb9094e03c427a50c181fe0ecc70b50bf8fbe212285ec75f08fe154285dc21706f93d0e10e8f429b67085c13f466f977a2efc3908545089e2ed429887d11b6511ae23588470cde1aac36d50b98cce0a6a85bcbbd177e42d63909028a167051c0af90b1177e16840e481a7036a074c1fe8ba6a1631c84774482b90a220aa7fac6270ec13a1e25484f290530d1412c837a8fcb2a8c016815f01fe08ac4ab89531fea01fc0d587e50fd2074c41b882907fa0f9417983051d0d42be10b909d865e0dd22b4c5690ef1426e0828faaa133119c2348bb9020e12bc2805097842e0dd222ec44d089e2ed4102c649093d080e07f83b3019a0a0432485ef08b9033610282031e9901de551815f0972167c29685230a5e2ed45dc8bbb00ee01ec23490a501e603342a3844d090a1ac47e74dc583523fb2066c0ff04562a8c4ab8953030a05243e983b30fd6208406682f31b89424e0648f069b932a8c8498bb500f601dc039815f01fe12e40728dc90a8e113423e8fd317724294078830502613726551815f01fe255c4a9818502920ecc6e480d30fde1f640d580ad03a1424e0398aa302be03fc115895712a611ec2b886492146128c24f8bb908ce1134852854701e603d47fac02d029201fc3eb87e49e8f1a9c2824f3d80ca15ba793c173004d3c8e33a84c49e431e6484e4ef18aea4262310c7bf0c41368e2d28ef087b310041ec48758b463fd20fec5e903f921ce1c88f2290e308dc6d1486b83da3cf2434c23f1e41217e0f58f4690b7079c793420f83d2083a196c1ed06590ca60f68328865707b4195432783da0c9a109c1e9042508560f48214851307ac144428583d60a12143c1eb050d0a2e0f5828a88b3110422c41fb83ce07ea0fcc1e703f11f6643887d88fcf21c43f347dd90ea1f723ebc8750fad213e43a886a906f21d441b480390ea200a426c87510bd20fe41f8868908b20fc42d4843907e210a3fdc8450ff51fa642287e8908f21cc42347d390e61f4a3fac8730fe916d642685b4908f211c2da4849909e16d23eec8490b69003e3ee800e8fb31f640075079835a40f281bc1af1fe305ac0ef4ee98e823ba27eac57320f13efe1d48fbe902f07ac40b4f73874e3dca580c5a516013c5e2d28f169e0b168c782445d888e1172231c44708c51c5e29f8716828b15040a2420b83de082a114c1f1045112de22584b688bf111c22f4461888e1182280c5a30a0111e62248478853707cc14d45038b46140a27fc5a309fd14162d185048a0f168c283433d83ea0cf277ac16f1de9078e2d281e283bb16940ee41df8b4a077a7d5c413206d3dd60f98f749e57037c06a8f01804e3e6c0b4819c9dcb3c045dd4ead808a137a578c5710c861de230bc0e5038d03fe84980ff1546185c515463d82ee105c0f2c5a503c918862d087310c7a1dd230bc621176a1da403e8af11c3e0e245cc8617161216940d7817703ba367408381231772144472446178ed201f40af8187028e185c732cfc7174d2bc63b48af1177601f43df8bbf1cca06340c38389028e2e6430b8ba71f8e2c24739c5a51fe1185e4aa81b5065e0d5c30b87190b3e425c2a24e6582ba153c0af8b5b16120fbc718c5a51dc92bc603e851d0c56122c2468469089a2ee47e990968c431da44aa85710c42190c2988af10ef615a43a6874b0946126c5cc80851e560e241148e651d5a08cc7394af18a62190c3df8bbf0ae21da44aa895915e20e245cc874d0ef21c6439985490a8a051c226849b093e11c40488f0d04160d4c198802701aa0702578c7810ae22bc458481af1c62385c5cc8fd50e9a426c7d54af18ae2057c578818d173201cc3a6849f0ef21134836c7190a8918863108bbb0ae21da470f838917321d343bb877b0e3217b431c8549030a42bc58485a520da05dc7248d9d02463c5a857c95512b23f1c5d381b51ddd41561f78fec8c432eec82a8b090b4a1f343108b9902ee2d8478b8ee5174e041c1f7878b177242b635887b89c371a8433a8e1aa0ab25540af90ad177e16847e38ba70f222bc45cc8731065e4152578c74708062bc2856c7990f9942ae294852f17722edc23490a9889e1222853c5a51602035408d802702e23c5a718c5a50e8e1edc1f78e309b6f167c8534db397762efc6d9852d176e1a8433a8db6a12703fc757ceaf2125429e07281c2a1272efc1cf8b99212628aa852c1d10af613d2851c46d0a4e128a780c5151e0204245dc506d8a2a41b478050938e8e41dc7d98b5b174e2c241f781bb20d31694718503b895e138a7cbc15f1f2d3abe7578aa29ea33ee4013484b96c2212a757c39f173228ac310c74720ee18845d38b0910cf04140f0c1bb082a06962d281e081ff2a8c3b48bbd034a219c5df80ff072a1c848348bbb1ab318a43b04867877a2ef4551873d0c422c242d2817714563b94209884b9ab22e9a41dc2230c31))) (q (q (ReplayFast.packedGroup 6 0x10d2887c63b210944363e0904aa2170a5c884c221004d0dde1cc8376a1f343e41f24f8b8ab615642028f8aa05b06ec8165107842e09ea818c1b52061086610c827886ef1014197837708694416424884108b1440e14c83dc86cf058c0c4818d028e01cc1ab827f064a08341b350c5835a4312880c40b086943fe1d58768a1fb19143ba50fb837204340ee447988f215ba87cc6a5107143de1d8819aa1eb11b427f50f38af21322878c099033543be254857ea1db14bc87750eb8e921c5a86ac04b08bd2ef62b6819e89c7165c2714bb788d23a1a03bd0d500ed2ed60818026974f167c0728fd3095e2c2623185f509c528ae0f2895582160444013407792aa2ed403b8a2b176e145c227854516122ef4875819b00e6123431687590ed2024c22f8e14973316848764b09961201dc7df8b990b422e9a877c0e509c52e9e83b8a91174d43b68408ffca1d701dc1d8839d0ed22e645dfc62d20e12c264aa8bb5177e28ac5db844f16121512515ca2b21d303942cf81ca8eaf14842578756a1cf167c78681c4961301dc3908bbd0aea3efc1da819f173205ac7d98b08a1cb1af443a50e3812e066a870c16b1f722c047cd50df86761c5a86ec74716b5436e32085d2a1b31c647ee50d78bfa3d32869ce411bd208cc6ef4f1d86a63c741ad504f82ae434a4aac95514553c061fe81ad017925660b68f0092ab01dc2b9895512b2026486b8bbd209e2efc2d090d5033a05b479581caa09f1c8403b8f9d028e06740cd85610ace15ac1c0904f0eb9435e03b809921a643560ab8076a1a70ed40cd50d1889e3c1a867c06304f543362278546a1971a9c3da50c588023fb2860c7470f6942de35e84fea157044c78b50a3816e03ba84cc177082e077a829c1771e2d3fce246848b0a863fca81ec4c90af21e72007cf77001d3ea62a6818c9ec703c40f24f43836a1e443314f278f023b9639e8fa88cc71eb43d5859b0be6198c34f4eaf8e324142732c66d0192133270dc7810f6937261cd90ba9b37105c85d4d918e9e0ccc38b4bbb8af21ed25dcc0b901dd2a8e0da905292af1e044a9c73d0f690fb602080a082e705cc1f647e581ba1f92339c6730f3901de03b8a2a90971cf43db4833871a41ba415c46d0a011f9e22785688fcb12cc26f445b82c60e340c642058c5e1f7442a40ff82f23c9a03bc0770a1203fc22d831f040a2edc28b850d176a2ee404d87e3821204d2350c147039119be7a685f50bf21eba102c0770cde2ed42888bb908b608145de85090d411d5e35e85028d4312bc2cf80e51fa6138c226868f0ad22efa345c7810f3919be07f845b063e08145de80770a12026c323849f089a15a45df868f0e061a9c39e87b50a8a16743bf87190f5d15a6390854488b73b9403b420581fe01dc2b48bbb0a120814047809b176a144428b8bb9176e12bc2cf80e51fa6138c3458462840b03fc03b856917760c7c3228509026e08145dc845b176a145c0728bb68ad3147428a8bb51772026c2b886492145116e04d85712145081603b850901fe14442868bb5176e026c102844d0a8e03fc04d80770a1219242b884a308e2081422d895512b2051c2cf80e51e5d11ae41582f283072c0408f80d501be19ba091c5c30e6d01de55181231096061c0398aa300ee060c0918189071a2e6435085a108d62c240d78177038e047c0ee446b954601dc0c181230312061c07f822b12ae254c2b48bb70a92151c38e87230eae1d64018844f0aa22ed402c85310a4e01fc5dd8bb908d61f8a350cf9d177d048e03b818301fe048c0398083011e026c0a38bb50eaa25544ac8f0d1b6e3ff422f8bb70fce113c3e88e3e82472a8c42581228cdf3c5c0e8c171004d048e0a38aa300ee048c5cc81d1161206bc0bb8ffd03be2efc312c3ef04071cf45ad41d181fe060c0a3856903a216845488e6483a32edc551818300ee1d543378185216d048e85887e51ffa2efa03bcbbd03a22a8c0c1807700e6048c10181868ad314b429180e5176a2ee423490a501e20c1409640779546060c07f8eaf0a92151c38c844d072e2ed42278bb70a4614bc5dc8bbb0ad2061c072818301fe0c1403b812d020a2c222b4c15d0a9e057c5848e310d620fbc3dd43978ae219242b484a083a32a8c5de81d1030206140a3818301fe08ac4aa895902961f9c5dd83970106023c04d8f0d176a3ff46db8bbf176e1a8422f8675089e38ea1cbc3970c4a16847fe8a91034e06bc5d3903d16110e5e25c8db701ca1f946c8839701a61fb441947e78a6242ac5da4625976e2efc5dd86a10cea366a0e8c18315463abc0e88d93031a048c101c15d02be3c5c58441d195463abc0a380ff12aa2564039817f0406069c0d787e516122e640e981d10e9a0fbc0788f43060a04b406f8f0c840701cc0c180ff1b6e3ff431286450a620c7c70c8bb50406121470a47e5834e06d40d78ba70fca2c22312cbb71776386c5df447d80e6061a22ec61b0ef10fb6198814483072a8c7b1845d1f3a18944a980ff0a8e15243ab87591c82060c41c83ed1c49060e1158f290fce07f46ef827104b2365c6f481830062015c2a8847d00fd117622e8f631546061c425c54f02c6057c5cc884b161111765de80ff00e63d8c2a3845d176e42646e48b089ec7189407f8aa312aa25640a381851b2e020c047809b1e1a2ed46db8bb708be3fba3f2c3fd03a5) (ReplayFast.packedGroup 6 0x1bac6958c7923fa0a9c69b85e303f620047a582d5059e0b5c64b8cf71a72359602d9208943f018c01346eb8b1e16341f78efd23fa1bac65f829f189620047a58a1f05760afc63a8c6f00b6083a50fc35d05f60ffc50f4d23880628e268fc3ff08022bca50fc5a5143e2bd2375d1fd109a1bac63c8d290566343c1e18c7710023d2c40a8ee31a720a1c14285ad000a02cc1098c9705be33da63bc1e70ac615942b3855503fa07e47b08d2d007234ec26c877d19611bae8fe8c770dd5326e18b87c69897079c0fe81f903f600bc2ee85e3242632541568c85028305046254c778b4a0bec17e867f18ee20040fd85e31aca0f0c9008b7c992b319c0a08d7898ef197c7a58815102e3b8c1448c9b000a0b149048cfc8cff0c0417e82ff0b4631dc1568d1f0bc619640fd880b0fc2325433f867b09721b2429b8d1a992b1e643e68d228dd747f43758d87236e34742ee81fb10023d2c1668c95058e47ec67a521180b6084a8dbd1b701e2169c1639211055a31d2908d2110cba341a8dbd1b7242a0b346525215855a0b3463752139afe0ab46434d659aca0ab463f51b78cda197416382cd2421361e6448d211b02359c15685dd0786361c0fd865d236d1bae8fe86eb191234846b382ad0786361c32e85e3242546de8db88008dd7168c305920f0dd61b0c17d82c7059a16e432b864d2422347c67a8c950bc6016c0fd88011e96083c1b18d130ede348a908d211194a326c2f183c324270a1c7b681faa42302cc2d382891a0e20642f18f2903f5483e30585a30cc21b84361520d8fb6084a905c39d0345482630382129ed3197c7b45207906e208a902c15723e1480e34887cea20f0e6c883520187f62bd28ffcf3f102d47f64268cb8a3f7016c302821294430e641be4a1f88062db250ec5a3143e287428a8693144147e61a581c8a3ef163c2c081c8a3eb163c2c6832f07bd44f689e8d72a3e7017c08c4a1d8b46287c2868a1ca3e3163c8f7c581038947b62b185650ace155463c8c890596320289ecd8705ba341a7b4c0b3227a0bca669c15723c1213610082090b1e16342d2858118e20a8c15782a9197a334c6638cbf23da3314211884d19aa3da436286d519a2336c305864d0ece335c3d7879b0f9a2c0c8a38fc717093da665f8cc7198a108c32e91ee909b197436582f51042208c40a884d050e0f1c660834719ae177c7b451ef85ea208440a8289050e02cc1e18c8f05c233228f6ccc719a632f42c7858d0b020cfc1a68cc107be335c3d783c70f362e128f5c03503f1479e8f38d511a4e091467151e98aea1dea8f3d1e71a6a092466f51e78482093c6754191832205ea89ed13d0511479602d860505ee3d1410951e3881e41a28f0c0e30381477e234851109e9477608b8faaa3b70c242194c3b8a36145428e8c3aa3b3198434d4141892a17bc0228462817f050405f80269ecf175c7b351d78b3e03b40e451d58a2a1ac43da854b09e519063208778a3a701142f7849508c1392e7278e030daa392a6d3c0e50d3d367e19084389787145c868423f847e091411c82511b3d08fe11f824b0466369a11fc23f1b412f063b48bc117862f428e8c0410149473e1ad81430679473608e81290a01472e26b8536a393189c49951c78bee082a8e2d1c51392146c4e051c58a3a145c4ea51c3a25a19328e0c093010e009a11fc23f1ca946fe314875ea2b71cf48ad51bd881e10e28ddc55b081e38c28dcc1b5039146de40a8286a36b06d40e351b38af213ca8d8c1e30b2e15ac28351af895213228d6c5870b120f728d5c28d056546a610d8618a34f12d401351a58a0a140c2b5859703c9468e080812ca34306bc0e340f9a30603e4252d18303c606940ba84a4a33f03ec0808026a33b06cc0d881cb811e020c01341c1838216240e5519b8f0a1e7a8ccc133026a429e06f90a6a32f026c09a51959dc2464e3188845101546460d7918f8b3e07128c6c1bb0349462e2ad856b0941459604d9164a313038c77b51878e8e0d928c2c531026d430e0db90c2a30705c47185181835e071242cc6990f59016630180590c6201fc3f4885889fb13f429b517f895213da8bec6910f5945ee14683d6a2f31e441ed51778d621eea8a5c163229507460ba81d0a2eb101c21c5173881e04140f151718cea45be3c287a0a2db045c0d2516b889e38fa8b4c0e30571459e79487eea2cb191c298849ea2c71a4415c516187fe100c597417b827e05ea8afc691056545760278f4ca2b71d1c55e515982ce058c546460f89e21ef2306c60f0c1a15ba8abc50105c213fa8aac2d70a0d44b62f6912c8a3f147c26f511fa23e062a8a9c68f0d2203ba8a8c1630311453e6c5879b1b1d45363af854f0311452e0af8b22a29302cc1425147880e3bf28a2c28d0561450e14683dea2830c3c15c513f890a38fa89ec82d104544ee1fb8424a2730dd41a28278a26f1cd43d4513587461d3488b51338c661dd283ed07d0ed144c62b88643093544be0608026a25b17ac3d4512b822e141a12cc40504b144a61e083e684b31d341d18f8b065e1de41ba835706aa01342f882590415449e2059034a24b1484281482780c6209a891c5a120954486225859aa23f01cc24f48578c62215c41c511d889a137a880c7c507460c2c880511b9f8e28a288ccfc7172d445e3e28fb6a22b3f1c5d75113875e10d2888c30b080e)) (q (ReplayFast.packedGroup 6 0x15942b38a20993b355c11a8d0a992b1bbc69e4c85992a32146324c9584a209346a84c93991a33dc62c823119bd3236646822d046e314a646cc5504863372645c6590cf932263588cd4990b093c1288c5c9907163c2c68fc899033204129824719d53206632824918a531fe683879b1a1531ee6bf879b1b0531be8a78d6a98c7318c6378cdd048a3412637c239045a33aa631ccdf1a6a08cc67b4c4f8b1a16048be4c4d9a661bd469e4c3b8b1e16048fc4a1d8162218e1e382851037206c7bb83e4909b10b466d45a98b5234a420e8d26908b107466248418d623632410c86323d520262c78581038d1fa62d2867f87f60fe41fa8b168ccf459c06545ff8f4a1f32001c0030b02163c06481c68b5b331c65f8423198913f600f85d287a71e047c842df88060ffc59341f980ae48220a0c41905860dea05ac363042101fe41182f6807302cc1444003a3fa213433f82ef000602d401781f91002200c7a58815104600e403f82b91912483c0a08c8680ff21348fe867f000602d401781f910023d2c40a8803104600e4153807e841b16342c0820c80ff16342c082f305ee106c362807f1b1a08363e687cf0e621eba01cc07305de079c15982b107a6083416f920f04fa13f4330920f0b460bdc36286c30bfe00e44348cba89fb483c03985a30ac6155417b86c509fa039c08f84a31876333a27eca1d0b4a168c05b811900a6198436185ff0426340c26b84fc85bf16946b38d0900ae083c109835d0b5a0a1c1df83c31aea106420d82f2841b083416f82db05e6359c20f8d74841b16941068d67194e3d7417983bf078e0f0c20d8d471aea0dcc20c43d39a2a34849078d1d10d233d416e8d17083e0bca05ac0030cfe0bbc8fe884d016a0acc15883d319a912562d185a509290f4e2d185a5241e0f4c68e8c650cce12546514667a41e358c2d38d0505ba08346b88821078620547ae43d38bba07ec4008803102a208c1e98c5718be199c62685a71eba31541e182dd18c1199e33386c50db2365c26b811f09f9199e17a841f05c231821e9c5dd03f6200c41185a30b4a083433383d3092b02dc24a46678b46135c37281270a6d0f4e2ee81fb1006208c17b86d91a3632842d38d02841b19842d18613189e1b0a05ac00323fa02d41538c89241e321c2ee81fb10023d2c0a0c14105a631d20a0c6050426016c16c8c6e816b000c33f91fd07a6200c41182f707a620047a58cd500ff1b142d1866705a61b0c16c85ff0c1600e436a8ca52422341a01ccd052422328a001c67f23fa168c2d28141108a000c15380bb007202d403f82f5041a046416a805f18c2107c62f420da3fa19fc0a0884500060a9c01c80b500fe0bd4146820d0fd2107c663407f8d9601fc633420d841a3dac1e940b5816a0bdc3658c668fd333241678cba841b1a9c17785a5041a181c6b2821105d632941ae86cb0832106c17a43d383ce07f40fd85dd0bc60f4a05ac127016901fe2d186c50d961b3c03f8539093235fa2d4c41f08423522241c153038900e61538845007202d617b807f8da21b2c6be4039805e07e440487e9054e211401c847b01da02d408f82f700fe1b2c02a8ca4816b168c6278536807303b46314003a3fa19fc0a0884505de21341598003100220247a5881510821fa437580390bd200f405a85a918f6120c63f84d718c531fe68d8d610cbe205c7718289194235bc002920905b6340a63dc4590972318c17b807f0da2001468d8c778cbe0a22631c5a30a66313e36282f68b5301cc2d185630aaa11ec24e84a109ae1bc429b811f00fe015464740b5807200f42f4866d108a313c23d85a90169313e17b86d1189e135c07385a30b4a346c631865f102e0a2465080ab23e5313e2d185a50d8a1b442998d1b18c6197c40b8289194202ac24ac11b23e502d601c847b08b2125432f8289016a0bdc36884c8892b315c68e8499092900e601c865f1a31000e0fc800303f51bae2fa85ab809611922d4c5dd0d9e18048c981fa892b346c36882f6807334646ae881705123b8c64f80051ada482416d8d008007179c2ee85e90b5616a42ea80290002000c01780390dd60a2440c8831092a357465a8d7b0692350c1e3832a892b136423084950efa360c8e98c6a892b313c24a8cb6908b079c41288211e5220540fe81f903f6000401780390baa16a42ee85e307a60a9c14486eb9a3232bc26c915c87a732546bf41418cfe0bbc8fe884d05720ac41e986c505ee209479481f9028207ea1e9cc7f0ac615942b385a50aaa21140fd86eb1006208c64682f30836107c21187cf190231f41cf83d3083121162ee85e7190e322c64687670f4a1f1a0a0c5dd190e17a4642802f02811bae0fd880710163ddc4378845191a31ec63f86eb19160d543878c4b0f321c9c3aa87cf083610b48948c8298971f1c1d787cc8dd71e943e387550ece3d5c643467f8ac615942b385550dd631dc33f829f057a320233fd1fd18ee312c40088150dd619fc6c38c930b4e35e464e82cd1ae935e616582c9194d324e6bc8c929b0f345c1658d209af302cc144865d23da0ab489e467f9896200440a8f4b0cfe197c40b8289000a4824649cd7905920b0c6494d79993a0b1467f4c778dd647f44268c791a5635e41598d0f18ee20047a588151b0e34e416e82e119ee169c64b4d878cbe205c1448c97000a0b6c9048cf69af3) (ReplayFast.packedGroup 6 0x81c01587790ef60d1c1a887c5028a1c2c6948d271a6a349411e825319ee3164031858b06f234ac11483c106be184c5ed8bdd0d6234e2385c5670b1e05142b2841b04563b8c64280630b16361c1bc82290c2635f414782e9092a2014385824f0efb1df468e470b8e1631f22c5c0630b1e162c2b3840b059e0b6c1148f931afa35d4063402b8056352c001822b064e218c2058611193a08a2385cd3f143a344a015cd4b000608ac1938863081618441148063003e0b6c16e82cf100a119410481ef071631646878d39192e02cc40b8819103a21b43f8870b055e31e401580ca8e171d542c6858b1a6e19ac39585d31a761c2c3cd85df0e4d3266152920f05c9321e3cd8c9498a712a43c091d490c710cc1934465864e000c115846487170c9c001822b071611968f38d1b0c22119403186670451206e3778f7e88cb119440d8cdf048e316240dc24d0482314a232cd2719c6090c62e438b998a1194157838b23ed1df679c8c868717000c40d8235049a093c23282a50efa20142c6858f064e451c1a28c9f072a0e2c43183ef19320f0c1e08d109933476c51c48638b1a163c1939147000608ac64c8863078e48145584c9f868a000c40d8235049a093c23282a50efa20142c6858f064e451c11585a5193e2f7c591840119320f1c4314c9f868a000c40d8235049a093c23282a50efa20142c6858f064e451c2d2916100060e242c6858f064e451c1158c9910c60f1c9028aca90c7350462d8d4510c633e264ccd1718ae33d468e886385b635ba40dc465055e0a94001877d100a0c9c20d8d0f18f202c440d834510c6349240dc465055e47da232c0030efa20142c783270836160464c834706a2327c69b8d2508ca19741e3881b050d327e64c8c9f06a20824103858f23ae3d3264fc003064e07bc104877d19320d441a385670b1e051464f822b0ac6159c2aa8433087a067c16782b51aea3214308864d0ca21be424e4c9f9932163c1a88003041216040e48c9f1dc608ac151849505ce182c32686e71951327e64f8235046e317264fccfb049a315264cc003064e1df42c685810f5e20142c79147197e327c64c8d4319d233126a1c5a51a2b2f847e38b2499d316941c58c211e022d6264fc22b193a08a464f4ca99ab608d46864c9d998a327c126806318a1326664c879b1aa6093c11a8c7b0c22341a64ccd57193a093c3088c7a992b169464a8be108062cc264ac5a508020ffc5924805845634a46a4824f049a08d46b18c5f1a1633f23bec3270ccf102c21945ed8b1a162c35c866a88cb3404687437f9e6e217a193c0030b4a0dfc6bf8d6b08ca34ac20c835d0efa199c2f69109068e0d4416782dd064d17b633385a5083208ac8f38d1b0bda088c167864d192a0aca3becd7f0b4a0dfc2328d2b083235ac0018c9923ce346c1b983550ece34f2232cd6b1afe0dfc0018d150efa3264232477da252000c1bf8d7f1ad634541158ca923ce346c11182cf05b60dcc159835306aa3dfc349877d19d2201465c4ca9a252000c1bf8d7f1ad634541ae9109059e0b741b9832706a2350a193ccc71952330465e8cd502760f1c32f8327050d44a61bf8cc89a2b169420c8d151b0d32666b585ad1afe0dfc8848c99199144266b58d4b993e000a64cc20903de16342b285550446088416782db05ba32643bb8d91221216342c585d30cd61a0c77687cc9933081c0f7858f0b1a162c1a8817322121cac013866b055e031a232cd6b1afe0dfc00191e71a3634546a582cf05b60dcc15882b306aa17cc3b38cf306a6011c2328ce9100b09042f4803d1a92344c64c8d3f078e20126a5cd4b0482339a6b5cd7f06fe35ac8948d439a8632d2894c5a5073e44a26b5ccbf1afe0dfc00185a5069a35ac1cf876b083235c41228ce69ad70d3465f8d7f06fe000c2d28d6b073a44a620c8cc89ad708ac1de8d6b06da33226b5ccbb045a32e2333cd431ad502b601a80ad0cce07fa884c5a5132241167e3890a9f930a8c1734d158456169420c8d2b1a9608d41268d14864f3d4c1934ee39dc633ec11c8d509dc708d41278d049b0f352c1278d709aff16342c7828d07be35fc1a291ee993f327c65f4d7f9b0e16342c7828d07be0cdc0fa91f5077e000c11591e705620acc68d85eb1afe18441148011003e174c32b846519d232e42f4803d03fe200440a82871a1e090c62b4d878b1a163c14683df068247c26c1cc51048632e26bfc4951add35f62e28225004d35e666f8c59049634d26bac03f00c6027c11480d7208935be90785a905ce18441144d6d8ac6155430886f1093a19426b5c7cb1a7916a6031805f05cd0dfe2c7858d07de3bf43f48d6b0b520fbc2d2837f07f60fd44834d6b8fd20fbc2b285671a5a0dfc1be837903e20884198858f0b0247c40e3815b1a9b036c013437f8b1e15942b3858123e2071c1a0815b02a6036c1bf81f12211351e14882b29a8716342c08d338f56480c3d74d2d8b4a2644200890a99d3158c2b285670aaa33a469682411a991fa62d287e905be1fa42d28b191a4310045ea485b9e52216a68dcd1b1a4e337c1178cf69a37346c66e824119f5346e11a822d19c534667a983289a2b33fc6308d0b8c22018c1144d038cba0a22680c2a3039132d63e58cda995f09446294ca7806a07fa652cc5304763372651c0e3038d32862178cda993f32ec11a8cc49443)))) (q (q (q (ReplayFast.packedGroup 6 0xc9e19383da841b0b0c15d83dc83ef049441340d980061da410684fd0dce0d0c1cf83b502822024232833501b207dc3b78d3c81b307c42b18555007e0dfc03180a5013e08a409385b71afa126c06c8f4c8dcf0d0c1cf820d09fa32e412186e703ee1dbc6364343841a13f43f4814108ca0d0c197877d10371b9c65f477d883607dc3088cdb0b1a16043e5881b0f5d07de0fb8d7888cb163c2c6846489fb05042c7858d067e11961ed82cf07bd08364048003041a00fc0248c930ed1083600187e908ca08343f4858f0b021dbc631834b0389083600187690282106c2c6858109fa1f3c3e5820d18c61bbc3d7834f2025083619f834b069a083227ec0030ed211966868d3d045a08dc11c8cf318da0e2c6c2435983e60a6c2e48026841b000c2c685810f5e0d64344820a828308342d2841b09fa10640a0839f07360db4001858f0b1a160466d87cb0efa071480f834b08ca1eba3bec41b0b4a13f420c8141073e336c3e5820d0b1e16342c086f70df7407c3d7420d8b4a106c27e841902820e7c3e78cda8283169420d84fd0832050411582170df616b4164830719b608343e6837304d6169e6478cbb197a169c65c45ff8bfe083237dc4fd057a16b20a0c00302821da21f3c6fb04190dce2b285550dee1e941f34141883613f440480030b1a15942c085550b5a050416183731032012410583470bee1ebc3bc877c86e713f420d85ad02820fbc40480030ef60dca2f6c5ed024a33ec671823118b9206640c883d19d608bc682483d847a092466e481999f635441198ce2902317ec10544fd89fa3322402c049238d13f600184fc8fdb211466447e980061da22d5c5d50bd2179c2f18d7b0b5636223bec41b19691dee2f8870b8092082a2f6cd1b024a3294123822f18a90dce2d28cc91972331420c822f06e632ea2c5c2db04f113f62d283fb07ea2c1a232c6ef18c61da21c5c5f107150f9e3bc87ce871709c4021820a86ff09946854327857a0f7a0a0c5650ace16940a042f99902338c62e824b1aa1048e2c685810f5e02ae2b285550f961f3437d877880571bdc3e64003800600ac1648c8f000600ac16582bd197a335440b800305fa0c0466d820d055a0aac3e687cf0e6220647948c7119ae32e42f38ca680573324055802b00060bf418085650ace1fa41be83790666088c0f88cdb041a1f347768d2d198a107466340ab8b1e163477e402b99b6000c17e83010b1e1f3c625839f1dfe1fa46644003800600ac09180ab069a04e66c18cbe815732fc091832700560ebc1cc8003045602ac09c838b057104e62c78581015647e401540ab8272048c193802b073216342c791470836000c23282f903de081c104833f06960a8c2c58251015608dc67c8cfd19ea341c1e38c7f06fd02ae2b2858d0e2e0c9c01583af0732000c11580ab1ac61844114864d003e17b42e940ab8aca163438b8139064e00ac1cc8003045602ac6378c7b189618442f684fd045102ae2b3858f028a04e4193802b075e0e642c69147000608ac64a8cbd07ce02ac6bb842d1b1d0f9e6b9842d1b1502ae2ef841b01560f9c1e38cc08157197441a883d102a1f8442f82891de60f1c05586c51a8a35f4326458b98be31ac62b8c6718b61e6c1e3837e85f3323415982cf05f2090c62f8c6118d6321c63342f999ca0be4673446582460c9c01583af0732000c11582af071732340fb86110bd608a432680111ada1a4c7a641f783ee31941218cea83ef0914657413980560c9c2c0858d0f5610b43d78123075e000c1158cbf027207dc1c5825118a10e2e09180030e16090c63241f78c22206a09cc02b064e16042c687ab085a1ebc0918003191a07dc64c870b0472094462a4123997e336c0918799000608ac193802b073204e42168c4b0b160d2c8f84123800608ac193802b073204e4685838b024616342c08cdb085a11943d78c9919711196193802b073216342c79147192a332209cc1390056213419341398716048c193802b075a0e64001822b0b1e159c38582390ef604e4673846519fd1dee193802b075a0e64001822b0b1e159c6728cfd08cb07bc103833f0696018c0a282290ef60a3c6be41398716048c193802b073216342c79147000608ac09c849505f20b8c17480630c2608a217cc58d0b020a8c1538cf10f5e321c67641398006048c1c5870b04720c9c0158399083608ac3be81f3051e20146318c7300c60b441698229192233bc2e286cf05f2209441188310fda04e41a0846500663d7a09cccf106b23384020870f0782009c09c832a900b30ec015477d864e00ac1d68399000608ac2c78567056207bc103833f069605143bd8c751e7233d23bdc0630452027c3098d7d01f60ba2385c32700560e642c6858f228e33ac6b18d710e160a94157877c8e1716342c08c7b0f5e32521c5c003064e00ac1cc81f70dcd048e091802b069a0c9c1cc8003071632fa373c22b197208b41228cbb1a163342232c22b195608b41228cad1a1632da091c02b069a0c9c1d78399000608ac21684650f86162c6318063045216dc091458b9a161bbc37382b9092a0baa232c02b064e10b41a785670b1e0d0c0a2834d075a0e64001822b18961cd43d282b3057207cc24a8d7518c62044175438b845633cc11682451a1a342c6c2402b8b1a163c1939147000608ac2d185650ace15541c5846503de) (ReplayFast.packedGroup 6 0x475261dc3e322e12f6e6fe841d083e37e25e0c5a1194528860d790688b4f06bc8f142c186e616843f682c1038e46840d385a70f822f6a438c78b1dc9169e2d082c1038e166480e8447089617242e285bd0b4e10f47b787ad06361cc434f91c309be14b45e08e4c90430424299442f826604b404d85328583407434a887105821dfc07280e30fda0dcc22385c50b7a10bc0e688210a1247144a881ad144210cc18d81250c9a127a410c1cd0896112441091cd08660fbc51081ad10962692410c1cd203a20840948433144206b44a848218b8a172436188211c8921c63e086a38e621ea2217c6a30582166407187ed085e10cc1f791e310e110be217811d034a23fa160d01d0d2a1fb42d083730f5e1cc416081a7035e2f6e8ed8a2187de21c47f686fa90e3247c5b5890685831684225853d1ffa0b042cd47ed861221c2160c35105811a8e184843c86e71a8c80e85c90b7a055c7f48ef70f820dcc3f646a38032112c2e485cd089217142de81570382066c87890e323c20394092811b024e082c351843d0a020d6c39b87c5238a1b0c42688211d9d287619087c50879185e2cf861692c30c548b44871880e10ca426c84d12e119462e285bd0ca20f9c326486d8b9216f440c869d10d3111c225859f01ca14bc26f48638b42071a42dc79d0af2132406481c0909b258433a89669033167c40c4845875a10ca420c1571f7d20f628791ae904f0fbc219482192c61ac44b344838a5a120a40dc7970b351bee471878b0df52066223844b01ca1392408c5a309f920260ab81c08fdb112c2e484490b8a16f40ab83ad1dee43c40cd90e30192039432581270236049428086c309361fb44eb89cd21a227723f6c49b0fda27544e48bc313b51fb63f4862923911fa67658e8f0d963b323d3c52d09bd1df6134820a8df723d4471873d08021eda34ac5c90b7a1a52373c7ab0b32071235cc5990f590f9e2988482847f08fc1f388711cb2090c6d445ff888e11242b984a08bdb153c0e945ab8c8a09fa2d3c3150879162e0e3834f0ac716647b74555863a10f227ec5a1089614f40da87910b35126e24d850d0a2e271224dc9d30a22270224ac50d235d120e2238449013215cc24e44658a62027a1f3c23f1b56397c1188e6c879b111c2249130879715d47e64373a312369a1acc5750a7a11243a6816f0add0d36100830f05010d0e1c9818886473a2c73b8237045a36c41c58e6685f30a3410482b084bf0f342be83ca83ef18ec86d413984be04e40fb802b18e232e44108cbe84bf097c16085670aaa1e9a160c2c104be048c17c83230006168c4f583ef064e0d0c1a68fc71f2215ec8ea8a330f8a4444514434d9f8e3f945d68405173d0d0e19387b70e7a28d2193c57d1fd90c8e00185a513fd0be60fb825f0582000c09c876900560be419182cf05ba32fc6478cbd1ed23352191c1f704be000c09c876905820be4091840704f200fc04183230176169a191c1390006163c2c085a709060d6217cc4950b150b0612f812303ee10ca136c4071ee9097e001813921fe048a09cc12303ee04e468d8c930732206a09cc1f704be04e2135cfe51749097e091825f073207dc40d425f824607dc8f3866706fd096e008801b01dd08ee35d86b90ba507de0fb8ca1024507de664802b000601dc0fb83ef061208ec12d8a2104be099e2008d2284bf0fbc12d8a2106160c0c00185a30b4a32f4160825f15e62c7c59082670d6210c4684826b1aa9099e2d185a5163e2104590425b857632f211dc58f0b1a0fbc1ee82bb0582320c18583030612000c2d182670806096c66a826d16ea331465d823b045e08f46288cb907163342136c6b1148509ae11d822f047a31a4677838b1b01099e2d185a504ce097c58f42678b4a097c6448b2084bf096c66283631975096e2188cda83ef163c2c683ef05060f740918309198e0f0c0018a288283168c8e541238056000c03b40d988c6137a055c153004d00ae20d80d90b5a336c015814101b208340fb802b0456336c2d6841b024602ac1b9825f057a0b242d3420d8fda331a0fbc02b01b2336c2d6841b04d607dc0918373015507de01580d90b5a336c20d8141860e17fa015c0d919b616b40a088090836000c3f4802b0246096c20d80d90b5a336c001880902821fa401583e70246159c2aa82f9103207dc0cf8349064d00ae2c7858d0dee00ac19183730ef608342f6425b8092204212ac1f503e60f7a06cc0d907660504404841b0b1e16342c08255203e071466d804706821f3c3e583df0f5e02ec8a9425599b6202407280d904aa096c1a5834d019a32cc6b485431ab9096e12a841b01b20ecc3e587cf0d8a202406f80e50456339412d86e30dde1e9437a86891ace358c2d58d611e9a18046ae8481007a465212dc41b01b20ecc3e5858f0b1a160437d4255883603641d987cb0f321f3c40480df01ca050412d83bf0b1a160413382550f5e34dc1a6834f07d6337c658885b10710956362822b0dc61bbc3d28689189a34e469a8d3b1e9a18042ec8d2f090218c442988551e96200c12a8cdf007a3b8212ac25504da33dc62c827583d221a2133c41b01b20ecc3e587990f9e1b140a0822b077e0bdc90383ea84b70364115827504e6096c1338cbb1972314466881e9005e17744348f6b1dc10c9e2c7858d064d03660a080d90b1e16342c081c50682)) (q (ReplayFast.packedGroup 6 0x3f72301c525193d0dde23d87211f3a15a422a830f06ee1e143cf84bb078a1eda1bbc18115610c3e1df87210ad211540c0814d14fd06063ad875d072a06042a886030c62215441b83e51f0d05d61bb8175061e40dc4788be9035e400461b872121222e2c04e8c6a91e3104c478430f82ae12e43aa90c70f8e05ac78b83ad1a0e07047c7843d0236017c01f80b70ae6028c18780ee938f43847ea49b7a3c201da478d02718111ffe28b9023089e3fcc24487591f5105d61bb817515aa06bc3ff8be911e229745808147137226dc6478f9d186d23c60d78ffd216230da3ffc37702ea26e44db81af0ffe051c7ce8c3711e229723ffc37702ea06bc3ff8ffd186d1ffe1bb81770ffd05d60ba81af13c6051c86689c713923e7453388f11885278e7eb84b9218e33b43a08add0a2e408c227872115da27944f1838d02c61d7c2a88a7719c6070423f8183214e36c256ecfd7218e33b462190b115b933b66768721180122fe2078c2682eb05d43908d0502b6342c68685a12342169c45f88c3184e102483b8a509a1b1d044f289e314ee03e41f7840916c6307a685cfd71306261c60085a123421cf461383ef08122d8c5ee4c27835e309c7184d0582ea1c8486385a714ed309e0d280b7027d05d60ba8925a0a2431a478cb01191d05d67eb817515da3ba460041759fae15a42268f9d028e1ffc0ba8171038224943a08ee90eb623c4479861b23162aac01f8d4c924b260c4c38ba1198e35323ffc6251c610dde1bb87ff186e24946358719184e145c22790cd028e2e62492c377167224943ff8c371a0a055c2b9816f0b4226e44db839d034202540448f0d1e5e05cc6a680769a0b2fa40ab8f01202630223ffc92506ee1ffc59c4c6ba046309a3ffc72102fa05363c0856919f61e7c22b84bb1f3a06a41f287ff029924961bb8b3915aa249461b8c6b17d21cf47e3905b18120fbc8194c6b86ee3f9459c492586ee2ce43908fe517d21cf47e382030eba30241f78381072a0cbc84b8b8a86ef24941bb8c6b1a0a2c843909023168615cc8174d098132341e0ab8ff69a0b1c8481190911686027457f425d8ae60972679c5f522b933b68118bf298d71e6425c875502ae0eb40e0819b19da40bc2b98c6b21aa1f1c21e81250a7633ca12ec03f08660df4092825d00c6028a676c15703820eb40cd87990eaa1f1c21e812519d912ee39084bb0a890dde1bb8d05164224943cc875507321f1c39e8b5b07de10da682ca8b2162249267bc2fd08690dde67b8377124933fe10b913899f715a43908cfa86ef0ddc1cc8cea86ef1e643aa87c706ee33f67e38a5099f706b43c284bb8afe12ec3ce4cf7924a33b467b8cf9828e3e7267bcc9123c242c45554c91a3c22e82492c92519222d5a67ac62d091932467f28c01073233ac53b492599222492657cc951e5506762b98099192a32bc0ce4cf183de0d4a677c51714cd32466778c910742247448d815719e24002648c3a10b4212e4801902f0ae6338c6798c910a7533ce7e38c110a2e3fba677ccef123a246c0ab9001075a33c60cd81b1036640845064cef8b42400c6774ceb8816476a673cf0d191d24966738a8b124a2cb47ed8b210e7a1e2c3db83ef0732476c5064925924a40c459049258b42058c1c6892499cf339c6758ce719de1cf47f2905b07de06d43c883dd051a2e82673d03119ce0e6439e8fc720b60fbc8ed8a5099cf40c46734cef9f8e3f945ee4ced9fca290a675cfe5157533a62008b6299cf3f1c5644ce585e22892651c1b51945338e86a8cc108bd33861f1903e99bf1f744324cdd836a1e448a14cd7836a104477f4cd587f610a2668c411213902760ab809c999306d477e4cc781d233060ad81c0997f06cc06d81c6997b0e6c100827887930f2473f8ea3078e3ac21e4c3c91cfa0f0473d43c987920f0c7504cbb889214f42b740d781ae03840134cb9819a0a024acc55b12b117be08082210bdd32de19a8cb686473b041bf8322996f05a40a24cb58aa615840cf4bbd8ab22ef2659cc75045132c62c38599038532be25185730132037c79585bf0b8e3d34326918a8fc70c3429487e2896b06cc25a80c6995b07d40f8837a99571684328c599038d17fe2ab904c8bdf11c403844a3813219442ff449d894612742f78f4c9953017c01f80a2994f3a0475283c71d6932960d881f5067a17347864ca182de482a64fc6bd21e90e960b78097074a068a64ec3b121c51c4e1ad83530e260cf264cc10f1e09325e1788768920724044818026992b05b4044819c99270a5c14680ee9923055c0e081270335027604e90f697332e6473281c0991f16848504c8d9ffa054c7bc81c690b71c847ce814710b5321e084882b8a4e20aa642c7191edd320e2d08fe3178132061fa83f9147131ee186821718f531fe2989196827f05d409f802698fb18a43138a9898f7191c04d839b04fd31e611c91e4869b0eac1a64c7583e235f216fc3f905bd31ce2cf90ec98e317e42314c6f8f023eb20c8c061032131b62d091b498d70e647c547e58b3e1f92634c413205907f60f381fc98cf05ac7754c658f160fd44254c638d6246cc3dc4c618f02317e1fd8f908a0714142818475234d317628e86de98b7144423484f298b31e140d6857e98af0d6c1a987130e6d31560dd85a50f2216742cd4c5182d6068c7dc9020989b12a48ef4c4b8f16) (ReplayFast.packedGroup 6 0x2c2426f4093812605640cd427586521d041c382748657167c801427587ee059c1b282751dce0da43af842903ae1c6c0d4805b0c0a08e4195882f04250ca67e881ad07e60f8c1944da78eaa1f2a6c7c3e31c55360e2088fe686531e147de8c591f320f440ea83cf0f421c6c32d81650166360c1944bb7873a3e3225bc5e903fd02e605c84b68a17142c5db455d8aba166a6c5c2771c810d963a0816706c936260da86169b0f167c6c2c0ed038d360e7a9828898f31d041c383f702ce0da43af842918f2075a384c5310e1136067028d9d048637826bfc4111c6935f6178842a9af70a348d64d7987de10a26bbc50d219135d61c3913a9a43100c6904d73876234926b8cb7f0c5230426b7c411042e0c1c1754d6d82ae40926b5c3df0b0e0722635c2a318d535a62d091b89acf462403b4d6382ae438a0cec19d0a62127264acc951e5607026b0c3fb083238d269ac157192a3cac1868d349abb05bc1ce81a09ab71cd439685d299af2b0466b80769aaf14648304d53828e0d6a6a8c3fb0405315e2088c569a9b11247b24d4b8e4228926a4caa317c535161cd821719a1350e2628f67090d350606d80fe86cf11b41b34d01a0f230324dbc147136d11f60a3847c997b0bec680470f85f632f21a1c6911df109d63a083870eb904ee1c988331dd20d0c7c1836506d21c3c09d8274997b085c65e4275865620bc13a4c57865e45ea2f9c35b0be6315a69fc7210f3d01c603880269a7b165c0e44d3b88220baa081c5271df501c607f821d0106040c23a80709a1716f42e2864c8b6f16dc68547538b8a17343a98cba903717342e4844b103534e62de85c50c950bb667682fd21460bb22e3c5bf0b8e1932385c3ad1a1909a6134870a9a6f0b3c13d4d3581324612697c05121ad34760da85a1202631b41a08d1c9a5b0d3c6414d2b803606cc6474d29828e2e6638c8b988ca712643294d2783620cf2692c20106b5348e8e783549a3b1e441ef83db04da10b43d64d1783de07cc1584d1584020ac2689c7c7087903be8a380ee86070c0c2194d0f8cca1a6a685c5c10d352d9e202892316cd199e17e86669a0b15642ad837899ff017c04f470b8bf60aa43854ced853e31aa64fc04b1e99321617e843291e31c848474631995a40820a6cfe5029905fe0b39016829b05fc0ba88f1029a18c455f88f713da2ed63e18a7a91ef3f1c558414d82ea05fc4788bb5029a0e64202815302b60cbc81883d706ea23e447b910a98d702ec0774bb591e22ed41cc912718d52ed6478814c81fb03f45da48f1828e41641c088f119f2321439e905b07de1a0c68e4c85828e41641ca8381080a054c0ad832f20620f5c1ba90af03e6250488548f1828e416467c8c8511e232661f7905c91e334543e188f0990b057c0a3818700e641641ca83810e7a416c83c83ef061610d43e18cff17092d4e20587c31b3d2b7637a813294f7101c6cf49c9871a1d0477483650e320c941ab485788ea141a3ffc28d05d11a0e190843286cf3264282830f822a009a0bfc17f02ea1ffc7f283670d060d9c542830f151e1f0c8118c8520ee1e44540430f8e822a1442b872121221d6c53e8a7b0c360c5c18782010f0203a43ce866d2281215e1c083ab10ad0d9e1b390b1038203241c684b91392404c4198ee9168e338c86685431786145c3168b53160614a41d58ea886cf3ba438c88330c360e343a08367140e18b44fe47ff82fe05d47f287ff15ba42c464f89c99dd21c644e490771661327e0e080c90a622a4480985851dd2058c1c688330c36180c5a98c9f0a1a3c1a64fc44d0a86447a56ec163071a42c44198ee90c361c6450887c30b421eac3d485990cda072406486eb08b60624039849f0a12150c26649c98f861b9e2d086e686cf0c741d5836690af421c53d418183020a023ffc9e90d07478453e417f82fe05d21a6c6830ba50c3e1a682010303433c0504173836205ca0bfc30f02fe0c846768399139210cc80e83ef1a2d05fe0c0830f13d21cf450390cd0ffe05fc0c290bc861f0604187832110ae0c847e3863115ba0e6480e843307de344a56ecd151a162ac242bd01313921cf4318885693930e645b34857993e2b748338bf6861f0c3c68789c88c6305343f38856861f12e4682873d061e348c1c0875d0e3218c45234d23897234146918c9f0f864442691c73d20b60fbc68ed035148d0c3e39e8f9d0fce0c3a68dc7192045060668781809a2f212c101878b1661344e39e884b0406416c3c58acc9a1f0e646874d1188022daa687c40b1a1b0c2c2194d05873210145fe8399080a0dda680c201220d215e390856904061e047c3845509760f1442b4c6b9f8e2b3242bc73d0f023e1c3ae875b0f6a0f941ca860110ad2ff60da832f1fce0f5c680835286ef06d41978fe707ae0d4c0e480bb009203ba0c0c377030247845828bfd18d6327a5fecd0b0a1a34145fe4d0b86421f0c7fe8439034e41525fecbfd1a2a2a442c286029a0b1c842b484bf0d1506061bb853108f647840c04ceda3c22c120c0ce491bae1f0c5828c9f0e7a060264fcabf029b1c840a64181974a1c8442d8cfb0cee0602635cfc720262ac25c5c30b08712b765bd905b063a0eac41343778e7a0ddc4f1ca0113933f1c51c48f187020e5421a831d15e63f1c5b6437786ee280452389ed0c62416c38c83ef0eba0e0481a46318f86))) (q (q (ReplayFast.packedGroup 6 0x41620bcc15f031a01cc83c81bd00b226444c78b7d171e419c0bc8c0490e7057c1ca907916f918c64398a97071a2dba246c48d0a5a18c26b1c50d1c9135866f0822d1bd534ee2f18ee098e31c6c70f48f7842e34ea0fdc5e303f509fe039827e837b369c63d81bc8c3f1cf48bb448d81ca16845e091890d32165c3d784e5009e31c21ecc7cf1c5506f602c81bd091a0f641c3839311ed0f660de83d9091a01648098d89028e417c30f873d16c9187e8668ae2837b0f6430f8da70eaa1f3c0de461f87b2369c3aa87cf039a387c1cd8d6087b3369c30f83811ac6369c18f861f070e0e4c1c08c8f0e36016424683d911ef404c6c48147154639da1eccda7063e016455281cd08320f6404188f7171e3f1c47148f79f8e237a38dc71b1c090f6618f821704fe09e437c81ef026a03c408083d911c62e3a30fc0590c3e40546d3861f012e0c7c0e683b1193a37e47338e13083205bc1d282170ab209fc41482788c3f23dc30f848d00b2417c7f290131b12051c73bd0cd156d23de30f905f1fca23da30fc48d1e32187c6d3831f0d8a0d74115839b1bf2085c6f282111e963d02733c41f1c21388641f88129b5705bc20c407f8fba01fa6d3cda71b56334c3b44dfb8d4e1ffe20887fe9b5712341c88d349b4f01646d583910726369c7924dab891a016482f8d351fca2a4c6d3cfc715462a5269ac62d1e3134066c886850f5d2e9e2918ba699eb113c56241bd9c56108c1828e0482a305440de4ce78e7215ba660c2ff2289328622b90be992b04b409b80f10a1213d2318c0e50b422f0434c84e2891b1d54246819d0c6131fe1fd8e348bff0bc466a419d8ae602640ab8aa7101202742ff80e5033918c6246805902ae47843188fe5173518c680081b10366055c8f0895d0c6126f611b81f88bdf17bc5c7448d937a31fc2464c8f883a10846fd4c7f80b200ac3aa84fd0f2206d412a8c8f010a36242d08ca30202415c3e78cd91e8526f6246905f137930ce18f8c7e971f339c553c0df198126f602c8c6513792a965ed8e20937b238c46f8d2b137a054c0ad8027010a05e45588ee7034e2f0455049bd91c6237c6958ffd0382069c0d880df1dce009c55885ef810a05e60bc85ee936f07d40f983d6891b016482f831b0b42328c552431b9f8e2b0a02cc26b06362a9c61b89bd1856189c2468bed0e82059c02c8ad90eaa1f4428e855108d21d7c6198381136e30c42918e48937b0c6c135805915b215cc04c89bd137e055c64a4aa784d60c6c2468bed00b22b645538c2b177e2e3c63dc1571939303608490e4954f0164135831b15b215cc04c89bd137e34d2246c05904d60c6c2468ad8936f433428b844f028e32740cd8b8f00e633d2246c9b7185626f44df8157073a32746d5819b171e30c4039862d0a2e113c24649b7813215cc650447f85fe04b222dc0e304020c4415c417f840246aa02cc0591b1209ac18d815f1a010166135831b1f8e303402c8c3708b62fb44db817e88b71cf473b91bf1ccd016618d826b02be05f43aa86c518f62fb4774883302fe116c3a087190c3617640a3802d00e6478402c855108fe30ac298849f154e402a02cc3bd0456154423f805898f70c6c1358fc7181a057c6d3873d0aa20c347028c7b1cef0e54733cd45171d31ee0c6875f08fe09446158c7b171d37f60728808983337f428e8511183137f6607851518210366072859f1b6e066c6d58597011a16fc06c4dab9f8236da18dc31b02ae36ac18d8e670eaa0eb46fe8d069ccf0eb431286829c6305cc3184dfd838204946894631873a05bc0cd8bbd0c6105360e6814d0cea146c81e4dd78b3e165c7568f0c98e7165c6394db18b2e071a6c1c0731973467c0964bd9810a04b2553c09b0c8e459418f8cb886372a9c85a83810eaa0e341ca8bd91b12360c6d88e3116e60c6c64c84329b6336241358cfb17c9360e5ec90b504d607346d88395071a09ac3aa8cfb16de1f9c7ce856917c606142268dd699f733e41978d8297b342d467d8dab071a0e046758dfd1cce3e5c5ec4e6787de476a6d5c26b1b5533ee85a826b039a36c41ca826b0eaa33ec2b487e71f3a2df42268c05030a375e8b2809b0fa23672553cdd719f22a9a732ccf9038138c620283990d061f1c21b4aa7a3c22a9a6fec72120a243a26ebc26b039a36ac6d8c14d0a3619d442d4dab936e3e726c1cd8315212a9e0e080e5154d36a60af9079180d2c26099813701f6017c013428385060b9a1b6c52f026d0d96100916884d72c241b28d5108361d543e5826b1c0a0c141b6426b8eaa106c3e5836504d60ec438d8e1e850f057c0b38abe84d735445848da9083607341fd87550f9638d420c83bf06ca08ac1358201051a37846fa8f611eda0a1a6d4d02b1fca2afa143c2871eba197c6e982e11ca12c261fd875508361f2c71a83650456085c6f58b091c0a0af416582c91bea39446e991ff1ac92c263aa841b0f961c6c5844cb781ca04ca584c75508360d941cd882e86cb0d946a88cb707222c2265bcfe516f52c261b2841b0eaa1f2c70f83bd1aa20db46a88cd304d506f60de8cb686db3f9452343659aa20db41c883fb08361d543e58e351f8e0d921b6c36d19a920be3e58e1e86db106c3aa87cb06da1c6e2118e2a86db0fec3aa841b0f9638d46a88e1f073a0db46f5871b04723c6238dd05f15390d962088b848653) (ReplayFast.packedGroup 6 0x256455d905507de3e5c8265055a0aa476c521505592b22aec521904b1642106c1c083af20b22ffc0a38175038203945fc5051861210e2826c40717b9412e521840f1306261c55380f89f2715c484f495992b2290a7bcc59f1ef125666fe8bf92096260c4c383bb1012068e2ba80d501be068c04090211f3605a47c941a392b2068a825c41b02ea2ffa821c0e50b3e06bc87081c29b0b167c6c2503f8b3e36c4272503d83ea07c41ba40058c0e197c00250398e7a1eea81ac5eb0d3540b64aa82d5230540ae0b690aa9de3113c86681471de1409e5de814721993cce39883b321f903460688f33051140960b58f169b0b06d46c2501782ae43da1fbc3f307ee2db22cdc16d1e7902e605c859a8ac305a42b04faf88263eba12ec16f075a40bc68388090ab20972805c16906793fde0a390c69fdf055c4048d0704d20d4a23cc56d1ed509ce3449136832b020404c819508f104860cb804104e6048467f4c2796022e3a0efce870a961ed209fc16f06f103060dd81df034a056c613813f038e03048d64fe9873232127f1c40f171522fe0ad88be9fab056c6134fcd881e10ca7e0c7c11f770bf421e4eff83763bfa7dac6910f7e1a8a7d8c3b3040207dc13d45ff872217fa77fc4151dfd3ea64048f6b198e036c7da4f8f82d63dae0ab83b51f2518861cf86209ebb1efc82544db8f2206d426d8c6c9e73105c7b54f0b881e40da044c16d01123c2a708c73d1eb9136e26d8f38991f1ccc2f5877497b711048824aa5954a2f6c6478e108cbb101c14d40398cba00e21b8c55b06e23dfa7c6c5c10c9d3e2e32e828a9eff01bc114806d0add1bce3798f7e9f070a6c1734c8b8d96322a3fdc0b3102e03dc3fd881c800b084c002828887e30e141f84f7b870a454205fc1370266071c0e08091010a02fa7bcc0ed23413db6207916c836f06dc0ee4f6b82ee045c0f14f6982b603a40e44f65882e40da7b0c5710a753d7e2038c849ebb189c3ad4f53881e10ea7a6c16b22e53d260d6816707fa07622a6c54d091502d611a80b49e8f19a414d4ccd999a333c2cd4f438b4a06bc7334f4182aa037c0e04e638aea1dda72ece5d1cc608e472b41a5835e06921b4c74706d13ce62d087910f593cde0d78bc09e570c0411d870089f3106c02c44f789f213dc2a58bba8277319439e816307f204ea2aac3b90aa93c961dd91e887e30fc47ff4c51876a410c0db8c509e43167c54841d5835a0fcc0ea4f1587f63b9a779c16f0e9a3bca302c59f0c093bce1d48cac994b06d46524ca98e9e437a08dc11b19513a2e233854b2196141a342c30b1d1512c61fd86b10bd909560da879104aa167c2af85650e961d242cd84fd0d0a12c47794f0f95462912779cf890f5d3bae34984e49dcf07540eb857d1e053b960768693051a0c0415a4ee38d82141a2f6c7b90f7615f42f64ee18c563172766c28d05fe0ad2765c44b088e1392760c7810f41300e7f28c0290530e7c4144db38c8a36ca1cbc073072d3ad63c88fb09d6312bc42b4ead8bca00c485f4e339f6e15c479048298e9a0d543ba87770be2156c2b8837b105238ca754c643093d3a9603d814b030d212638f872510913a8e3e283a322213a860af81d69d171f148894e8181e61ad485f4e7f8a3643ca635c04918d539f60788f469cf7038c8dc4e778d320ada733c53d224138c60da832f1f7536a60a391b89aeb189c36d4cf18442334263cc1f519e131ce0448f0e8c0b1a643d7427598f20e1c1fb84291aea09d4178874102ce3c040eb83690ebe0fac02d8605241a20e22a0c5410a7e0cf22aec4af0aba141a5fec69318e50dde5fe83769b4f3f9451c4d67852e40e26a4c4af22490c3e087830e9a7b0e543d84d358b3e1a6484091d6906f44742a3480f906e203a694c0ff06f905ce0a98172993b1c843ad4c998b3e15142a4844d028e325669e84de990711b46064c3387420dcc404815701aa38c25dfc395237d19be5bd862918010ec63138c5c80b303346fe805881270ec404945618ac205b478a419d85fe1ffa02cc19d019a01640de8bbf010219bc06680590a2e055c2278b9920452efe06681bd177e055c64e819b17120e0469a4bbf819a01640de8c330e822efc63d8ce9202a2df2619c0cd037a43340a3819b07020e7439e875f0c5a32745b74acf873a055c0cd466f936626c45c746478c361b6a318c62920e106760668059202a06f43aa80cd0e7a0672246c44d028e151a0cec19d19d2301218fc0c9192905e60399056819b05e4066831f0d8a06f402c8755091a1cf467487cf15823f747579012891b1d5436287cf00b234a4318809b1b3a06142a487190eb23dbc64187a91c9a1e3c7bd40cd819a0c7e02c81bd091903360bc81bd193201642d08aa7019a2b446888ac10f22404c337814722ca433456740cd954e06f464c831f1a52026c8b28c330c8e14c40668cd71e9209f2694c1bd02be01646a48d292026051c82c8aa3071a43345f24d299b52145c8668d292045352602c81bd1ace3f946a44d67a0f23012694c44f1a51335e2fa8f4c8c6318c402c4c9982ea30b2439c1b504a9123630b8599091a01da318c1bd20b2051c6b34179837a05e43188755077a06f443981bd00b2404c0a390591fca2aca439c1cd08323484709417980b206f40bc8fc719ad05e60de805902f221cc64c903282f301640bc9013028e)) (q (ReplayFast.packedGroup 6 0x640128023003e02a41f88902872b0e3c6be420d8f221012015c20d11de0e544da8883087e17242e6802b13be1e04637897f117a246449b89dd0e9a3ebc4b7899d0f2e15c41fa83e31f7a27145ad87b9084a109c76087250e3e152c3a2838f0cb21b2c3ee8f4310aa167c31789d30936418249bc393216922f601589df072a26d4637897f1f8e267462b896280570e544da802b133a08344778c6513ba3f1c48c878b07ea41dc4bf8f030b420e7c49b838f117924de0d7820d1f4623ba015c395136a00ac27e48bd9b3624da106c20d13be22f448c8fc7202a267245ec20d2022277a106c20d13ba0e544da8d511232189481b420d841a277c1ca89b5117a25fc4e3c02b06b122f61ca8c6f136908362d0820d1232169481b8f4306b20fbc3bf8fa712fd08361ca89b51fca3f1c4bf899d07520d64208820c880b16940dd8e66872b101447788bd12fe271c4ee838d146e0e544ef84fd1a3a331245ec39513be40c451b4405946e319c48c8fe512fe101412e4395872a0e044e390b513b90e564e389dd216a271c4ee8a37036a1c845578147038a167c4e99023138a276c45e89c713ba111c1b9916511de0e5449b49db946e06d44e389dd155e051c0e2859f13a6070439087990b9a16f439b85c913b6344c34d851b0cea3b440948536955f271c7ce89dc946f28dc4bf899d138e3f6c4ee4a37933a3f5c7e38918938f271c4ef83af058222f24e3c9c7133a0ebc7af8962938f1e147e389191fae41d44bf49878e9a25be2d2817719751ae61dd83728123024409b468d8b121ae21a6c68d069925b63a687ce92d7167c0e3429b8f820a6a1b2c3bb06c9254e3138c9c8dc30acc370823e928b1ac4728472d87de43722adc1e90c0e214214dc3af087906e6207835d0b4a041443391e322e60c2439685930372156c2b68f7f0b82184c14d82e88e5b041443391e306120b8c17581b92171144e18481f303e2041420782e2872f1ac40ef43238a2a1ac427b4149835e185a083c10720ee003c4338951129a309a083c00f17d225244a28c26819b11a428986b12366254a046c22f1d0900b63968986801f052403b808d155e00b43b4838f020e003c5d2402d820e2e941918bd3005a052404680cd146d0c8e1918bb3029201dc0838ba5011a2abc1d38d9b01522c52191c1071a8a2e920a4c107174a05247358bb2837b14b465b4149820e2e947eb8fc71629041e0838fe51629041e08390771765041e4338a36811b28dc0838077011a30cc5d2408d837a2f140a48b15020e01dc0468bd3077604945e58d891e022eca092c5171a363bc2046c35d037a2f1408380771a0e202463d808d01ca049c09287691796117c3168517089e0c8a0dec1071a1201da0a4c1071e9a01da083c1070836219c58a805917a625c44b68ba0820f25c44b68149162a05ac4e38107208631ec1cb8bc5179e2f2c3b4906b17a505260de8ba502ae05220decfd11765052620d81bd1f7e2f4a007c00f005b39cc58a400f92de25ac0af83fb064e41640c68425005a05247c88fc71dce06ac1f58055001d041e0838f169e9f0e8c67541e1822e0782783c2cd05960692738c40f034939ae1cc8b669b3705dc3a68d9a9cc70c2c7a943e185320f826e1ce71048a39aa6c8c15718f13246185917498a3150c71f477d80861df2600ce531c9a1d6470f4bff92aa368a5fcc74d21752fce17d82b087db0fec2f641c387da028401f81c297d30414829431f88d212a418f8f0697bb1e2c3dc4bbb8e8e2d8a5bbd1df0e7a15e43db4b6982d62602590c3e3084d2aee2d28e730ea5290e0b581171e2d261e3c68d90930b2eec62d416180aa05840c34983862a10ca351ceed0d4525663368ec08faf15d41da81a08cc71ce4731464f8b3a15722b2cb690a0d157e35387b8872f15d46284365a04e398a12ac60d0c9d01d61b2873900ea30044ac8be91306261c3eb8b2107f60e5c5ff8fc717ba416c55d8a4304aa1e440da85650abe16846518c6d0cc61d940d14981820a3c5a1b2c36516421f5e03a8c011306261c6138a42892b1cc43d48f6f191e443c3ba436586ca0e5c5ff80751802448c7e38bdc872f256402c8a4286cb256403a8c010f9e0d9455d8fc7202a2f721b2c95917d20fec03a8c010b420c9c3988fc71f223c545ee857b035206ac77c866d072e0e041c78b771ee22fcc24a836517f23624521449580ea30046b48f2101922fe428b84c8872f057c03a8c01130a260482c818d028e052c02a8d691e421f5c0648bf90fee125407b407580ea290a1b2c3b3028e055c55d815f072d01d66e18abb00ea2ddc1b28bdd1306261c6c48aa717f23d3c59080f907de1e041018f0319213d3e1b28bdd1b122fe44ac8be91b862aec03a8b770f32057c1358c9197fe0ecc1cb814719210e5e2a490cd0a8e061c38c8bf3089a0e5a6e1c07518f62dda5d0c157076a068c0e04075948601d482a8aba80eb290c1b28bdd00ea219c590407592b22fa41fd815f12b22fa41c78a4306ca2f743cc898513021f347f681a9035641640c68ee700f201d43ef87d317420a3440e87eb01c645247a78dc286cb290c82b8b2106ca0fbc5104365a09a2ffc4ac8be907c61e1482b8b211f1e2aec52187a10cda1094213838f05de2ddc1b28ba0a0af290c4ac8be920aa02a455d505599a62e82826c95914262fa24acd04b1642) (ReplayFast.packedGroup 6 0x1ac470e448387ce01fc015897510d204e44cf8999183211a426f43a587ce01fc01583a50d7226421d2c869133e120c4cc851108d20e944ba84df87f2318a1d2c869133e03942ba89870962111c225857509060d6477a83a51226160403988fb0a22137c297891d0c564192357c74712162474326c3f922ed10ee1dd843a8a6f112c29e8c551b0a21b204fc09f119201fc4d283e78b9216f4434881901ca3614636869c813f232403f89a5013e3e1448f83e7139a11e47f2898887cf00ac46489d700fe26941f389e10d62142a1f3c30d08d212a48ef850b01e21a9c1f3898909eb059c256c7470aa10f9e3ff8968813f23d4464807f134a0f9c4dd886711ea232403f89a5123e057c04f44a3824613f204fc09f11ea051c7bd818913120e3c6a2893c87cf232403f89a510ce247c184840708660e0482c8147013f47844b4407f813e0f9c03f8fc7123e169c464409f9f8e027a229c72113c90f2639089d084bb102c12e4303875a0dca04fc09f07ce1cf43c58019004a008c00f87b707de0ffc4818fe911fd027e04f83e706060c2c7eb878b081e10cc1c0873d216a3f144c6430387ce0bb63e18fe283b700640128023003e18c448183a106e6225204fc02b013e21c448e409f894612b41df80250b9a0f9c7eb833d035e169403f802b0b9217142de801f0d861d4c181864d0452076c17687990b42431c7a1901f23420d2c1e487a30862027c79b8106813f006400f809f047e24e43588e4a879301fc2de85c50c9a0efc01584470032007c3d486951eea027c8c5853908a6329a176c3e71fae01fc1df80250b9a0cf40d785a50b9214f42de87c71036167c34d82ed034a10e417e82bf109a0f22176c40f07cd076e2e2830300fe16f432685cd03b61f1c39b8c0083b70f9c7eb807f0b4a12b43a982ed0866076c73842ed87ce0b042238fd700fe169425687530b7a1714181864d003e006404f918b0a7216848d08f4304521724361844b09ea076c21b82ed0f46137227ace7107cd0c0e1f383ab1fae01fc2d284ad0ea639c40ed8302895b46ec1f344a39e160f9a09cc0e5027111e62b983a509450f9e3b3807f00560f9c28a850d1192278443489d687cf01fc256802b0a6e0f9c47a80a9123e1e2c1fa87b70cf23eb42a589e1131205dc20b81e301e213d44b484a908f2275a1f3c67913c20f9c4644537895a01fc01585370cf21aba3b3cc6509591abe63289e08d5705ac55d4537895a01fc29b8c65139914de29b802b189a03c4256807f18ca1aac83b89888d573f1c829891e8c3b05dc0f14537895a01fc29b88b900fe12b429b8479113d14de4348c6513ad12b6459807f137612b44dd873d0f161edc1ff8be912f112b602c890a88f3167c223844b01da3baa235cfd720950c1e01585c90b8a1b1435886c30a6e3b5212bc2570d561abc36786a52116209403e82f284af14442348c5b1f9e12b4315861d08d504e6223844b0b3e1e9a03fc07f0f16095c09c890b1ce641d44bc4139827201fc12b90c511cd095e00c80250046007c12b907704fe169c7a7890284ff229c7eb889484d31f141d78e6284af431409c888d02723d3c46d8f010b4e235209cc3070272095c0ab83bb077e00942e6835d067a07040cd835306ae09a43b3843c84af0c1c1dd83bf004a173409c835d067a09fc2ba80190b92008c2e285bd003e11e43618f6b0ada05ac3bc81191a0e055c40483531fde095c1148fc90415095e2e480230402095c7c144798f8a11e4792430784fe01fc459413984fe01fc459827f060e04e2229c5110a2a299a09cc13904fe229c1dd816f17f104e613f88a7003216f41ac8003041604e2183c40b114d09fe03f86b9208a15d44c3907712f101fe015827f00fe0c1c7e3892108a6247433cc3f51179114e00c80250046007c3df90770796240a183c785060e0fcc7e1430780320094011801f20ee271c481407f80fe09fc7e388d484ff01fc1df802b0b92173413f87990f0a1e5c7c783f5035e3d0c2cf88ed0a1a12a47d387b71232236a13fc5a500fe09fc47c835920ee263213fc07f0056111c21f8f8f10f21e2c1fa8fa70f6e236c3a28743130e22f43dc857111e61acc47587bf082e3aec227845311da211c347885d0cf23afa03fc02b060e01fc7e3896f071e0e043c283e311060fd43aa843f10f623ec5ad8f870a9e1d143a187191ee61ee445e842712261acc48e82ef12fe085c322827e92df0fd47ff407f805601fc18349638a620f3203fc3f507c61e1421f83f116b63e1c3a287430f7222f43d08425084e1acc2ef838f12c621fc03f4963884a0e3c2128381082e366c510889a860f00ac1df85c90b9a02a43c583f5060e24843cb81af1e86167c4ec850d09523e9c3db898d1233152c20b84f502ee3d8a183c3f50f1602a40158755087e00640128023003e258c43d87b90f6e41dc45e8f030d6a1acc3a18903123a2464489897f00e601f447d83a7060e36ca4b1c96f12c641dc739897a92c700ac739896292ff11a4288899c92c70fd43c585110f6e1d0c3dc86b30d6a3c0c45e907708d21d5421f896310fe1efc4bf899da116063424485db071e08124bfc44700fa24b4322913f1c9925be2b8898707ea1e2c015891912c741dc45e8074923315c422384490f7e190c25080730f6e3c0c39c818d07023eda477c3a71b3522f63c590ac9107))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ec47190191fae25d2066c09d01e6033403f899111c601ec09d8e7312e903ce03f809d019a01ec015816b206e3c5c1f780f101e62ddc4cc40f3813a15cc03d87550d550336066820d024a03cc20a8a21119903ce202877f01e5049620a8a21116503ce03d87210e7a080c3cf841d200903362d284fd0b0e160403d858704060fbc81b8cc9216a01dc1c988d6813f27644be90b111d9027603f8907013a027c0128019003e008c066890301e6101c38540f3921631bc2518920819b027c03f890700f635b406684fd2062048a066c7550b9a16f439b409f813a01ec03f8907004a006400f802311aa027c49090b119f6240a04fc09f0f86128a04fc4fd189e23fa04ec09d005624742e4807b00fe241c2e286c30d62363427e8f2712410276015807b013e24743aa87cf019a076c489809d11f5027e03f89070056247403d8755032a1f3c3e386b1206213f446a8019004a008c00f8903071a34746aa407b8056027c12b830700f603cc03f8447033a0c7c09286b1133e258c4cc8be912ea0fe486e89a70f7e45aa092c1250f760fe44ba89870ae2176a18fc02b00fe14344c8831f024a1eec1f784f701e2069218fc5a50a7a171435386b1133e103c19087c5020a45cc73182eb0ada0ee41b8419d860e219c03d41258a1a152c74340f380fe219c4cd407b860e095c04f802b00f603cc09289d5096226cc7f28f4f12f9049604f8257060e01ec01580f300fe17242e286c3024a267c0ce89b9063e1ae4479431f833a26e40af8f4f00ea100c7fc874703ae15f43078550833b0fec78a8fe501e201d44e388f3033a24e418288f6833b0e3c21482ef0ffe259a092c5c90b8a1b0c01580f300fe049418f84b10a1a45fc07889911fca25e40ce8076863f1ac4015422981c63b32092c5c90b8a1b0c079802b0a1a01fc62986b1024a0c2427b8fe501e226344d387ff12e104963e08e5081e701fc01585c90b8a245c483891d024a1b0c62986b112421f040794125804a006400f8023024a240c357802a832b17242e286c2824b17242e2891d0056245c03f89070d86143435884f701e2067447f40f39b1a13f203dc30704ae027c03f802b00320094011801f12c6126c342843b00f6245c4838913095211a41868c4d01e203cc48187ff11fd03ce4b1891310f610fc079890b1f5a31bc0ca40f3861a101c114407b805601fc04f8257060e258c24d8685087612b428580f300f626bc4bc846909e901ee12b809f060e258c24d86c5005601ec0928fe512f504961fd802b12c6126c21f84691e2a3f94277897d11b621fc18681250a9e3c0c5ad81958f0e113c6a141258aea00ac23484470a7a17142a88739089e04946658195063d01ee1fd86b30d6a10fc0af8fe5064e25f443f897b095211a482d8f1518be1d0c07a81a912fe01f403d40f392c61b142d5862301e61b7478a407b89be01ec24384511d011b760788d6e81e7057c21f86b50d660fec1938f1518be416c07880f501e613c427781a90e861b7449a893310fa137c4bf807b217e114424346dd871e0634214807d05de1ffc4ae462382be05f400c85bd003e26bc234830d214a03c46b787ff12620294105807d20ca063412782491b4116ae2d58feb11cd16ae4e383fb1dce0c3407887ff11ad142e4b1899913220c3435a86b31fca25d428589c711c5142e1fd88810d8a10fc0af905b0e8625fc039807d125e085c1d385aa895b1f144b184ad14f62662256c7c508d21b7435c88e302be367c20584ad12e910ee4b186230dfe1d9c19087c50f7a11a42858407087623b40af84070f4e42923dec32112c62704203917f0f4f03c411447678ece0fb44d747678a160fb44d946ff92c61bfa342c96300fe00ac35386230d0a1bfe48b850b12251a1634286a707da1b744d9468580561a1436ec7c514f51a1635389630d0a1a9c1f646858a1626ba311c99b0bb7142c4cc430784ae0c1c04f45d786021ffa2c0c4151992003a26fc2050bb6175c26243a58ae21282183c07f115a0c1c46183a50f8a137c2048b8a89bf22e418388c3074a00ac44a84df0d4e16044538747080602f42be87bc8b0344d428588b489bf0c2c03f88ad080e007c011811904530bac3e285c5003e444475183b904510e9603f88ad0046007c45983a5112a046444f83011fca0fb46fd88a6874b01fc45688b30b4a16041d1c4fd11990c1e01588b9060e314c4664307805622e4286807f115a0c1c1d187c111650e8e35883ed113e3bfc44a4257813e00ac12b84df0c4622541d188cd074a22cc75a8684874b095c1d188cd0b3a443426f43a384ae188c26f802b074622541d28fb3114d0e9620888b3112a1a141d288b50a220fec7178e350dfe0e7c55246858962230a1d1c2570c46225426f8fb3114e0e8c5b3462389be095c015844b0a7a3154466862311661e042048faf114e0f3434288c28c47112c29e8c55119a16067d78c6f114d14ae3a3848289bf095c210c07f11590f3635890c0874b14ac1e6425790d20f9c03f82570272266212bc02b00fe0f9c4cf8421074a238c40c866d0b3e039423486b10a2a106c4408447087e120c7e786dd0e86188c12b442187ce01fc210899089071ac44c2442189060f9c03f88690272306403f802b09be04e44cc8469103219b4434899f0d62318c21086dc89bf01fc434899f005617242e2839f0d86) (ReplayFast.packedGroup 6 0xfec2008c088ef70fec2008c068cd319a43cb47679872016459e4761807e0602092c751024910de64d84368eb3286403e8a568e9f103c4c14717881e3db408b91b0886b0c5c3e284348e171e946a38d5a89671f2c7444013802612ca093c529024d1bfe55a844f156d156e2ad8812896712cc19441df8a1a077a374c6070d6d140e08f8502824f045c093459d8f7e167224dc3910935092e224824a8877130c21d44df8f26137a210c749084108d607a8234818326dc0604495876612522b0c5670ac10d9e08f83668dbb07cc816464f8b46193a30fc9fb1aa227a21f0c387072629fa1bac3352185092e2de85cd0c3d06fe224844b04950476208903d023a10446688375044606fc1978cd1082207c41f046b9a04232e235ac7bf1e651abe3a6839f0ef11406280802a8d5718cc38346858056467a32ec5890b3234ca2f8c5f106a918fe1fa83fb165d04060ac820706a5035e080919f01ae081c66046378a2e4182311c74b0e920d3230fc23b089644ac01543798d661ad4428413f8e9a04fa198c41706f20df4198822117fd183e2f280f70e4e213c3fb43378f221d2419b84208be7081c1ad4239870a08e22f8ceaf06a5176e17d8d148bb308041468bf288bb117436f45ab8376105477e45a5843e09ea2c5cdd51c46150c7144113a1f6044c01342e5842e0c041cd8cbd212e18dc31f83330ba60a4417245818e3211722acc74f06f10d7e1af82b287c33c4c1f085d289ff1b5472044d58dea0ae21ddc3af14390dde2ca8597228d0b762078d0c84e717c42fd87788497141c015424587762872121c4d5057108e61fc8424846710441cf817306ea0ddc6b38fca845b04d401f8132824f105435e91a4817716241ef40498b4a0c843e184ff017601241398f1b041502ee3e180bb09fe15641908769047208b474c8233049639bc0938dac845b0c841228243045a36d40938e7884730c847348e6104a208e46d28e5b024f049c21c82dd0e0d15663e183ab1ff513fe0e087c30b42162c80e437f8aae156430c426f8f220f7a131c5850b12031a05dc7c3064202ec131838b087a09bc09b42e584760b92131d01d0f862d4c19083ab0ed215b41bf8d80823f112422584ff005502ee19087c30b56049c21e826f0b0216ac19087c3087a047c37480bb04c60b9a137c26f0ef516ae37887c30d1a218a136c449089600ac29490b681871aec31a8706817716943e185a1176a030c34687ad0176218a061c7c3064210e42d2868104da197406188628b4b1f0c348868d178108ee35e802b0475167639891328b0336043b4456d9ac23812252c955094902ee05d8f468abb18cc7c4455586c2382a2a7c1b507b914f60cf81690e2514de70c81851b3114461a98713038a0074652450b9b0e13f62cc858910b113d60b68c7286eb0cbc110837489bf0cdc38b436d86420db21dbc3b72382066a256c5430f39076e80d81da89471b243688e0089370e3c1c18abc890f168477c448382ee105c5154479835e0744855819488b3356c8428f6e88a315d41da90888877178401b845883f302c411881f888431ca438b44058a2a39221f3c1f103e60b921e0c01501450ee66728a76874720440154305860a0a021c6cf8f160d0dc61fa842486bf0d6c3d285f2863f18042ec824f0eb23d52183c5e703fd0846303821081a3197c068430390861fcc069426b86be0f043ea886a84af011466b42498b3e0ca20fcc65f03f23cfc14440238f8a1552010c023004109061d68d90847b0abc40242358d663a02113d1171c6508362ce8d0083b7058c4e4419da07a089a0cac5a1191905fe2d1855c80430084695414d87f63482092c22306f904763c98ca8811b04740468e5d046a08f472f411d823a370c12082491cd9047672b8e55049e3962046c22d04660232079c50d14e103be17a8f450421027e59e87211675027617d817e80ff080478e402b805603ca03dc7210ec100ae015807f00f602742cf8d891522051c7ce88cc813b01ec04e80ef00fe00ac04f87211cd63f944c6409f813e23e47358ee91319027e20d8e6b1f3a051c0e080c9029a027a077c303023a01fc0da802b00f6006401188cd1f3a051c54881c10b0e03ba08ec32b00fd03ce04e807b01e6016445940f380560274135807a805701fc01580f3023a01dc2d08ca3116504763e18cdb09f903ce20d84a300fd00ae04e807b0eaa00ac2e485c50d8603cc20d87cf00b2251446140f381e6047403d807f02ea0f9c4ea411d918603ce2e485c50d8601fc0158c8909f901fe03d807f0e7a0474079809d0eaa00ac2e485c51fca25d409287c3133e1b0c28a86b1115a13dc2058309090603c44cc82eb08f2085c4718bbf125d049603f807b013a04747f28975134e080c1f78399190a2542079c0f3023b027403d8059084103ce21080f300fe00ac08e89990a6221a46b1899a823b03cc03f802b0a22111c7248e3f0a5e113c4cd40f380fe267c03d802b08420c2421c83ef0c3d0336168909c813b02740668f0b01e606ec8f180f3023a01ec2d287210745047607984090b4a01ec00c8fd709fa463409288f911b61d040ca8f9d0eba051c1c08a91038210cc8d6811d19d9065629b888c824b03cc03d8fd7037615240a38a911dd2161c8a3894881e701ec03f88e301e624944d38fd7216225d2079c07f00f61c844d38ff700fe)) (q (ReplayFast.packedGroup 6 0x16841f387c30d221ea4346901e87cf0ebc1d583e7070227f450787b114190f9e1eb83991f8e369a133c07b0d3203b42858d871dee10c4841823f86a20ae2073c0e902aa070203dc0e70b4e0eac03d831701ce08fc3e291bc847f039c663826707ce08fa133c0e71fae0f5c03d8cc704ce0f9c1fe8929125a12921fec3ff0496129449d874116b50f9e03d80e71e16331c18b824b081e12940d281f103de07cc1f38cff0dc1099e1c090b514a507567f28b6c81cf0e641d683af01ce0f5c0ea8b3120ee2c920eac26707fa3f640ea43fd9a222bba133cfe517c1039e1cc80e723c2051c1eb838104ce0ff42538f9d1645129e1ff90dc87fb42d4597426781ce0eb48f0814707ae0e04133905907fa3e7455e43fd87fa4372133d0591f3a2b2a073c3af01ce29e40738a1101ce1cf41eb8ce914a9039e07383d704ce0a667e38a0e84cf0e6413390771401099e1cc8267040503f61a582b881cf0e641d683d701ce294c39e8a0304ce416a073ca811fca2ac203dc3af01ce331c03d85a7118a2324252407b80f6039c07e83ab198e08fe49f8941094903f603d80e71ef2106c07e80e700f6169c3148fd7070241bc523407b81ce169c07383ab00f63f5c1c08a151a96423a0dec22b069610b421881a51faa33fc0f885c7047d01ee07385a701ce3de420d807b02ea29ba03dc38100f5039e1cc80e681fb05d462440bf8b3e14b405f40e7875a0eac1eb8381053215a418a91e1154e0d2c4b0866d028e039c55e90591645039e0a3865b02a615a40718d1722b2039c48f8a8d1b06062a073c15301c6345c0d68fd915362bbc575878519d2152c0738c591e92129c078812d00e603f43158adf037a20ac57290ef15d103f607886db09161a9c2778adf02062ba2073c8f50a2a039c07e8ae88cb72b2c82c8b2e8ad3294c5228f01141d0a661d683ab07ae0e0414c91e1028e15a47ce8abf0cde45322b4c5690cb63f647ce887e8cb73e7454e8aed0c5241ba2b4c7411f3a2e1460f8bbf15990a6647380751472280452381ad0f0a1c8414c90051f3a15a425d86730afe35643ce8ff50e761cfc0a5865b124e2f6a473c74111ce23c47808a1091cf401452a46c3894e321a351c6a3165d134e11586c281af042401580d68487134c12143d7880e0a348d683d706822a42471c1b5200e475a46dc17515c5220e0da888291af057c0c648bd82be061a361c62d1ae1198633086c291071e448a3445188a23f1c351cfe517bd1146597907716450f2e7f28ba287830ae415a82091f01007600e83c0867b0f2c39884510e92348c3a590490ab20d5c3eb833d0716009435146478e321e6c323877890ff2d5c5928b590c622c0a3b1c40719ed0b4e1a282b082b30564021819a85332a4c55f807b8c5201ea021c04300820d6a111c407075e427462b8fcb04460b4c12c82d1053206fc395470988aa1c8c2a246738e4a19ca00ac015033515660fa81ef06a9123e3b1848e894b103c25243619c3e383c1b08dea802b067c2b980a3002a010c38945138d8e3a4a26ac6430e11038628980e0845b0ccc2ac40e18496103c18b887f094a0414070820709aa08b2440c7191aa521fe20790508a1f294c83b8a44872f143c1cb47978f261e5a280c501233104fe1d4813e8497174412544218f1a108243ec341038114465488510866332b4198453d976e14f2135c41d04d51f8e26f81f70ef11e5608b802b12a910e63ca9102845b140411680f881cf142428d813301ce2b921f9c43308720ebc3e340958ae602521e8c3fb084d0f3e28b8a5683ab431459240d9a1e214bc06c40918a620c340488b0882cb14a460681090fc608b423a80a4817b253c4a586a480730fcc0d68785017a466c38f8f9903aa0f441e787a102ca346401c47079f8e319458946138c261c1a43dc59f16b90246298809090f30424081487180fa14743158ff28987371c2618e9c812b0e740b78159012a0682261c4c31d19206e6ed8c511ca519fe3a6816f07520dea0a6c67f029909260bb881a81a741dc03a4017995a287c069401181ca36dc00b85970022092200bcdb70b2e375c00b824890db1ee43dd87810f161d1c5f044b5851e12d2435c6c1235121a65f28389171121665c6805915ed213e541805915ad0b7e57b840116f905360a682de894b460c25242df85be2c620eecb071aa22ec2089c177195a044c0ee461f8c3e27e2421c6751d8111fe082847e9037105c6e4481981e23a82402ca6900fa27e226bc4d70a751a3e3478804836f167c64a417182e206da408c1af20111406224844b0a0120162d08bb88fe7019428347738ee618623eac1af10c516260308f3c89c7162427147bd8a723ac429d476186a21dd22cdc1d11e2d07960e881e481ff1d8414040d381fe0dea067c16d0b361f5a035c0cf0002034a033c11900ce01aa3bec0a3014e15d42cd406780ce04623b9c5570ee5001640a8004844308843be446188f611823d3c0351e59034605880d0832f065c8e840f381e629ba17bcf5b05ed1df60b980268dd326f471086e8887717dc155877c860700dc26183030875182e305827121291826304851b19dd1e962c28db08c1329bc28e8a6284270d2c19f8d6a80bb182402e821281572a9c055479f851e098a3c9c3fb0f251e5e502840114911d663ac89f08f270fd450147878f0e2ce41fa8b2c8f0f) (ReplayFast.packedGroup 6 0x2ebc6c48a3284b30bf45e882ed1792408c38c831516223f947e3807504b22eba18ac2fd17a206bc2358f950e8e2aac0b1900f1eda2f32176c59f15222ebc1768b1120ee11aa176c59f05d90bf617e8b111fca3f1c03a8e6b175d0bf617e810714650bf617e8b1119f2106c0ba919117910bf620d81751792167c7ce814705db2a4488a42e1882a030216ecaa7160205dc0b98f5085a70ea42ba816f02ae1f5c16087190e623ef400742c186b60e2c357419f88120304863407182e62a9c01080708333080c007419187661f8a0bdc7190f361172070d0dd02c60e1411c836920ee10a40c683eb101e26f2055d001001d00561778015003902460768e7680f701ec7478e950d923a5a03dc07b0da61b3474d407b8a263a4200ec7e90da21b5c76b40158d9e1b64767400380f6005467580ab0006005403d868307de334c18a843d0f8a47840a380e31a2e019c0a9804901220b7407087ed003a2dac598409181c623e457390cd01222b82055c01500f633ac00a800323c201ec34183ef19a60c5421e87c5028e038c07080ab05ba080c86e8b228157456c5ad406781c62ff44b54003833205ec1768067002a0c5403d800305a60b0421e85a101c6478479b8cbf038e2a9c0a987c10866345c35180ab0b26467c1f7812d032202140328b630aee339a0bdc01500f633ac16980030eaa019c00a831500f60b042d080e323c23cdc8ed819f02f632fc0e38d1707de1a9c17080ab0b2604b40328191010a15dc2b787390f750bb6441806685a7005403380e30b42071c0d883151a2e32fc03d82c11e821ae2033c01500f61d3c033417b802a038c3d283151a2e47845538153027204cc09680bf037e05ec05587f30a6505ee2938085005602aa05fc79f197d019e0bd82fd00ce005418a807b08660fbc8f0814701c633ac05f82dd16622eec59240bf959a2eec55f4067802a0c5403d843307de47840a380e31a2e019c0bd82fd154e054c05f8ceb027204cc28482d305ba1e043db90dd0a9601d458e8c63219a2c7c2938b1a85a704cc3c082ed05a62b2403a874719d22a2a169c50918a61e0486685490f6e1ce43a38ab9156a0b4c42140bf802a4784553831500f610cc1f7814701c6345c05f8ba719d60c5c16e878121ba1ee403a86b1163d0c5e3c090dd0f7201d43588ab885fb334c00a42ed9f4e2ada16ec15f030e01cc40c812c85a715c408186a70c8d04e60848684817f04e405f4255888e3f4c015423f89fa475a0d2c7a90ac60ab443140e7914e3f9444a40898b2216343069084802b005403d8fc1011201ec17e866701ce3d7c2198a01141e280c1f7874116c5022600a81a50f8202220d2c07b0cce06920edcfe500e9069603d81a51ebe143a0d2c07b0e7a3d7c7f28ce91471067e2d080ed0d3232ac77b823f0f5d014e81e8052831740f407480db031608841be418b81d2350209ec0db0969014e1108d28802b0664073818b148e062c00a80530f8a06944f14053833e01d43c082fd0836280445288a1114e228c7e3815f147206d42039147051a45ec6c28587064a28fc28d867510861e7419a813d1ed20f940298834833f27b445388a31f51062e073818b1fca28420c5cfe5002a039c0cf818b03b641dc50141df828e20da0edca0d112a22440b187810e8e06d40ed8a0918a6101c1bb917b141635ec19a85511ed20c3c74541db82c603b447183890bb227f20cfc9e9112222547d4418b80f61cb421a413d85a646e2029c0c901b61334264802708ae150c2bd84ab00a604f43e94169a046220486640e780f6039a00ac07b002a039e17e8fcc802b0054522801d1f66283a00ac01500f60b74033c07b0f8e3eea00ac01500f6019c04487c7062e10cc1f7862520ba2c92033c07b01ce0fbc0ed4015802a01ec0338a7f1f8e3d7c5584067802a019c31280e780f6062a044c07b1f75019e7f28a8e803b300c5ac401585fa055c03d8845087a095403d843d0f8e211440480db01da341c120815701ce05ec00a801d08a100560ab902502d6017c00a401d82d2019c04480a3003a1c4c15185a90d4e1af451c8a3f14821e2c0ef416980c632cc0b4801481131d041f780670146007438982a30b521a9c3dd4067977a32d400185730112067c03382e102d214941b340898ae6022429e819f054605a417380270d7a00aa133c6750f390956100835f00fe34da0eac35b02860d520dec1bd0ad611d46d141bd9e0a141c2cb81e4834b01ec3b1419980f6199a0c9c48f04a9062e21b843282f73d7c03dc3af0756069403d91e11a5a069418a80e323c201ec2d08cbf1a2e2f042c781b10b260f5c0c982670b2e3cdc1cc842d00920e0420d8aa7033205ec2bb8c8700562e3c8cf8bd882f7062c00f817b0ea5062e0a38b8f233e04b40398191010a018c03282eb0ade1a9c39c818b037a075468f905d0caa3c620eac1d515e9062e8a5818a837b06f43c587b4837b134c3af4199837a467c0cc812d0266125c2bb41bd8df623520cccb8f233e04b40c8808500ca15bc39c819911b631f478c4199951a33a4351419387423d040cc81930ea61ae20d2c3af00f60f9c17683ab07ce01ec3ea80e9218e0ff41a781a5218e0d3c3ea85a11e861eac0de842d112e3f520d2c1a50f520ab48de41a580f6431c1a581530faa03a421684310f46069415981f30f290ff678583e780f6))) (q (q (ReplayFast.packedGroup 6 0x113c70a818509110126008807707f600ec7818fc71fca00c45cb81591d4a052c0248ba882f3004403b83fb00761edc3a187451f8e00c44a7894b1fca2e5c0ac8f1507da2ebc3548179001e1f343398e3510a20e7c40f8e1f22921c6c15e8df482f3004403b83ed0d520fec01d87b70e861d1462f81a90356069c7e38031129e252c7f28b9702b23c544208ffd154203260a388bd02c2152475685468077056400880771f8e00c41fd857d064e074c550815d1ed500c60ac801100ee3f941f686a7036a00c43c0800f202631b40a380c90a921c642438fdd0cda1efc5518781001e1dfc78a80f100ea12c473f8b9f0c9e2e72018c1dd002201dc1fd8f0302b23c540788fe500620e041d983b508521da454f8c970046235c513807502f22e6a018c1dd002201dc1fd87b70e72067c01d87190e86317c0d481ab0af605647f2803120262a442cf8b9d03ce34bc1ad41e78382032400787191036162c3e6879b15e2132c2278b9a8063004403b8fe5128e3c541f6814702ae151c54f85e502c222f401882350fb21fe407b41dd80761c64008807707f61edc39c815907da1a9c78a80f1037e0e7c197835702b604720ecc923154904761cf832f06aa104408e8d0504e5067e0ac801100ee3f940f481eb03da250c1cf832f1c0e378c6f68e0908460aec6fb403b802201dc1fd87b70e861d142a58c5f035206ac0da8f151fca0fb42a48545028e00ec809800f0f3a07040e285870b3e01540f381ed1286257c197844f097e099c1ef8ddd1c1a256c4b2853118d5015632c85e1088242fc11a87dd00aa219435b86c90d8e099c2458bda82b3004403b83fb02b21c642a48147033e404c00787cb1aa238d420883ca833f00447e38bb100b228a20acc01100ee3f947e383fb039a067c5cb8bb103ba417c02c884b001e2a843bf85a11012048c817839d0f561ebc2a981590d1e1f3a0cfc01100ee3f940cf81d9153e417c1e541d99546004403b83fb0f9635fa0cfc01100ee3f1c80a800f1aa2067c1e541b988220494777419f82de35b41ce8157176215d416087d683330fec1fc8b0482cf004403b8a2701c30fe43a380e10f75046e28b90a881b30e3c1fc816306d210a411b818c817b41dc5134081802201dc7e38c65162623f447f83f50ed20e3c1b8842907c6325c00786211621012600880770a92062438c838f0091008e1c7908c8023008c1cc80111f8e39ac6758a288023008c7eb801113fd01267b987688023008c7eb8011161623f447f80490bde003a024c79900460c2420583f300463f5c184910101022c4a011c0230e8e036408d80491f66437470d83ef0d4e21e405e86b102ce0c846cf868301021f141d581b91625059e2d38b10817b169c5874049817a046c6c480d90046003c0838049202631b40a380c90a921c64243866d02ce2c34588851b107a13243618b0e82cf1d1c0b384031f4215443dd857d0d4e076407884f102062f1c73f8bcc8237008c7f289ff017a046c00783a3033d046e05e8c6700461d1c70d86a702361c5c55486b1155609a418580811559046e01187471c3642c43538717146a28c413486b1146503660088a2d004600442d38fe51615008e513802300ea0124190800f01020eec5d14023804602f46c48b9d00222e6c06c800f1a3a1fb206ccc531c362e7c3538878804702f439e8023174502f605e8a27017a44642d38b04817b41dc05e800f1452169c7d98b06817b41dc4a689510b423f9458391a1117e431a009c0e5038212347e94011802202f40098a2720ee28a2008c013002206d406c811b1f6614ac4ff8f6d1461046e05e8013144d03660098011001e404c0a38549080e1b1423d81b5001e218c38c848709ae404c02387910b4214741ee8c93099e333205ece6b1fae004c4ff911b0027004405e80130d8a0c2420583f28027004c05e800f00221b142d380d921ba0fbc18483f281b32c1488c8023875e1fb2009c0bd001e008c0098ba31f660912009c0231fae004a05ec0230f32041c184829b162602f48188fc7176102f63cc810707962c4a011c0110e7a2d941c091db00221cf44a9800f0b422d941c08e110e3a1c8c38c841b07de1edc5b187bb0efe1e2435687af08161fb405e866d172e20941d8863105e5004612c802300220124190800f01031cf404083812009004600889ff1fca3f1c5138e6b1451004600889eb004606bc20682590836289c419862d0ed23cd41d5843d08661f0c1f78198804711ec12c801101b2046c3e28023014e27ac83e8d9c8237036451a401380262c4a06cc0d9023609162d38b1282370eec12c40d984b2012400780130f8a44046488fb32231004e7e383cb1cd62ec2008c3ad04b2004c024800f00221fb406c8fb3048a30cc5d140d986e601240078f9d0e42051c81180d91a222eaa040c8270405004e00880131462227c44e847b02ae202468383ad196a2ef4064803f178628bc2cf832b21ce071451480870b1e10045b5877d1469004e23d85a31a0e0eb40ab8cb5177a202401f8013146a227c44e8081063a021c21e90e70f8628bc3f3800e810300fc08d80a30eae096a009c0230ef90046785847b13fe23f447f8049001e004458690230e321c8458987c506c900462cf852f01ca0db400980811f36004212cc259028e0bb458890cd1792052451942ed84b2051c8668bc91f8e) (ReplayFast.packedGroup 6 0x642e940278032009a094c4e5025213720f3c28d001d077e03a8bed0cea2f920ecc5750ef106fe168812c81e703cc28a851b14d9065e348800e82f3457c00741679b0a003a0accd17001d047e159800e81fb1e4443940e3997e003a068c0e3001d02868c4800e805700640f9912e803f4784007400380320eb400185a1101240046838157048216640d981b1007e14441db820b047a411a00cc0a1003e00ac22581d3003203444df89bb13661c8481189af0c0602840e980d1137e007c4dd8721003226cc2e685bd0e6e172434d87d11fc226e2068c0d101fa047c390802b089230340f3411f803e02840e985cd0b7a1cdc3e58e5281fb034400f80fd13c2354448e8179126e23ca07ec01f03a602843e885bd0032172434d80d10b9a1cdc015844b01fa047c74f8edf0daa19d476e88b9190e34e208fc0fd001e007c0e980a10fa216f400c85c90d3603440ac8675023d056600f872113ad047e74e8eb905e20f8c08f845b013a22b208fc89b045224ba07ec00f01a200642de80a10b921a6c2e6801f0e6e0bec17f8d0b1136232445c86290cea1c8476c40ed85f6003a068c0a1003e074c00c89d901a216f42e4869b0fa2279407688cd088e03f407182ff098503b605082f1001e233422d894081a3028400c89d9110a007c4f3802b088e10fc22586030d7a274408f9023089e1c7471f8e3d0dea1be471d8f671c7100660ac85c90b7a02840ec869d0cda12e401584470032112c7e9859f01da059c19480d103ce173400f85bd01421cdc2e2864b03a61f4476e81971372279450985491b52267a0cbc6271169034628485bd0b8a007c32581d301421f44223819703ce077c1e48eb71d8a373401b8c5d1aea1a9c06881bf1d060b5475e841f0e4226fa0f3c01f119107660ec800e83bf028431383c8832f028400f845313c103f64f285c90b7a1a74015844704aa21344ec8ec70a36113c769852713a103360668fca8143074c1d180a1003e03f448f890b18ca241a07ec1d307463f1c4c881df07d9028605080e79e6e003a050c3a3039a007c46488ad16d60fd41ff827f1165007e050801f004b0bfc007401f8ba2006405080250272112c0158c8701fa079c0738695003e070409681ed03d62a941d9819683db028407380fd0d2a174400c8025027204b40e0844b0056321c0f382550b9216f434f869b1e6e0e8c0e985a3003e0ac41a58aa508320d642ed80a483cf028407382550b9216f434f869b1e6e0e8c0e9890b13221744050802b0032112c01284490272141c200878b0abd03f6050800f01c60ad40e0814701fa079c55281eb8056006422580250ba2112409c915483cf074c05082550056112c4d990cd190e26ba07ec0a1001e038c07e81c081cf09b4050c0a101ce074c45981e7049622520f4cfb5001d079e1fd83270f72077e35381bf01e23c52073c0e71119028607380a11119076607681d8814302840e988b303ce22b40548895130e077a0f3c1d3116607740efc0e1114d077662b800e82cf00ac223844b0b3e03b428f40a1801e111c2b888c3116a147405088b902ce3d84811844f028e1c644388ec311361dc469240a18ae222d446181d31166039c00c801f0142003c07681c1028e15247bd8871114e1c3c44d41d98b3e3b2a0e9c003001d067e15a800e833310643e6814d1c690616076800e81cf05e4073417b876a055c398835682f3006401285d10f2a4092073c02b0b460d6407341679172433445a41598056148435e811e820f0adc00740bd831e01cc055c139025902662d0844d0a8e15140a38719038a070437590828103167c072852d0f4a077c0e040778ae6026465740498e6609cc1ad403b82f6099a018c4111f95004e072903e802314c4754400f802600c45b0801100ee003c01d80e112920b8201dc01300622d8401d801100ee2a7c637810713d5003e0099013001e004403b8c6f00622d8401d8a9f10ce059a018c03b002600c4008807714fa03845828049001e24dc5898055873e10440ec40498062004403b803b14fa03845828aa3002500ee009803b202a003a01dc03b0062004403b8049162621040cc803b00620124589884121ba2c12024c03b002600c400880770e420cac5869023161615cc8178199040500ee7c280138026015402481af007641dc84c8ba280ab00ec0088c6500ed012600880770076004c383403b8062004403b8b07035e01240098bb10e7a00c458381af1fe20fbc5ad80aa802700c40088077007641dc0098f8f05a62c12009c03b00aa004c0d7801100ee02040839099017902063cc83e300e31f347154013802201dc83b803111fe23f4582808100aa2c4433c8b0f13fe01c4009800f18762c3202ac0550ed20564040d077006229f40408b0482b3004403b83f50f163c0c83b81af02b20e3c1b8818907c6051c7fe800e82b306bc84c8a9e80ab1b14008807707ea1e2c3db87450eaa08ac35a8645001e0f8c7de84271c4e1c9417b862e807700c40088077160e06bc01d80499542038484c8b9680770e34018c01100ee0fb47e386a71fca3c5407881bf02b200c45cb894d02f218840bc801100ee0fec01d87b70e861d142a58c5f035206ac7e38031129e252c7f28b9702b23c5407883ed0d4e003c1cf8841154201240c28bad046a1c942a280550f3906168208d4917522eac6718517219a)) (q (ReplayFast.packedGroup 6 0x116e0e988b1112631947c788c684e701ec45d887708b6231c24a88ab20ee229424782731181123e28a848e892b0d64449445b83a622c422d888b11261254455813b18d2229224ac1d318ca22c222dd011112501ee44981af00f63db4458407b89d2224c24a88cb08b601ec521888a80f73ce4452874720ee0e140b1807b1155116e1fa83f908b512562748893092a31bc1fa845a892b437479c88a4891f110c22286b109e506e62fd81b8891b04e4098424f849e3d62245c0db004d12260a98138844b089430c4483810a15dc2c4447f8a1203cc77d860888b30d8c2aa443d838225ac0208228807f00fc023819a88131bf437882b88567116415986330d7610f420444598e521cbc22c823b0d550ace3d582b30f5111e61fc842885e71c641a1425b8b421efc0cb87a90f5a1cbc394878f05e6096a03dd00d00f511ae1c7837081ab035406f810505fd070e02f81c288cb19d432c867719be1ada1e4c025079111763a3864c88b722ac44988a523ba22ea10ac55b042910d62e78434803b156400e40bf81b602fa204c74b0ee5030e3df80c2874f18ec1d343d58e2a0f521edc03d096d04f6087813c867710444db820b07b610e419d81ea86cb1cc43df87a90b3a15641b2430d83a6102203bc30d00ed08860f8822085ef05dc17b42b38f1a0aca22cc2b304961eb2229c1dd14a5112e0a3801e861f0ad4180830e887f10fc15840bb8b0e02ea224c11105fd111e10082b8887f1bdc083443d8c22184a21bcb7f17260f8c5c343d587aa19a2015c05f005510d612284de8867056c0a9802688630cbc1de442d82a6056c015405780ae20344de4353865e0e741a941d98e9a07621d3c3a70b49103e020846523a11036410853a8643281c28e8a0c8613145452d40c3861a15c4321853109aa030c3448681061105160a2802683771e442a7407b837610548bc401d8aa614fc190401580f6005436a801c86530414280425d851e031a0d6c32904ba2a8c0d643d7819e152212ecac904ba3f1c54541ad84ba2a2c0e98ad515da0f5c56481ad18c10f5e0ee832980ea09747f28a8a84bb08f4564886713ed08fe0c28402847b06bc84c80d283eb06bc1f941938b421cc477c417b83a60162067c14707ad000e067800304ba033e11f87cf019e07d40bd40cf865208fc3e785750b42048c0bd81570e620ed418e835b080208240c98541081a1de420787af047a033c11b440f8e2a402c044440d8e921d2c19ec24b03da1eba0c9c73102ae0ed41ad85750b4205bc6ae86af0112064c3d78593047a0722194c157047e1f3c1da85a1036a07243988ef9055e0d6a11fc329047e05d419e8fdd081a2a8c03a83870e3240a2206c33d1f0a2d541abcaa303b50cf680887871c6a10644049001073a1a3470f82ad0e3505d66168175186908fe0ab823e8653448c0ab9073076a0cf208ec39f0e9a0cbc1ab8355009a0472007c329001d0c7618e800e827b04f400740bf817e003a11fc23f001d06960d2800e80cf019c007418b8316003a121c243001d102e23f800e85fb0bf400744098cba003a1a1c343001d0406080800e880f175c00744038bb2003a17dc2fb001d10062f9800e87ff16ac00740d781ae003a172c2e5001d0ff67b4800e87e7361c00743e79a4a003a03fc07f001d0ad615a800e84d309a4007425b84b6003a1f2cecd001d0f76772800e87af39ec00743cb9982003a1e4c7ff001d0f0669a800e877735ec00743b7a2f6003a04ec09d001d0ec6387800e875f32f400743ad99ba003a1d5cca3001d0e8e663800e87432f0400742f985f2003a1ccd163001d0e3678f800e83db07b4007438b8d0e003a157c2af001d0aae155800e840f081c00742a38546003a154c2a9001d0ab6156800e854f0a9c00740e981d2003a152c2a5001d0a7614e800e85430a84007429f853e003a148c291001d0a3e147800e852b0a5400740db81b6003a100c201001d0c6618c800e86270c4c00743018602003a1c4c693001d0ae615c800e86ef1a5c00742098412003a158c2b1001d0c46188800e85270a4c00743738c0a003a1b6c699001d0d9e0fa81ef02ae0ed41a9430f861e003a1b2cc8f0e62092c7b7435f8f2a0bfa1acceff001d0d361fc9186834720241da81a281230244007433183a62ce20aaccd3001d053e0aa814f0f290ca62d08cbe864307dc1698778863b055c3988d72862f20145114315983a3f1c5aa41658b421eba002cf4b000901de64181648033006403b411d803204720dcc01903710b7600c82dc8113006404440538032014a0c5c01903150c3e00c83c08617006418741bd803206f20c8c0190321005e00c8016822700640894309803241fa110c01904410bfe00c859a83cb00640f242fd80321c2a17dc0190c450bde00c833085cb006417242f380321572119c01904650bb600c847885c3006422c42d380323f7a160c01909050ade00c8a2a856b00641a642b3803241ea0e5c01903950a6e00c849483a300640e8428d80321b720d1c019034509fe00c856084e70064310426d8032309a134c0191f61030600c80c084b70064795420d8032083212cc0192339095600c8fd4832b00640ca41f7803207da07cc01901f1060e00c818284970064842424580321caa120c0191f35067600c819c846f0064797422980323c32105c0191e2507b600c8eec83d7) (ReplayFast.packedGroup 6 0x24a4180818315e601645bc87bf01860acc5b8852f1f8e2dcc5b690d92045060e8d08183065101be50a81d307aa0f445b7822715e635445bc8383079a2a4c5ad87430e720fb47508fed03520c9c0da80d103ce01bc10983ca87a30f441eac1d316de089c5798d5116f22db41fb8f97079a2a4a1e8c1d300ea2dbc1138af31aa22de4493892b02ce2dcc33a851b07f60f4c34583cd0af606a40d583ed1e2a2a4c35486ad0992131442480370a8605843ef4227925200345b6841501f22852006c1d316de0f8c3c2800d1a7e2de2006c1d316de0f8c493892b0eaa45bc8cd85df0e3e0dc41fa8bdd084e0e045ad86590d961ce42a58745040a01d4113884716e2217400643cd83422852037c6a701a20c64078815f124e24ac1f281e70cda0b9c3ce806f0e321c9443a8af116ea2dc475282348707074c1fd8b6e86f70e7455243758a66165c206850680170ecc0054373a25a1dac31c824b0f550d9e2c3865086ab16e47c6435394d6437451e43338a6e3762196c38f07062ae216fcb7d15ee3e5c54b429585be0fec14a431f88e621aa184c1d30f910bde05f82fe8037074c00d40f38f9e182407987651f250ba6617805916690b6e5948c1320be2b0a0d0c367034505b60b6858903410b3e2e185bb04960dca15dc39f048a0ccc1aa417f8b7e172c34d817e81f32a9c07c42b7967a3f945f6429b95ee3f945b741d9875207620dfc2bb037d0a561fa8af482d705ac6d5422392da0dea0f9c59f0445079604f8b3520462cca0e8c1d1056d06f601280aa82ff07bc0f9811e81c70ecc1f3401b803628ec7f28a05035e41dc524874702fe298486e8e1b07de1a9c07183bb07f9038e45780e3021604443ca843306e9038e0d788af037a079452d8297052a0c04174401b8536006c1cf8e73140a038c7e387191492152419781470be22a440e0859f18d602ea14dc1dd0536292214aca5d0d6213a45308781061213dc8ea8c5301e213b452c83cd18c628ec1f782950c3a281214acfc702ce2922071c0e314923f1c50241958616215c01340e3823a006e52f80e3032a006a071ca5f01c606e452f8a611ce642c451d41959ce6038e0dc8a05218a29240718fe5065e28ea071ca05037206d482e83ef1fce45e414a81c48037168451d88af1fca28140d787d5038a011c071801b0891038e7f28a05115e06bc2d080e303290a6e7e39077140a3d9451d417f85362924457878b1f8e28140bf8e7307de3e9c51d429b915e2a8c51d8fe5140a10540bf429599f22982141c02d03d903ae185850281bb03ac06e822084e732c479d40a7814e1d646cb426383720e3c1c28a1484bf06e40b1815f1401088e0c284e4839f0e3417b41b9816e074c4f840b7816e00ec4fd417f835e16843ea82550389046e3df9122816f22240e989f1023627b455189ef07ea05fc05b81ad04b62dac4fc417f823627b455189ef1f8e27a209fc0ed088d046e7f289e906b241dc4f740b7835e3ce431e89f500f703c41914055816e00fc0cd805f004d00ee03d8055007604fc7e3811b1f6628e209fcc6f1401046e0ab8f2108360fec6a88c61035206ac7d983ed1e2a28fc5228b5b0e8a1d0c2a58739076a15d408d813f147a408c2c08636827f03c435388a10f02002457890410e3229043ce85450d6603d433b8ca082371e643e6811b1f6601d208dc7810cea1e747f28719148a2d6c1da8662807706e40ab81dd075200ec1c68095040e1c647de8a03149631840b481a7231e293201dc1b902ae07740bf87810f721a9c0b787d700e615d41d4874d009205cc20d81231de604fc1928333039e00ec8c785930b1208a201dc7810f721a9c5ad854b0aea088c12f8a03149a00ec173828f004e13d408d8a4a807729343c082ef06020f44528847f0075097e1f18b2104be0bbc141422381e20c2c78a8a0b1aee28220e7c0630452009c06d81c91962160c2c2861503d60a54131866b01e219b478a8ec107c6280a09fc15702de1f5c0b983a90e9a04fc33f8017059e0b6c0d980db04c607220dcc17f040605bc50788c51f8e31840ab839d14a6069c1a981b91ad905fe0ee879280ab01ec4f48fc713de1e6430f8fb300aa27b203dc07b02fe31bc4f6417fa06e0fbc10190dd1f1e291203dc799083601ec3e581dd02fe363c529417f83ba080c63283ef206e27ba03dcfaf0e9a1e040048f8f13de221c1f183f506e20e7c7c384270e3e1c943d08b5b0a961d143dc86590d961f74352823d10aa2184113831f13e6003631b867c80171cc42ac829a801301ec00484411fca3f1c45288ab20da35b2004c88b04e6002c004822301ee1ff441f87f7105a1fe441880f1117601ec7f288a50b6616c42d7800d088211147e388ab065a0a2c2088aa311961e042bf81cf0bda1a9c35b86c502fe22dc23f8f2282ff06d42cf817f1c160f546f8422380f63f94452887708860f7439e88c71e2a3f1c458822311550f760af855084e701ec7e388ab04e603c47f288a507ba1a9c358840711810f7603d8fe5114a057c221844507da154427988b10e7a14544639101118109ce03d8443088a13ec0af85510f663a8203dc443088a224c03d88bb03a622c413988cb0f024754460845b115631bc4528fab01e235dc1ee88b688b7123c22d888a891f074c458827311960f8c1fa8781112608e44258fff114a231c1c788ef1131)))) (q (q (q (ReplayFast.packedGroup 6 0x6cc0d8815718f2202401f8027177a066c18081bd154a05ac20c8017005a0d1c11d80c105f9070e1ce8a3c837b065c346418f8d8a036c29c8404819b074c6328755019a063c16d80770f9e336c0de905f016d06f60e9875500ee1f3c66c8321023639245a384db0a75063e06680f998ca049c52540cd83a6319402c80cd158623a4542909b04da03e455a872d15c1033663280cd0232417c60a89cf168e105407c40cda0be319407380cd1651060e1368a4a80ab077402a8127023a28f40a8c01101a2100a093c415136e10540da83ff076e0eec2ca833507fa007c0e8411d98de3f945a3405580ee16847ae805480ef01dc3aa835902390436812902b23020434120407782321d5403b8a6a823b01dc02a8127023604745a3412783a601dc02a8d511fca0fec08e87cb1afe2fda08ec16718da404c02385a1036a324c1378349068501de0e9805500ee049c02c811b168e405454280cd82762a8c58d407780aa219c0e9873d00b204745a385a1202a2a141c982f30eb9015602a8b4500ee3f945fa841106020dea03bcb4515be0fec19387b90d4e3f945fa8a691e2a03c41e4405580aa01dc56f823917ea426c7d58413019a074c0da9033065e1f2c7f38ea703860e6c18b8dae819b0e04066407783a638ac80887ca80ab060c03b84230702272c0c78adf204a20240ab815100a9063e0e98385071e2fd45c8841320660c4c259418387f22fd484d8a6880ef074c1ac87cb08520bbc534807718e1057619283b6829f03a42454031865e0e7c208803119e209cc14b8432823b053c58d815d03a604743cc8070823b053c08c80db140e2c6c08e815d87c60774594411d968a2c6c0d08a850f021b1448689111f0e3b0438c85df0e3e047459483f506e21edc3dc838f0e8a1acc1bc8af9040a204c3228217042239d20a7ca070232036c5a2814f167e167c07291b516520fc40d08a84829f2d14286814503422a147bd81470a86424c0e041458896152208dc20307ea0fe459481dd1635046639082031f0e1074814410382e606bc1fe82c081b7270c06d8b41020609b4532410ba04a053c8c041039882040c60780db1682219c532410383a630941f18103187e1c848cd410383a630941f180db16823e3c56d83f123362fc438c839f0e9a073a06dc0db1fca07745f840db9f8e303a06bc38508f103560768c70819f06d469340c7848a1dd201cc0db0071030623b82248143086c8d4831f05ce09f403281188133061415c40818bba3d5c4298855102a200c63b8001216500e614782b0804308a40a2401f81b6042c00cc28f1e11004600c81550022007c0108381013100860e98abf15660e046708ab101a200e200fc1d302aa007c53f801111b203e41f78ab3070201bc010906300e900860e981550022007c53f88d901f20fbc00c8abf15660e047ff80771561007e008801900de074c1c0802100ea020400f898b17da03e41788d78803f028417883950852007c1f183ef01f203044b9408183a601d41c08b2516320bc421583e30852034458b83ef07960cfc1db4021870200845538b0101a2007c18c814702a605640c48081004d02860e98b0112ee007c0a38433031202060ae8fb880ef2a9c58080d1003e0c641d5887d02a6056405d8293004d00861c08b2501a2008458b80398796079c1a5833f017646e2010c1d312de2c62008c1d30042055401c8b19156601640af8beb013202845f1808117ca004428d850d00ea01dc5f3401183a605545598019010201bc22581870a8e01cc1268253089a004403a81df0dbd02860e98155156601bc03e844b117900e601c807301a207040a385490e3215645538153037902662259058807301bc00c81550042026401c8287157e0e3c0c6403980de05540108099019e028400f814702a6151c5538d51157a236406887a501aa365401c8ab1036a362437f80c7010a10ca06ac0d102a6151c226854911b20f8c211879b156206d46c486ff0ae2031c2198d4d010a127425080110a12186c36f8074818f236414980d7018d02860e98155019e00646c98ce11c3e2ac400f8d8901a2051c55b8db90a8e130405086fe819f01bc1c788d68143385c042840f0f99026653f838f0896063a010c02118f23abc2ac402180420264020810505ed026606a840a804303540e040198042404401080cf003237f458e40198042033c48081571012006458d90230a2e113c5cc402183a6040c067806f0042046c1de8aa70142051c0a980e70b42240453f8903031e01cc03e8b1b013215c423884a10ede0dca081c103019e01bc1c788d904da29fa08dc10303a6039c2d083ab004a1064552410383a6033c4bb826d1631033e03785a10306033c7e381a10206046c1fd842907020e3c0c983650cda01d41f68ee10d621a9c55a88790659046e1788f5d00e9040e0e981cd12e62ac40a6838f020610a2067c1830342074c7e38bd5030601bc067811b00e9033e0e98d8917ca2acc2d0851b019e416445e8549049a094c38c86df0cda121a0c1c1d3030601645f541839f8e01bc0e985a100b22f7c0da900103a6016455e849b019e4162081c2f104b601d2037ca1500de2dec2d0892902062bcc06a91a08207074c50a80c316de01d40378b7b1f8e2db46c4901316e6051c1f68f1509621a9c0788b75020643345b840c383a628540378b7b0b42) (ReplayFast.packedGroup 6 0x29140868a5308263eac760866d0602079c1db8111033e0ce40a7410d812a29143cc821b02d60fd408d4095843608e401d40218d8a008203dc157012a0712010c21b004200ec53c85a10372231453a807b14e604345078fc71fca3c3c529407b821e283c03d9024821f1ac41f6821a804329d410d817d0566008453986790646294c0788fab0962283a010c12302fa086c0ae802107f6045c507402182fa048c0ae82b50566231479c810f022a283c71a8e1f20b20dac1b78147007e008215ac12304360ad471a82c90e350ad610d841d0489045e0788a750646045c53942b38372086c0708a4482bb0acc15a8a4502ba0adc7f28a0e856f105483b8a5282bb06e40b1821b20ee0d340ae8a52856b086c15a861d18fe283a15ac1b907de3ce42088a0f1f2e294a159c21b03720e1452282b307de105c0dc821b070a29145078f9708a50ace71a841d1c550a6e16c82cd0561074e0e982e881e7074c079429783a60b7a0f2c1d303c9088e0e98222852b074c15b429383a60a6a143c1d30f2d0a060e9843082eb074c0ba427f83a62162139c1d3105d09b60e9886884d7074c427414d83a6053212dc1d3052909560e9881084a7074c3c3424d83a61d9a124c1d30ef5027e0e9809e848b074c1ec424183a6242211ec1d311c908ce0e98bec845b074c59a422783a62f92112c1d31361086e0e98a5e8427074c51d421183a62982101c1d315a507d60e98b3683d7074c5f341df83a630da0e8c1d31861073e0e98ad0839b074c56c41c383a62aca0d1c1d3181506660e98b7c831f074c560418383a6263a0b5c1d30f9505460e987cc8247074c3e7411383a62cea080c1d3164d03fe0e98b3c81f3074c54140e783a6106206dc1d317d5033e0e98c348193074c60440c383a6048a05ec7191ee6005a05bc1d3002e1d6403e80b6814f08041cd835a812b055c6c884f50452025406781008127393472484811c7d021e56e82b880e3080414040598626080415a811e80ab15942824043833e0ac42fb869a807f03a40e040279f4a405c04980870451005e02c8071007e1b1400b80430cf2036c1fa8fc717ba41dc48786a716360e8c0078173061603ac01384750f7a141c2cb83a0808700fc2d080710086016402a8993132e2ca41fd832707da3e443db86a90d5a069c0d481ab1e2a1d0c06481c4802f00fc02a8017132a060a00bc03f00b2010c03880170e6219e406d83f50f1616840d781c5028e1f540238f030312003c1c0855905d9005e0e980710d8a0164021801700aa00fc4e587cf01f20e8c00780e705da063a038c059002e00fc03889cb014e09b453440a780e2010c02a80f880e301c402a8c111f8e08f45a1407183d200fa021c07100b2005c01f85a1014e40444878b45209e3dac8008809076a1664398804304fd029e038803f11d22a1413681b880e3015418d8059002e01547e38c131fca21045eb4055824e00fc2d083ab00aa2a8c7f28a3c80ab00fc2d083ab140d00fe0388059002e015401f8adf01c2029a02ac0bd00b2030c63781d300e201543e6816700ea2fbc28d8e4902a214ea061c05300e10156038805500b102f64e78059002e311453581a315c202f40708bf6817b273c02c8017188a00c4038c0bd00b2005c03880c301fe3054621878b074605ac5a381af03ea41dc61e8bf7072e1d340b9839f0226036a07fc1d300b2005c03880c3017a1f341f180ff158603845eb839f18e2387c1c780ed16fd03fe0e98059002e01c406180bd1f1e21040cc40c380b231141f18c1280e3074c03880bd81860c0405e40c383a6016400b87cb188a363c60940bd81fe20240e680bd143601645358a4b038606e205ec1c102b6054c0a381590f4a202402c80c3039e2b0c1c780bc839f3f1c0e78a85003e0d7a0e7c0591f8e0fd4070838f00223ffc16e8b468187074c02c8b7f086e2a647e3823915f20b7406141cd81fe016432283b3154a31c41008d37087d03fe0e686450766080406880ff0aea055c29e41cd80b2034450d8a6b149600ec0e1c3e308d506f63a6839f024b05dc65681248337014c03a418b8d963b0206ec645075d014e20889b7006300c4029839f19a203741194125882e062c092822d061d05ae7e38c14823b0aec0f5411b882e3aca07cc17d00b2005c16d8fc71689033623e83b0814f07745fa407783ba01d202cc1d300ee30ac02c89ab04da295a03bc1d3135a26a43c080770b3e308c0538c2904061cf44ab8f9d0e421c2469f902909761e743ad826b078a19c4300871121f1029e0e980770b3e308c02c89ab1f1e0334602907717c60b743a683cf014d037e33b87250d15029e0e98f39049214d405340cd824e016203bc1d300b206bc4d581c7038a09541f781d300b2437403b405983a6295c0e98b3300b2074c4d58fc71fca30145f180538e9a10447e5839f00620a5c06f805280b3074c02c8c2880ef39cc5f1403f802e40547c2811d03ba2c6c01f83fb03420d4a01fcb451fca2fd200bc0cd002e13e45b4811b168e168463290031651005e07c8a071aa229ac0e98755002e1b143e780f9140e063c1fd8e35019a40540ab8809200210645db85970d1a155c26b9156802f005c08c8a6a802f03e4066800300ee005c6328b28802f0334001807701f23f9439e8809200206cc0e1803f22a6420c38c875b0c36074c80090830e6a)) (q (ReplayFast.packedGroup 6 0x343328377074610cc025806300be01940048133010a0dd42998f1105ae3b8c0f682e102461084016887d154a0234149404b82b202ac0044047825a0022010c08d18e209fa00dc1bf0013008400487911c62006c01080090096009a00dc021001216848da804b090e0ab41a18fdd02ce006c02a804700b2159c0a085ad01e6333a023c01b004200242d091b50096121c15782ad06863f740b381b5038a011c2b885750ee21db47b086090302098c70b4059804200242d091b501fa06d40e2804b090e0a9c1378143029e1e441c5816700aa02e423a804706160ddc16982ad0ade01b417386c1086a07b202ac0090042012c243837701fa0e2c169801b036a16848da82a704de07142a98341200206441318cc28097002401083ad004206d400485a1015d01262428016807718e41d240279fba121c0cb81228043006c01d83f50f16002401380210e6201241d9855920ee1edc39c8f71002e012c1008d2302d20b3c51f404b804e012401d801b0f160fd40108f0307660024398831d07ce03340dc403b8012009c010873100920ecc2ac86b50036294401d8a031fca0fb478a84b113c61a9c0788a4f0e9a3dcc02a80170aae119c23986410d5e092c30d820d1aae293201dc0270042006c0048731202206e4070803b1471009e025801b0092009c0dc905f140622a400485a101c20162013c8a900121684013404b98ca006a024c0490042006c63280490042006c004804b202206e42d088a9027601660818a3880970124010801b0012012c5018a1720be0e440dc90290e320c34800404b850e01245b580208093012402589e320ee3f94501404b8092006c004901104c606e4640842903d2038450a82f100e90126025874d003600242d080c3073e00b41b2855900b2042c03c809902de15d40ec8157009202246ae835b078201ec1c687af014610ec04e409980360bc414381b9071e384c6fc82c3057a0b2c1648de51bde38746e7805b0d621fea03cccfd14190166025803b873e156401d404b8e62002201dc10d001100360c2836d05710026050809900f222840068a01007605f412f801b0096002405b8fed03ae06a45ad83ed0e8a1d0c02c87190a921a2c2a2814b02ce178411a8465147d02de04c8079001a035c50040a18132003403c8a010076006c0548a3880b3016401dc01b0076012a04ec16d09ea14ec3048d311abe108c6a7408b8572343c158405982fa026400d804b013a0f8c06b805900f228e4050838104c608040ea835b028e022c11f8a3e811702644518201080603b4045814e8143006c82f80210132228c0508a3f20c628541d98201080603b40ea835b029e051c045d0cd0432022c00b40a18132006c0c2840320c6285203cc01b18de012a02cc01b009631bc06b815f02fa026400d800d0096002445088a300ea28e482f81b500420fcc6308b5b07da28fc0d487390e861a9c06f8f1509be03c40f380bf00b2098c50a818d016e01e482082351481016618086450402028402c409d817a035c04e80d481af0fec00d40d5884a006a04ec01b02fa0264025838504c628e44ac809c817b02a400d40af8692071204cc099108206e40578053001a223c00d804b0eaa00241438a031ffe2c845ad8bdd07c6466c8b7838f03161d143a187250cb227f450682050c8a389a057c01b0096003404c8841037202a405e80d5050e02bc06e8a5081ab014c04c40bd813221040dc839f00a6057c00d800d02160e3c011818d19aa387c82c801700e609440a881470c860cca057c201108206e41cf8fed064e069c1f98a4d04ce05a405e40998042006c0258d51001a044204ac457097a032c057857e80af1e0c38f8266801b006c0258c6f024e39cc109804b00ae3e3c0dc87551142002451c83e322de466c2ef87190e3e003403a8c8110da0dc42138b5b0cb20e041c787390a961d1457882050d4a005c43086371915003610983e322de19b41ca8c3b001a28fc07682010131015e0878e730426012c1f181271471012e02580d5148e084404a802100ae03641d98a2481ab0254010839f00ad02560258211012a04ec52340958422012c82f8a110eaa05f402b839b18ca29541408413076d012e02b821103720354010804b012a0e7452340d58372015c1d480d7148d012e1088057070240dc1f7842905de1d5478c902916d640e40b5861b0e32295435386cf02ae202440d832b14ee012c66b870080af035402b8021042209cc7398387148d035602b821101aa0c0408bc16b18e1035650880570042084453b85ff144a0c2406a4057822e295402b8fc71421015e108811714aa0fd402b811b20ee291a08dc1af0e9a05dc47784170c7a0df41dc8151058a3a2208bc053148e3f940938a1080af015c523874d024a015c5238a111f8e014c52a40578422015c51280d901af06e47f2907714223e1452a405784561d1c10883f90d8a3f945088f8f1f5a1eec0dc8789070a058c06b8f7b031a0da42a8814b00ae11a4374411588da005a088c1191421043e0b58e2a821b1684081410b942e3f1c4fe409584ea2842010c021141e02547f28a44812b114c14c8021918a008453c85a10216294c83b8094821700841ac8a788043086c01083e3024e294a010c8c5004229e42d0810d021606e2086c02114f21684462821b047202560818a448043008453a88c5012a) (ReplayFast.packedGroup 6 0xfb41e986a7034e04f41fe819481932b1c358818f07da031e00f8a80814b167c05281851502151c0d786a0814b02940c2836d0b42063c81d80c6814b063c05280c789622b1a060c013057102fe009804b8382056c0a98025009501c60768070817b02047f2801f01c22a02006c025001902ee18080028173004c0128010816f004c0e040af8866020c10c40ad803e2cc200cc20102d2006404687788007007c0014009825e0022055c135001101de03b800880eb01d4004405380a60022053c52f001102962918008814714a400440a182560022047c08f0011027608480088107020c004401f803e002204dc47b08c5026623d845e802f124400b40978926005a03bc52d002d01d6293801680a7026c00b404d8c6a005a01dc46f002d00662b880168007000c01d8019009a0cc4067817520ba3e742cf8b5f04a501360018019009a35441fd831521ba01da026c0030032013201dc1ad0006006401d8331019e05d47e38f9d0b3e2d7c064403b8006006401d804d82322d5201dcd5107f62d6c86e8fc70e7201d460e816f073a3e7a001c00302a2077c5ab8fe507f601d471a84111f8e307a00cc00302a200ec00c8053009a2cb2029c00316ae31bc0cd404d8006363c5ab401983b602140d6839f0076000c0a8805304a602a460f80190e9a057c02687190eee0d6c2b88147002e061c011807307622e02026c14500110066054832702be002400c8d2f01a208045c0838f211a41647558dcb060612b201dc00303be0cc47d98fc700ea014c06440038076000c7f2807515463f1c064400380060d5c01d40038076000c0d6815f0b42025c129800901a20c9c0918fe500ea3f1c7c881a70392051c82c8187071e01cc0268b80812f025c00181ad00761b9c0d281470e36416204bc009007605ec2d087190e620f5c18a403b8662000c0d680e100ea2a8c00181ad06622cb41298bdd165a034c3538253165a00ec6328b548077025c01685a112360e7c398878b1e0606340c48073028e029c1ad83c115fe0824697807d067a005c237803a812f246c1c08393071e2d5457f87311ee6025c1008017050605a484183f3169501361cf8201060a0c440268278812f170c2e081f7043e0dfc3574025804a0022046c649002d022e04b8008810f005c8b28008810b0684004408182aa0022033c1310011012624f804880cb0e6c6384063842e03b4100806304d20e9c15d40638522015200fc0d10f4a05240828a21130215ac00f806500ce141a00fc10502e203443d2830100c60564023801f0395019e3ea82d70d7e3c1c0214065820a00940688149085e018e068801080c30ac419f83de80b337fc7228e411be602046ef405580260ac2026c61103e20ac415c86650bd60472020ce431c8a1b2c6ff40198082039400c87a50a5a167c1558f3102510106072802b84020042010c433046d0066072802109c206dc026801903de0aac2448130804303942cf802109c60724028801903de054c012848c8043080415580e5002100660f780e50c2e096400c843b002100660f7861704b20394271812b0021004e06880088023070402a804102b2054c0ab8011027233fa008c009003200ac0e08055008200340ac87a502660194114805900220c2463880130a4602340ba401380ca0064006805900220c240158055038201040ac822900c604cc3298021010a3cc40ab85930186120c0da853300260a9417180e70b521d44330401180b201540e0804102b201941148063003200ac030806706a20d1441483610021019e0158c7100aa070402081590452018c0da81570ada096c14b406180b200340a8405980aa0704020815900ca08a403181b502660064015806700c2021c37c8351068a139c12a8011029a0162030c1c1005604cc033806100ca015402081590452027415c84090dca199417d80c1018d019e032806700aa070402081590452021400c8157005601cc0068147011631c404c408b801a05aa032c133003207040ab802b00aa01cc006814712d6022c2988065022e026613588bd03c9019602a81c10266055c045840f00ca018c015815900c2026404e82b908121b9433282fb0c32031a04ec1c100560d9c0ac8351068a1dd48758633061d02660e0802b0266022c030805502ae103c0318019010e1bb437c8351068a139c17581e701cd022e4b581330382055c0158055008200343d28099011602740a88774813b12641aa80a50a6640d403285070c160ae204cc133038201544b58019005600340ac87a5061231c40ba808d04ba10ca046c30918e209340e9867504fe194c0318065010a008400b8533041218ac28391d91db500660e08055008205643d2801905fd022e3998351011502260998008805707041a582b100aa01040a9802b011a0d3c04c800900aa0704020815306960ac401582b9001a022409940999ba636fc00480851bc202b42ea85e70bd2118c764408d83820d2c1588159051e10ca044c6f502a101ee05d91b480f30b54158406d826e0022030c19f05621bd4378876080ab01540ac8009008e070407d843280ab468c004400d90c606c40068207009631b40e0800d068a218c0ac82070452018c2cc85a106a21eac0b2819706960184111805f054a1f5402a40599c2611646f3405581ce0b8a006c863036206cc3ea81590f4a070415c82b10732))) (q (q (ReplayFast.packedGroup 6 0x10f4022809304e210b4158400580a601b2000ce49002a00a46f98005006600bc0008801102a00d470b800921a60b1c0098e450382205c0908dd0801300d470b80090ede048a01ac001100220540028033002a00a46ef8df3045e37a41638e45058a205c6e840018052377c00083db1c6d00be0028033045600240148ddf000238dc01e8d97008208c41238de91c2e18443b786f31efa390c723804d060d001600480151be6389400283ef078600840dd8150800b00bc6ff8e2f000a0b2c72240058052377c0008e37002a07f44008df3000a0b0c6f4402f805200541778054801300a400a83010066047c0bc80091c921b8c02c875502d5002601480150602047c3778e48800300a400a80010012047c26c82b0801300040c28009103a1fc400084b90052377c00a8df30f4e36f2004c001002a37cc712800909b236f40588289050a197c1e1805b1c89002601a8e428003000400a80291bbe474c6cb802f0012047c72185e303fe01364008815006b00546f98e251a06217c05983c31ba20b2471740098002474c6cb80150052377c6f98035055a36f40048dd1058a37a40fc82cd1c8900d600a80290069000600a80290002047c01ac6eb056100060148ddf1c82177400a8df31c4a0c0400081071b7a17d40588035009a07fc4008807102a3ddc02e83c31c5e095c00482c91ba1017614583eb0cae1e6434d404d80520054180809102a23922000c301002a00a4724800101220542000c301055a390c0018e410d8e391464f80150052377c6f98e250bf2391c3cd82cb1c5e0f0c1f58839106a3ca440a830700023e2a014c0290552013202dc2cb1c5d013600a8e2503820d14026804980f60082020ce411b2e012471b40298402015a00ac02900b601040018301011201b402b82d90029016e01280291bbe36f471280331bfe0224036807900ae0a6c1688e2f23d639146f4841f1002200c3038f4b104602d417a8e170d9e362a004c0f100110106014829d054a37fc0368e4300ae09c40324015854a09c400a402980e237fc01982a71c860a8c6ef805d005234ec401882300b60b64020806680bb01c46ff82a7054600cc02d81e705b20b4416a828d1c8a01046f48e2f0c0e0174077835d029901c615f805b853e37440198dff0156015c15182a71bbe390c0fd880110063d2c41180711bd2016c6b291fb041e391472082771c2e0d8c16b8e2e80e3389413082651c2e3904032824e80cf00cc0f3805d05e9019636b84fe80bb008408f80331c4a377c721841f07c6178c71781fb10161f8433d865905ae3912026cdf3078e3832020c0410946380c36b8e4e8077077401040338456015a00ac0150e06000a010c0b90042061405f808301da056421e4021802600cc01081c1028e00ec45e8073017d00ee00f90cd16550086010808d00a60ecc0384021803e00ec0018021034600cc080905d029a0c04026805780260042026c03320ba0fbc0c182e48077015c01081a30e7a00cc3628123003e04040af905d048a05341f48839177e1f6c2a8819900ba085c6f5402180ae00cc00f801300ca417c05685a1120a02f458b873d072600b4012802115ea019c10490671a7a000c187823b0ea200ec026883a80cf0e648df8002804300940098201076200e40478083004101966108b2f006618fc19380bd17be3e440d38ffd028e416445e838f00e60ec45c14057803e01f43cc816b00ae000c08c8b2f07da1a9c0328301014e0e24382406580fa00cc02b80030232305c31f8b5b0e862cbc6e28f1507da0c0400980df00ca0e041c78b830402019c15c816902b6335c043406780ae000c03e8799023200cc59783ed1e2a18fc6e28b5b0e86004c032838f17060e04228807f075d019618080f11342268c019905911ae052c039823500ce028c60d40578f321b14184803300fa038402b8bdf00260094032801080fb068c02bc0131cc9008e03e851d0c5615340114045808a0262019c081014a015c565873d031e02f4558817300662b1446f8d5116b633e454083ef035e05dc0f1887b0f29015e0c780c71502015c00181e9159a00cc562859f017a2ac447088dd07f631841f68f1516b6069c0d486a701e21d0c3a28d49158e1acc27580f5030a029c0e48c99028e056c3928547046a085422680371b821f9411040c780ae000c0c780bd037a2ac2019c033014b2b3402b800303d22b2c0cb85a1031e02f455888df014a1c640b2877f10960fec0818a80814b063c05e8ab102e6015c00181e915961cf40cb88df20521d6c1c083910c362a54100831304f60ae410e814e8067031c47088dd031e0fec630857b03520fb406f8b5b0e863c5405284eb046a115c2a38033098d02960c78d5115960fec02b800316b61d143a183ed017a2ac41cf817311be238446e8ac70d7a11943458719071a028c0754057831e015c563801f09622a0202bc18f017a2ac402b8f391501015e0648acd031e029456288e111ba015a04ac11500ea141202bc0570cea146c63083ed0f02037c2bd86a90d5a1a9426284c90fde0252064c18f019a04540648a8100ea3c5473e83ec819b063c0648a81014a2b1428d8cf5219a15140a387191ffa069c841866d098a15e462f40c9831e02f479c8ab0814b032425780cd159a0db40f9844d014903360c780bd15620324257859f11be05cc79c8a8107f6) (ReplayFast.packedGroup 6 0x3c05b8147004215240c480010e320e045a8800315f9003e006800f002a00b2006c01b0102007c006802515110036008801b003e02040068a8d0e7a005c02b8097004e03640004017800a006c00f8081001a2dac546400d8022007c00d8081004a2a243aa88d1027a00a453f8065000a2d8c5ee87430e8a1a9c06b800d028e3ff401f803c801b006c040801f11a6233c2a38549002e16d4437800c8053004483b8048804b004400f80810036002402b8097005629fa00dc0111f8e012200cc0490023004400981c1028e0082008c0250022004c014401180220a9415180428023030433282a700ee004402982a70035000e00c8002800f0384003402d8852001a015c0ef000d009e1f08006804731940034021a19a000a00bc455000500561c78006801f0354003400d801a1c9a002c3f5000d000603a80250026000c0008004801b009400180070f3201140278c70800302cc0004007802620240034009800612a406f4007803e002407c8fc7001a01e4003804901fe000c0068049009e02c40118acf000e01240074007801a0214003400d8012003402481cc801b0024003801503861e640068fe501f10036049800c802b08f40104007800e000a007cfe5046500360018009039a039c1014009803e0024006800f01fe0a54862801300aa0052007c003001e039c0fa400f801e00347e38fe50026015400a81ea801f039c0014009801a000c0278009002e38fc2278074801b004c006886303823abc186400d803e009c00690c504810036398801f004e004c431908306ee0704072838b0362003c1d1802b005a0e7c0ce8041001900ae00181a70f1609540448e2d1b7612f42bf4027801e168403d805b012203a404c807d00ca054c1c582ad03da31d41348032800700d400180ab003e02fc04080691fca02e403280871f2d000e00f802b006a009c01783fb1fca0c9c06887b90d4e034c064809d012a000c06680a901da01c2017c013004e00ac01a83fb20be0c9c82d87b90e86034c7e38f9100ce06ac0a38f150a8e15240b0860e804f00dc01785490e3200d402380bd18ca009a01bc02f005600d402380e1018e02ec03283f50f163c0c0c48063071e029a017c02b006a011c00980e1018e02ec0a380671ffa0fd43c580f116d606cc3dc80ad017a1a9c1cf8731080200f2015c02b1f8e0142015c02f006a00ac01c80c68057012401a804f01a20fec015402f805e004c7808036805f0154017404980260172017c02f0026218a017c0351fca011a00ac025002a012c046802e8083018c02040358f32013c00980350012005c71f8e2b07c607046df806b0fde3ca41ed8de1068a012414e834b18e1014600980379012014201ac013006a02e400f80bf016a07040a3815302ae01a402f8fd9117a0e040758073006d017e00f9059017d00d600f8035017d00de100807f01da08640a74007800e3f1c030400780be001c01b803b01b500de7f28060800f01841fd80b1019e039c6308f1516b60fb4345857b03561d1438680d7098a132422080370bca032c3f787eb0d4a1fd400380f680c3007c067879900c21e1406e809f0f390186009805500c21e6400a8025005e189404640618f32007c08980dd002a00940098055008600bc3c08fad00da16e404d8b2280bf02c4067885a80b302240208e34808b03740098055004a0054051804300be0184036805880370ae400d82b08087111c00840238002004c039801f0142029400881c100a6022c0478083028e08a40e380451c7e113c05f88bd00d1000e0118002805f00bc021800281e319e400140a3800600bc05140ef88ba000a075c02f04d9021e017808681cf314c00140e5805e33ca03bc02f00ee000a036c003005e01b206fcc4b0005037661d800281b32d9400140d78d52000a06ac2f10005034e358800281a300bc5fd40cf8cea000a066c02f172903260178c46818f00bc58e40bf805e08b205ec02f169902ee0178914817300bc11340b5805e0892059c519000502c628d8002815b00bc5a440ab805e0742053c02f15f501a601781ce80a300bc543404f80a2000a026c04f0005011e0178b4e807300bc0328b4e806700cc14940359f8e00ea015c04b1c69000e05d80a5002607040158003007210ca001c0bb0572004401a80830006013403480468057004c05d802a800b001400840a580260562018c01f01110086018802080c301840104027804e0082021c6c50085028e362817e81370cec01040998326008204bce310041024e0f08020812303f4010408d88720082044c3bf0299021e1df824880ff100c010407d866e008203dd1b5004101e67c2802080ef1b1481a407191ee0082036c6c50b6d019e6b4802080cb2a8c010405f85f2008202ecc6d0041016e809802080b3082c01040578f220082001c6f1000501560da802080a31b140a8404f8d8a048a025c411004101061df80e6805f0614012801102b200bc0c2804a805f020c21e401b8542006c02640178082025c0178013002e02e4076801b0561005e0178041012e005c0098025009b09f40084041804a0102022c4d101310106009802f04860ae42fa8461009e070201ec5970362065201ac08300d900be6978185040201442fe801107e60aac04d807709c500a601582b0802b079c0104009804a015c00981c102b201b4044805f00a6)) (q (ReplayFast.packedGroup 1 0x30c398800b0402038c09f82b106ee0e2c3d1801d018a02ba001c04d0022007c00080590091000600f800d007643140048023000a1e2c5b18f030e72) (ReplayFast.packedGroup 0 0xd000e006400180010062003c03783b3002203b405280130b42))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28513 : (runProg 6 (evenMask 217) (s28513,get4 s28513 0) p28513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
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
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h42 h48 h63 h64 h78 h80 h87 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u106 := (R u42 Z2155 42)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u48 (R u43 (R u42 Z2243 42) 43) 48)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u48 (R u45 (R u42 Z2330 42) 45) 48)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u112 := (R u48 Z2435 48)
  have u176 := (R (R u48 (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) 48) u64 64)
  have u49 := Z2488
  have u113 := Z2489
  have u206 := (R u176 Z3758 176)
  have u208 := (R u176 Z3759 176)
  have u210 := (R u176 Z3760 176)
  have u213 := (R u176 Z3762 176)
  have u214 := (R u213 Z3763 213)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3885 u214 214)
  have u41 := (R u45 (R u43 (R u42 Z2103 42) 43) 45)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3618 u214 214)
  have u164 := (R Z3654 u209 209)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have good : Claims4 f s28513 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u90 Z920 90),(R Z4772 u8 8),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u63 Z1588 63),Z5703,(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u49 Z2576 49),(R (R Z7339 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z172,Z3930,Z172,Z172⟩,⟨Z1041,Z4926,Z1041,Z1041⟩,⟨Z1849,Z6070,Z1849,Z1849⟩,⟨Z2762,(R Z7622 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R u87 Z332 87),Z4206,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1231 87),Z5205,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2044,Z6376,Z2044,Z2044⟩,Z2888⟩,⟨⟨Z568,Z4497,Z568,Z568⟩,⟨Z1413,Z5369,Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z6680,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u63 (R u45 Z3108 45) 63)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3545,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z979 87),(R Z4795 u8 8),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1630,Z5750,Z1630,Z1630⟩,⟨Z2637,(R (R (R Z7362 u16 16) u80 80) u94 94),Z2637,Z2637⟩⟩,⟨⟨Z189,(R Z4001 u8 8),Z189,Z189⟩,⟨Z1125,(R Z4955 u22 22),Z1125,Z1125⟩,⟨Z1887,Z6148,Z1887,Z1887⟩,⟨Z2784,(R Z7701 u94 94),Z2784,Z2784⟩⟩,⟨⟨Z385,Z4248,Z385,Z385⟩,⟨Z1247,Z5254,Z1247,Z1247⟩,⟨Z2078,Z6440,Z2078,Z2078⟩,(R u42 Z2958 42)⟩,⟨⟨Z615,Z4541,Z615,Z615⟩,⟨Z1445,(R Z5450 u22 22),Z1445,Z1445⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6781,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R (R (R Z3182 u46 46) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1000,(R Z4842 u8 8),Z1000,Z1000⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5800,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2669,(R (R Z7383 u16 16) u80 80),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z232 65),(R Z4035 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1178 87),Z5002,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1956,(R (R Z6252 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u87 Z2832 87),Z7818,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u65 Z437 65),Z4308,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1336 90),Z5278,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6504,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),Z4592,(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨Z1467,(R Z5477 u22 22),Z1467,Z1467⟩,⟨(R u113 Z2511 113),Z6953,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1023,(R Z4866 u8 8),Z1023,Z1023⟩,⟨Z1780,Z6000,Z1780,Z1780⟩,⟨(R u113 Z2708 113),(R Z7433 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z285,Z4079,Z285,Z285⟩,⟨(R u87 Z1194 87),Z5027,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1992,Z6308,Z1992,Z1992⟩,Z2867⟩,⟨⟨(R u43 Z521 43),(R Z4340 u22 22),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1362,(R Z5318 u22 22),Z1362,Z1362⟩,⟨(R u107 Z2234 107),(R Z6580 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R (R Z3078 u44 44) u64 64) u188 188)⟩,⟨⟨(R Z774 u80 80),Z4712,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1518,Z5661,Z1518,Z1518⟩,⟨(R u49 Z2528 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3495,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u90 Z927 90),(R Z4776 u8 8),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1601,Z5713,Z1601,Z1601⟩,⟨(R u49 Z2591 49),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z176,(R Z3974 u8 8),Z176,Z176⟩,⟨(R (R Z1065 u22 22) u23 23),Z4930,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R (R Z1859 u44 44) u164 164),Z6092,(R (R Z1859 u44 44) u164 164),(R (R Z1859 u44 44) u164 164)⟩,⟨Z2771,(R Z7666 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u87 Z336 87),Z4214,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1235 87),(R Z5212 u22 22),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2049,Z6392,Z2049,Z2049⟩,Z2892⟩,⟨⟨(R (R (R Z588 u16 16) u44 44) u140 140),Z4504,(R (R (R Z588 u16 16) u44 44) u140 140),(R (R (R Z588 u16 16) u44 44) u140 140)⟩,⟨Z1421,Z5374,Z1421,Z1421⟩,⟨(R u109 Z2317 109),Z6696,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u63 (R u45 Z3119 45) 63)⟩⟩,⟨⟨⟨Z35,Z3550,Z35,Z35⟩,⟨Z986,(R (R Z4802 u8 8) u22 22),Z986,Z986⟩,⟨(R (R (R Z1650 u16 16) u64 64) u160 160),Z5758,(R (R (R Z1650 u16 16) u64 64) u160 160),(R (R (R Z1650 u16 16) u64 64) u160 160)⟩,⟨Z2646,(R (R (R Z7368 u16 16) u80 80) u94 94),Z2646,Z2646⟩⟩,⟨⟨Z193,(R Z4006 u8 8),Z193,Z193⟩,⟨Z1133,(R Z4959 u22 22),Z1133,Z1133⟩,⟨(R u45 Z1892 45),(R (R Z6172 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u63 Z2789 63),Z7748,(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z395,Z4266,Z395,Z395⟩,⟨(R Z1278 u26 26),Z5259,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2085,(R Z6460 u94 94),Z2085,Z2085⟩,Z2973⟩,⟨⟨(R u45 Z631 45),Z4553,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1449,(R Z5455 u22 22),Z1449,Z1449⟩,⟨(R u49 Z2491 49),Z6801,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3206 u94 94)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1004,(R Z4849 u8 8),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5833,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2674,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2674,Z2674⟩⟩,⟨⟨Z247,(R Z4040 u8 8),Z247,Z247⟩,⟨(R u87 Z1182 87),Z5008,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R (R Z1967 u46 46) u166 166),(R (R Z6264 u16 16) u80 80),(R (R Z1967 u46 46) u166 166),(R (R Z1967 u46 46) u166 166)⟩,⟨Z2843,(R Z7832 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u42 Z463 42),(R Z4324 u22 22),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨(R u90 Z1343 90),Z5285,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R (R (R (R u42 (R Z2178 u41 41) 42) u44 44) u46 46) u170 170),(R Z6536 u94 94),(R (R (R (R u42 (R Z2178 u41 41) 42) u44 44) u46 46) u170 170),(R (R (R (R u42 (R Z2178 u41 41) 42) u44 44) u46 46) u170 170)⟩,(R u107 Z3028 107)⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z4608,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1477,(R Z5484 u22 22),Z1477,Z1477⟩,⟨(R u113 Z2516 113),Z6995,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1027,(R Z4873 u8 8),Z1027,Z1027⟩,⟨(R u43 Z1789 43),Z6020,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2725 113),(R Z7482 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z290 78),Z4086,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u87 Z1198 87),Z5039,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1996,Z6324,Z1996,Z1996⟩,Z2872⟩,⟨⟨(R u107 Z542 107),(R Z4360 u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1385 u155 155),(R Z5324 u22 22),(R Z1385 u155 155),(R Z1385 u155 155)⟩,⟨(R u107 Z2238 107),(R Z6596 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3091⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4734 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1543 u14 14) u22 22),Z5668,(R (R Z1543 u14 14) u22 22),(R (R Z1543 u14 14) u22 22)⟩,⟨(R u49 Z2532 49),(R (R Z7314 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3501,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z958 u23 23),(R Z4782 u8 8),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u87 Z1609 87),Z5721,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2605 113),(R (R (R Z7353 u16 16) u80 80) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z180,(R Z3982 u8 8),Z180,Z180⟩,⟨(R u87 Z1072 87),(R Z4937 u22 22),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1875,Z6112,Z1875,Z1875⟩,⟨Z2775,Z7674,Z2775,Z2775⟩⟩,⟨⟨(R u87 Z343 87),Z4219,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1239,(R Z5218 u22 22),Z1239,Z1239⟩,⟨(R u48 Z2054 48),Z6408,(R u48 Z2054 48),(R u48 Z2054 48)⟩,(R (R Z2916 u41 41) u185 185)⟩,⟨⟨Z593,Z4516,Z593,Z593⟩,⟨Z1431,Z5387,Z1431,Z1431⟩,⟨(R u109 Z2323 109),(R (R Z6715 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3557,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z992,(R (R Z4806 u8 8) u22 22),Z992,Z992⟩,⟨Z1669,Z5766,Z1669,Z1669⟩,⟨Z2651,(R (R Z7372 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z200 1),(R Z4011 u8 8),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1142 u94 94),Z4991,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u109 Z1924 109),Z6188,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u63 Z2795 63),(R Z7772 u94 94),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z402,Z4276,Z402,Z402⟩,⟨(R u90 Z1283 90),Z5266,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2094,Z6470,Z2094,Z2094⟩,(R u90 Z2985 90)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4558,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1453 90),(R Z5461 u22 22),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u49 Z2500 49),Z6863,(R u49 Z2500 49),(R u49 Z2500 49)⟩,(R Z3210 u94 94)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1008,(R Z4855 u8 8),Z1008,Z1008⟩,⟨Z1743,(R (R Z5968 u16 16) u80 80),Z1743,Z1743⟩,⟨Z2678,(R (R (R Z7396 u16 16) u64 64) u80 80),Z2678,Z2678⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4054,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u87 Z1186 87),Z5013,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1980,(R (R Z6276 u16 16) u80 80),Z1980,Z1980⟩,⟨Z2850,Z7838,Z2850,Z2850⟩⟩,⟨⟨(R u90 Z488 90),(R Z4328 u22 22),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1353 90),Z5295,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R (R (R (R u43 (R Z2225 u41 41) 43) u44 44) u47 47) u171 171),Z6552,(R (R (R (R u43 (R Z2225 u41 41) 43) u44 44) u47 47) u171 171),(R (R (R (R u43 (R Z2225 u41 41) 43) u44 44) u47 47) u171 171)⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R (R Z746 u16 16) u47 47) u143 143),Z4616,(R (R (R Z746 u16 16) u47 47) u143 143),(R (R (R Z746 u16 16) u47 47) u143 143)⟩,⟨(R Z1490 u157 157),(R Z5503 u22 22),(R Z1490 u157 157),(R Z1490 u157 157)⟩,⟨(R u113 Z2520 113),(R (R Z7062 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R Z3316 u112 112)⟩⟩,⟨⟨⟨Z139,Z3854,Z139,Z139⟩,⟨Z1031,(R Z4885 u8 8),Z1031,Z1031⟩,⟨(R u107 Z1819 107),(R (R Z6040 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2742,Z7526,Z2742,Z2742⟩⟩,⟨⟨Z300,Z4106,Z300,Z300⟩,⟨Z1219,(R Z5193 u22 22),Z1219,Z1219⟩,⟨Z2015,Z6344,Z2015,Z2015⟩,Z2878⟩,⟨⟨(R u107 Z551 107),(R Z4364 u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1394,Z5354,Z1394,Z1394⟩,⟨(R u107 Z2276 107),Z6612,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3097⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4741 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1573,Z5673,Z1573,Z1573⟩,⟨(R u113 Z2552 113),(R (R Z7324 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z968 87),(R Z4789 u8 8),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1621 u127 127),Z5734,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨Z2626,(R (R Z7357 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z185,(R Z3987 u8 8),Z185,Z185⟩,⟨(R u87 Z1083 87),Z4943,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1882,Z6132,Z1882,Z1882⟩,⟨Z2780,(R Z7681 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z348,Z4228,Z348,Z348⟩,⟨Z1243,Z5248,Z1243,Z1243⟩,⟨Z2061,Z6424,Z2061,Z2061⟩,Z2946⟩,⟨⟨Z607,Z4520,Z607,Z607⟩,⟨(R u90 Z1440 90),(R Z5444 u22 22),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u109 Z2327 109),(R (R Z6774 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3601,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z996,(R Z4838 u8 8),Z996,Z996⟩,⟨(R (R Z1675 u80 80) u94 94),Z5786,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2662,(R (R Z7378 u16 16) u80 80),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z225 65),(R Z4020 u8 8),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1147 u94 94),Z4995,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1943,(R (R Z6236 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u87 Z2817 87),(R (R Z7793 u64 64) u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z406,Z4300,Z406,Z406⟩,⟨Z1292,Z5273,Z1292,Z1292⟩,⟨(R Z2100 u112 112),Z6484,(R Z2100 u112 112),(R Z2100 u112 112)⟩,Z2999⟩,⟨⟨(R u109 Z659 109),Z4576,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1457,(R Z5466 u22 22),Z1457,Z1457⟩,⟨(R u113 Z2507 113),(R (R Z6922 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R (R u63 (R Z3235 u47 47) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1019,(R Z4860 u8 8),Z1019,Z1019⟩,⟨Z1754,Z5984,Z1754,Z1754⟩,⟨(R u49 Z2682 49),Z7406,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z277,Z4074,Z277,Z277⟩,⟨(R u87 Z1190 87),Z5019,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1988,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1988,Z1988⟩,⟨Z2859,Z7844,Z2859,Z2859⟩⟩,⟨⟨(R u90 Z499 90),(R Z4332 u22 22),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5310,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2229 107),(R Z6566 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3067⟩,⟨⟨(R (R Z750 u47 47) u143 143),Z4644,(R (R Z750 u47 47) u143 143),(R (R Z750 u47 47) u143 143)⟩,⟨(R Z1514 u94 94),Z5655,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u49 Z2524 49),(R (R Z7183 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3321⟩⟩,⟨⟨⟨Z155,Z3898,Z155,Z155⟩,⟨Z1036,(R Z4901 u8 8),Z1036,Z1036⟩,⟨Z1833,Z6056,Z1833,Z1833⟩,⟨Z2755,(R Z7560 u64 64),Z2755,Z2755⟩⟩,⟨⟨Z328,Z4116,Z328,Z328⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),Z5199,(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,⟨(R (R Z2021 u47 47) u167 167),Z6360,(R (R Z2021 u47 47) u167 167),(R (R Z2021 u47 47) u167 167)⟩,Z2883⟩,⟨⟨(R u107 Z558 107),Z4476,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1409,Z5360,Z1409,Z1409⟩,⟨(R u45 Z2309 45),Z6640,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3102⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4748 u8 8),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u63 Z1579 63),Z5683,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u113 Z2556 113),(R (R Z7333 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z923 90),(R Z4773 u8 8),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u63 Z1591 63),Z5705,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u49 Z2578 49),(R (R Z7340 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z173,Z3946,Z173,Z173⟩,⟨Z1042,Z4927,Z1042,Z1042⟩,⟨Z1850,Z6072,Z1850,Z1850⟩,⟨Z2764,(R Z7626 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z333,Z4208,Z333,Z333⟩,⟨(R u87 Z1232 87),Z5206,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2046,Z6380,Z2046,Z2046⟩,Z2889⟩,⟨⟨Z573,Z4498,Z573,Z573⟩,⟨Z1418,Z5370,Z1418,Z1418⟩,⟨(R u109 Z2314 109),Z6684,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 Z3111 45)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3546,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z980 87),(R Z4796 u8 8),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1636,Z5753,Z1636,Z1636⟩,⟨Z2640,(R (R (R Z7363 u16 16) u80 80) u94 94),Z2640,Z2640⟩⟩,⟨⟨Z190,(R Z4002 u8 8),Z190,Z190⟩,⟨Z1127,(R Z4956 u22 22),Z1127,Z1127⟩,⟨Z1888,Z6152,Z1888,Z1888⟩,⟨Z2785,Z7708,Z2785,Z2785⟩⟩,⟨⟨Z386,(R Z4254 u22 22),Z386,Z386⟩,⟨Z1253,Z5255,Z1253,Z1253⟩,⟨Z2079,(R Z6448 u64 64),Z2079,Z2079⟩,(R u42 Z2960 42)⟩,⟨⟨(R Z616 u80 80),Z4543,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1446,(R Z5451 u22 22),Z1446,Z1446⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6788,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3186⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1001,(R Z4845 u8 8),Z1001,Z1001⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5812,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2671,(R (R Z7384 u16 16) u80 80),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z237 65),(R Z4036 u8 8),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1179 87),Z5003,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1962,(R (R Z6254 u16 16) u80 80),Z1962,Z1962⟩,⟨(R Z2834 u127 127),(R Z7822 u64 64),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4321 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1337 90),Z5281,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u42 Z2175 42),Z6508,(R u42 Z2175 42),(R u42 Z2175 42)⟩,(R u63 (R u43 Z3011 43) 63)⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z4594,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1468,(R Z5478 u22 22),Z1468,Z1468⟩,⟨(R u113 Z2512 113),(R Z6970 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1024,(R Z4868 u8 8),Z1024,Z1024⟩,⟨(R Z1781 u106 106),Z6008,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u113 Z2713 113),Z7448,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 Z287 78),Z4080,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u87 Z1195 87),Z5032,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1993,Z6312,Z1993,Z1993⟩,Z2868⟩,⟨⟨(R u43 Z522 43),(R Z4344 u22 22),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1365,(R Z5319 u22 22),Z1365,Z1365⟩,⟨(R u107 Z2235 107),(R Z6584 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3083⟩,⟨⟨(R Z775 u80 80),Z4714,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1523,Z5663,Z1523,Z1523⟩,⟨(R u49 Z2529 49),(R (R Z7309 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3496,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z932,(R Z4777 u8 8),Z932,Z932⟩,⟨(R u87 Z1603 87),Z5714,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2602 113),(R (R Z7345 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z177,(R Z3975 u8 8),Z177,Z177⟩,⟨(R Z1068 u23 23),Z4933,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R (R Z1862 u44 44) u164 164),Z6096,(R (R Z1862 u44 44) u164 164),(R (R Z1862 u44 44) u164 164)⟩,⟨Z2772,Z7667,Z2772,Z2772⟩⟩,⟨⟨(R u87 Z340 87),Z4216,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1236 87),(R Z5213 u22 22),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2050,Z6396,Z2050,Z2050⟩,Z2893⟩,⟨⟨(R (R Z589 u44 44) u140 140),Z4506,(R (R Z589 u44 44) u140 140),(R (R Z589 u44 44) u140 140)⟩,⟨Z1422,Z5378,Z1422,Z1422⟩,⟨(R u109 Z2319 109),(R Z6700 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u63 (R u45 Z3121 45) 63)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3551,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,(R (R Z4803 u8 8) u22 22),Z989,Z989⟩,⟨(R (R (R Z1651 u16 16) u64 64) u160 160),Z5759,(R (R (R Z1651 u16 16) u64 64) u160 160),(R (R (R Z1651 u16 16) u64 64) u160 160)⟩,⟨Z2647,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z2647,Z2647⟩⟩,⟨⟨Z194,(R Z4007 u8 8),Z194,Z194⟩,⟨Z1134,(R Z4962 u22 22),Z1134,Z1134⟩,⟨(R u45 Z1899 45),Z6176,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2790,(R Z7753 u64 64),Z2790,Z2790⟩⟩,⟨⟨Z398,Z4267,Z398,Z398⟩,⟨(R Z1279 u26 26),Z5260,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2087,Z6464,Z2087,Z2087⟩,(R u90 Z2976 90)⟩,⟨⟨(R u45 Z633 45),Z4554,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u90 Z1450 90),(R Z5456 u22 22),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u49 Z2492 49),Z6824,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3207 u94 94)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3769,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1005,(R Z4850 u8 8),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5956,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2675,(R (R Z7389 u16 16) u80 80),Z2675,Z2675⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R Z4043 u8 8),(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1183 87),Z5009,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R (R Z1968 u46 46) u166 166),(R (R Z6268 u16 16) u80 80),(R (R Z1968 u46 46) u166 166),(R (R Z1968 u46 46) u166 166)⟩,⟨Z2844,Z7833,Z2844,Z2844⟩⟩,⟨⟨(R u42 Z474 42),(R Z4325 u22 22),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨(R u90 Z1347 90),Z5288,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2222 43),Z6540,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),Z4610,(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨(R Z1487 u157 157),(R Z5486 u22 22),(R Z1487 u157 157),(R Z1487 u157 157)⟩,⟨(R u113 Z2517 113),(R Z7000 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R (R Z3313 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3843,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1028,(R Z4874 u8 8),Z1028,Z1028⟩,⟨(R u43 Z1801 43),Z6024,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2731,Z7502,Z2731,Z2731⟩⟩,⟨⟨(R u78 Z291 78),Z4088,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u87 Z1199 87),Z5051,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2006,Z6332,Z2006,Z2006⟩,Z2873⟩,⟨⟨(R u107 Z545 107),(R Z4361 u22 22),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1387,(R Z5325 u22 22),Z1387,Z1387⟩,⟨(R u107 Z2239 107),(R (R Z6600 u64 64) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3093⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4736 u8 8) u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),Z5669,(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2549 113),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z959 u23 23),(R (R Z4784 u8 8) u22 22),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1610,Z5722,Z1610,Z1610⟩,⟨(R u113 Z2614 113),(R (R Z7354 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z181,(R Z3983 u8 8),Z181,Z181⟩,⟨Z1076,Z4940,Z1076,Z1076⟩,⟨Z1876,Z6116,Z1876,Z1876⟩,⟨Z2776,Z7675,Z2776,Z2776⟩⟩,⟨⟨Z344,Z4220,Z344,Z344⟩,⟨Z1240,(R Z5219 u22 22),Z1240,Z1240⟩,⟨Z2055,Z6412,Z2055,Z2055⟩,(R u113 Z2928 113)⟩,⟨⟨Z594,Z4517,Z594,Z594⟩,⟨Z1432,Z5388,Z1432,Z1432⟩,⟨(R u109 Z2324 109),(R (R Z6769 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3582,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z993,(R (R Z4809 u8 8) u22 22),Z993,Z993⟩,⟨(R (R Z1672 u80 80) u94 94),Z5772,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2659,(R (R Z7375 u16 16) u80 80),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z206 1),(R Z4012 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1143 u94 94),Z4992,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u109 Z1925 109),(R Z6200 u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u63 Z2801 63),(R (R Z7775 u64 64) u94 94),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z403 u80 80),Z4280,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u90 Z1284 90),Z5268,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2096 u112 112),Z6472,(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4560,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u90 Z1454 90),(R Z5462 u22 22),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u49 Z2502 49),(R Z6873 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R u63 Z3229 63)⟩⟩,⟨⟨⟨Z88,Z3793,Z88,Z88⟩,⟨Z1009,(R Z4856 u8 8),Z1009,Z1009⟩,⟨(R u42 Z1745 42),Z5972,(R u42 Z1745 42),(R u42 Z1745 42)⟩,⟨Z2679,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2679,Z2679⟩⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z4055,(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1187 87),Z5014,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1981,(R (R Z6280 u16 16) u80 80),Z1981,Z1981⟩,⟨Z2852,(R Z7839 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4329 u22 22),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5296,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2226 107),Z6556,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3047 u127 127)⟩,⟨⟨(R (R (R Z747 u16 16) u47 47) u143 143),Z4624,(R (R (R Z747 u16 16) u47 47) u143 143),(R (R (R Z747 u16 16) u47 47) u143 143)⟩,⟨Z1503,(R Z5506 u22 22),Z1503,Z1503⟩,⟨(R u113 Z2521 113),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3317⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨Z1032,(R Z4886 u8 8),Z1032,Z1032⟩,⟨(R u107 Z1827 107),Z6044,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2745,(R Z7530 u64 64),Z2745,Z2745⟩⟩,⟨⟨Z315,Z4108,Z315,Z315⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),Z5196,(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,⟨(R (R Z2017 u47 47) u167 167),(R Z6348 u64 64),(R (R Z2017 u47 47) u167 167),(R (R Z2017 u47 47) u167 167)⟩,Z2879⟩,⟨⟨(R u107 Z554 107),Z4470,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1397,Z5355,Z1397,Z1397⟩,⟨(R u107 Z2277 107),Z6616,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3099⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4742 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1575,Z5676,Z1575,Z1575⟩,⟨(R u113 Z2553 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3522,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z969 87),(R Z4790 u8 8),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1625,Z5735,Z1625,Z1625⟩,⟨Z2628,(R (R Z7358 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z186,(R Z3988 u8 8),Z186,Z186⟩,⟨Z1093,Z4949,Z1093,Z1093⟩,⟨Z1884,(R Z6136 u94 94),Z1884,Z1884⟩,⟨Z2781,Z7682,Z2781,Z2781⟩⟩,⟨⟨Z380,Z4238,Z380,Z380⟩,⟨Z1244,Z5249,Z1244,Z1244⟩,⟨(R u48 Z2063 48),Z6428,(R u48 Z2063 48),(R u48 Z2063 48)⟩,Z2947⟩,⟨⟨(R Z612 u80 80),Z4524,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u90 Z1441 90),(R Z5445 u22 22),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u109 Z2328 109),(R (R Z6775 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3176⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3602,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z997,(R Z4839 u8 8),Z997,Z997⟩,⟨(R Z1676 u80 80),Z5789,(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨Z2663,(R (R Z7379 u16 16) u80 80),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z226 65),(R Z4023 u8 8),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1175 87),Z4998,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1949,(R (R Z6240 u16 16) u80 80),Z1949,Z1949⟩,⟨(R u87 Z2820 87),(R Z7802 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u1 Z414 1),Z4302,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1293,Z5274,Z1293,Z1293⟩,⟨(R Z2101 u112 112),Z6488,(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u109 Z660 109),Z4580,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1458,(R Z5469 u22 22),Z1458,Z1458⟩,⟨(R u113 Z2508 113),(R (R Z6924 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R (R (R u63 (R Z3236 u47 47) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3800,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1020,(R Z4861 u8 8),Z1020,Z1020⟩,⟨Z1770,Z5988,Z1770,Z1770⟩,⟨(R u49 Z2687 49),(R Z7410 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u78 Z281 78),Z4076,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u87 Z1191 87),Z5022,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1989,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1989,Z1989⟩,⟨(R (R Z2861 u64 64) u184 184),(R Z7845 u64 64),(R (R Z2861 u64 64) u184 184),(R (R Z2861 u64 64) u184 184)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4333 u22 22),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5315 u22 22),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2230 107),(R Z6568 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R (R Z3073 u44 44) u64 64) u188 188)⟩,⟨⟨Z767,Z4660,Z767,Z767⟩,⟨(R Z1515 u94 94),Z5656,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2525 49),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3322⟩⟩,⟨⟨⟨Z156,Z3906,Z156,Z156⟩,⟨Z1037,Z4921,Z1037,Z1037⟩,⟨Z1837,Z6060,Z1837,Z1837⟩,⟨(R Z2756 u22 22),Z7584,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u87 Z329 87),Z4192,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1228 87),Z5200,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R (R Z2022 u47 47) u167 167),Z6364,(R (R Z2022 u47 47) u167 167),(R (R Z2022 u47 47) u167 167)⟩,Z2884⟩,⟨⟨Z559,Z4480,Z559,Z559⟩,⟨Z1410,Z5361,Z1410,Z1410⟩,⟨(R u45 Z2310 45),Z6648,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3103⟩,⟨⟨(R (R Z905 u22 22) u26 26),(R Z4749 u8 8),(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u63 Z1582 63),Z5685,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 Z2557 113),(R (R (R Z7334 u16 16) u80 80) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z924 90),(R Z4774 u8 8),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1599,Z5708,Z1599,Z1599⟩,⟨(R u49 Z2579 49),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z174,Z3966,Z174,Z174⟩,⟨(R (R Z1063 u22 22) u23 23),Z4928,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1853,Z6076,Z1853,Z1853⟩,⟨Z2768,Z7647,Z2768,Z2768⟩⟩,⟨⟨(R u87 Z334 87),Z4210,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1233 87),(R Z5210 u22 22),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2047,Z6384,Z2047,Z2047⟩,Z2890⟩,⟨⟨Z579,Z4499,Z579,Z579⟩,⟨Z1419,Z5371,Z1419,Z1419⟩,⟨(R u109 Z2315 109),(R Z6688 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z981 87),(R Z4797 u8 8),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R (R (R Z1648 u16 16) u64 64) u160 160),Z5754,(R (R (R Z1648 u16 16) u64 64) u160 160),(R (R (R Z1648 u16 16) u64 64) u160 160)⟩,⟨Z2642,(R (R (R Z7364 u16 16) u80 80) u94 94),Z2642,Z2642⟩⟩,⟨⟨Z191,(R Z4003 u8 8),Z191,Z191⟩,⟨Z1128,(R Z4957 u22 22),Z1128,Z1128⟩,⟨Z1889,Z6156,Z1889,Z1889⟩,⟨Z2786,(R Z7722 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z391,(R Z4256 u22 22),Z391,Z391⟩,⟨Z1254,Z5256,Z1254,Z1254⟩,⟨Z2081,Z6452,Z2081,Z2081⟩,(R u42 Z2963 42)⟩,⟨⟨(R Z617 u80 80),Z4544,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1447,(R Z5452 u22 22),Z1447,Z1447⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6792 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3195⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1002,(R Z4846 u8 8),Z1002,Z1002⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5814,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2672,(R (R Z7385 u16 16) u80 80),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z239 65),(R Z4038 u8 8),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1180 87),Z5004,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R (R Z1964 u46 46) u166 166),(R (R Z6256 u16 16) u80 80),(R (R Z1964 u46 46) u166 166),(R (R Z1964 u46 46) u166 166)⟩,⟨Z2840,(R Z7826 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z455,(R Z4322 u22 22),Z455,Z455⟩,⟨(R u90 Z1341 90),Z5282,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R (R (R (R u42 (R Z2176 u41 41) 42) u44 44) u46 46) u170 170),Z6516,(R (R (R (R u42 (R Z2176 u41 41) 42) u44 44) u46 46) u170 170),(R (R (R (R u42 (R Z2176 u41 41) 42) u44 44) u46 46) u170 170)⟩,(R u63 (R u43 Z3016 43) 63)⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4596,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1469,(R Z5479 u22 22),Z1469,Z1469⟩,⟨(R u113 Z2513 113),Z6972,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3820,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,(R Z4869 u8 8),Z1025,Z1025⟩,⟨(R Z1782 u106 106),Z6012,(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u113 Z2714 113),(R Z7452 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z288 78),Z4082,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u87 Z1196 87),Z5033,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1994,(R Z6316 u94 94),Z1994,Z1994⟩,Z2869⟩,⟨⟨(R u43 Z525 43),(R Z4353 u22 22),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1383 u155 155),(R Z5320 u22 22),(R Z1383 u155 155),(R Z1383 u155 155)⟩,⟨(R u107 Z2236 107),(R Z6588 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3085⟩,⟨⟨Z776,Z4716,Z776,Z776⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),Z5664,(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨(R u49 Z2530 49),(R (R Z7310 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3498,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z936,(R Z4780 u8 8),Z936,Z936⟩,⟨Z1604,Z5715,Z1604,Z1604⟩,⟨(R u113 Z2603 113),(R (R Z7347 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z178,(R Z3976 u8 8),Z178,Z178⟩,⟨(R u87 Z1070 87),Z4934,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R (R Z1863 u44 44) u164 164),(R Z6100 u64 64),(R (R Z1863 u44 44) u164 164),(R (R Z1863 u44 44) u164 164)⟩,⟨Z2773,(R Z7672 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z341,Z4217,Z341,Z341⟩,⟨(R u87 Z1237 87),(R Z5214 u22 22),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u48 Z2051 48),(R Z6400 u64 64),(R u48 Z2051 48),(R u48 Z2051 48)⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R (R Z590 u16 16) u44 44) u140 140),Z4508,(R (R (R Z590 u16 16) u44 44) u140 140),(R (R (R Z590 u16 16) u44 44) u140 140)⟩,⟨Z1423,Z5379,Z1423,Z1423⟩,⟨(R u109 Z2320 109),(R Z6708 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3553,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z990,(R (R Z4804 u8 8) u22 22),Z990,Z990⟩,⟨Z1658,Z5764,Z1658,Z1658⟩,⟨Z2648,(R (R Z7370 u16 16) u80 80),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z195 1),(R Z4008 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1137,(R Z4963 u22 22),Z1137,Z1137⟩,⟨(R u45 Z1904 45),Z6180,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u63 Z2792 63),(R Z7762 u64 64),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R Z400 u80 80),Z4268,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1280,Z5264,Z1280,Z1280⟩,⟨Z2088,Z6466,Z2088,Z2088⟩,(R u90 Z2979 90)⟩,⟨⟨(R u45 Z634 45),Z4555,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u90 Z1451 90),(R Z5457 u22 22),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u49 Z2495 49),(R Z6828 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3208 u94 94)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3771,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1006,(R Z4851 u8 8),Z1006,Z1006⟩,⟨Z1731,Z5960,Z1731,Z1731⟩,⟨Z2676,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2676,Z2676⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z4044 u8 8),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u87 Z1184 87),Z5010,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R (R Z1969 u46 46) u166 166),(R (R Z6270 u16 16) u80 80),(R (R Z1969 u46 46) u166 166),(R (R Z1969 u46 46) u166 166)⟩,⟨Z2846,Z7834,Z2846,Z2846⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4326 u22 22),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1348 90),Z5289,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2223 43),Z6544,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 Z3035 107)⟩,⟨⟨Z724,Z4612,Z724,Z724⟩,⟨(R Z1488 u157 157),(R Z5490 u22 22),(R Z1488 u157 157),(R Z1488 u157 157)⟩,⟨(R u113 Z2518 113),(R Z7030 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R (R Z3314 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3845,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1029,(R Z4876 u8 8),Z1029,Z1029⟩,⟨(R u107 Z1815 107),(R Z6028 u64 64),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2734,Z7507,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z293 78),Z4092,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u87 Z1200 87),Z5052,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2009,Z6336,Z2009,Z2009⟩,Z2874⟩,⟨⟨(R u107 Z547 107),(R Z4362 u22 22),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1391,Z5352,Z1391,Z1391⟩,⟨(R u107 Z2240 107),Z6604,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3095⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4739 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),Z5670,(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2550 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z962 u23 23),(R Z4787 u8 8),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u87 Z1612 87),Z5723,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2616 113),(R (R Z7355 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z182,(R Z3984 u8 8),Z182,Z182⟩,⟨Z1078,Z4941,Z1078,Z1078⟩,⟨Z1879,Z6120,Z1879,Z1879⟩,⟨Z2777,Z7678,Z2777,Z2777⟩⟩,⟨⟨(R u87 Z345 87),Z4222,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1241,(R Z5220 u22 22),Z1241,Z1241⟩,⟨(R u48 Z2057 48),(R Z6416 u94 94),(R u48 Z2057 48),(R u48 Z2057 48)⟩,(R u113 Z2937 113)⟩,⟨⟨Z599,Z4518,Z599,Z599⟩,⟨Z1433,Z5395,Z1433,Z1433⟩,⟨(R u109 Z2325 109),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3598,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z994,(R (R Z4810 u8 8) u22 22),Z994,Z994⟩,⟨(R Z1673 u94 94),Z5783,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2660,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z213 1),(R Z4016 u8 8),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1145 u94 94),Z4993,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 Z1931 109),Z6208,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u63 Z2804 63),(R (R Z7786 u64 64) u94 94),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z404 u80 80),Z4284,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u90 Z1286 90),Z5269,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2097 u112 112),Z6476,(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4564,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u90 Z1455 90),(R Z5464 u22 22),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u49 Z2505 49),(R Z6877 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R (R u63 (R Z3232 u47 47) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1017,(R Z4857 u8 8),Z1017,Z1017⟩,⟨(R u42 Z1748 42),Z5976,(R u42 Z1748 42),(R u42 Z1748 42)⟩,⟨Z2680,Z7399,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z275 78),Z4056,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u87 Z1188 87),Z5017,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1982,(R (R Z6284 u16 16) u80 80),Z1982,Z1982⟩,⟨Z2853,(R Z7841 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u78 Z496 78),(R Z4330 u22 22),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5307,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2227 107),Z6560,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3052⟩,⟨⟨(R (R (R Z748 u16 16) u47 47) u143 143),Z4636,(R (R (R Z748 u16 16) u47 47) u143 143),(R (R (R Z748 u16 16) u47 47) u143 143)⟩,⟨Z1510,Z5653,Z1510,Z1510⟩,⟨Z2522,(R (R (R Z7179 u16 16) u80 80) u94 94),Z2522,Z2522⟩,Z3318⟩⟩,⟨⟨⟨Z149,Z3868,Z149,Z149⟩,⟨Z1033,(R Z4898 u8 8),Z1033,Z1033⟩,⟨(R u107 Z1828 107),Z6048,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2748,(R Z7534 u94 94),Z2748,Z2748⟩⟩,⟨⟨Z318,Z4112,Z318,Z318⟩,⟨(R (R Z1223 u22 22) u23 23),Z5197,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R (R Z2018 u47 47) u167 167),Z6352,(R (R Z2018 u47 47) u167 167),(R (R Z2018 u47 47) u167 167)⟩,Z2880⟩,⟨⟨(R u107 Z556 107),Z4472,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1407,Z5356,Z1407,Z1407⟩,⟨(R u107 Z2278 107),Z6620,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3100⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4744 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 Z1576 63),Z5677,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u113 Z2554 113),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,(R Z4791 u8 8),Z970,Z970⟩,⟨Z1626,Z5747,Z1626,Z1626⟩,⟨Z2634,(R (R Z7359 u16 16) u80 80),Z2634,Z2634⟩⟩,⟨⟨Z187,(R (R Z3990 u8 8) u22 22),Z187,Z187⟩,⟨Z1122,Z4950,Z1122,Z1122⟩,⟨Z1885,Z6140,Z1885,Z1885⟩,⟨Z2782,(R Z7684 u64 64),Z2782,Z2782⟩⟩,⟨⟨Z382,Z4240,Z382,Z382⟩,⟨Z1245,Z5250,Z1245,Z1245⟩,⟨(R u48 Z2066 48),Z6432,(R u48 Z2066 48),(R u48 Z2066 48)⟩,(R u42 Z2949 42)⟩,⟨⟨(R Z613 u80 80),Z4528,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u90 Z1442 90),(R Z5446 u22 22),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2363 109),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R (R (R Z3179 u46 46) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3604,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z998,(R Z4840 u8 8),Z998,Z998⟩,⟨(R (R Z1677 u80 80) u94 94),Z5794,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨Z2665,(R (R Z7380 u16 16) u80 80),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z227 65),(R Z4024 u8 8),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1176 87),Z4999,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1950,(R (R Z6244 u16 16) u80 80),Z1950,Z1950⟩,⟨(R u87 Z2823 87),(R Z7811 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R Z429 u41 41) u137 137),Z4304,(R (R Z429 u41 41) u137 137),(R (R Z429 u41 41) u137 137)⟩,⟨Z1306,Z5275,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6492 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u63 (R u43 Z3005 43) 63)⟩,⟨⟨(R u109 Z663 109),Z4582,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1464,(R Z5470 u22 22),Z1464,Z1464⟩,⟨(R u113 Z2509 113),(R (R Z6926 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R u63 (R Z3237 u47 47) 63) u191 191)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1021,(R Z4864 u8 8),Z1021,Z1021⟩,⟨(R Z1778 u106 106),Z5992,(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u49 Z2688 49),Z7424,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z282 78),Z4077,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u87 Z1192 87),Z5025,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1990,Z6296,Z1990,Z1990⟩,⟨(R (R Z2864 u64 64) u184 184),(R Z7848 u64 64),(R (R Z2864 u64 64) u184 184),(R (R Z2864 u64 64) u184 184)⟩⟩,⟨⟨Z512,(R Z4336 u22 22),Z512,Z512⟩,⟨Z1360,(R Z5316 u22 22),Z1360,Z1360⟩,⟨(R u107 Z2232 107),(R Z6576 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R (R Z3075 u44 44) u64 64) u188 188)⟩,⟨⟨(R Z772 u80 80),Z4664,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1516 u94 94),Z5659,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2526 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3323⟩⟩,⟨⟨⟨Z161,Z3910,Z161,Z161⟩,⟨Z1038,(R Z4922 u22 22),Z1038,Z1038⟩,⟨Z1841,Z6064,Z1841,Z1841⟩,⟨(R Z2757 u22 22),(R Z7601 u94 94),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z330,(R Z4194 u22 22),Z330,Z330⟩,⟨(R u87 Z1229 87),Z5201,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2032,(R Z6368 u94 94),Z2032,Z2032⟩,Z2885⟩,⟨⟨Z565,Z4484,Z565,Z565⟩,⟨Z1411,Z5363,Z1411,Z1411⟩,⟨(R u45 Z2311 45),Z6660,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3104⟩,⟨⟨(R Z906 u22 22),(R Z4768 u8 8),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1584,Z5691,Z1584,Z1584⟩,⟨(R u113 Z2558 113),(R (R Z7335 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3493,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u90 Z926 90),(R Z4775 u8 8),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u87 Z1600 87),Z5709,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2588 49),(R (R Z7343 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z175,(R Z3973 u8 8),Z175,Z175⟩,⟨(R (R Z1064 u22 22) u23 23),Z4929,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R (R Z1858 u44 44) u164 164),Z6084,(R (R Z1858 u44 44) u164 164),(R (R Z1858 u44 44) u164 164)⟩,⟨Z2769,(R Z7654 u94 94),Z2769,Z2769⟩⟩,⟨⟨Z335,Z4212,Z335,Z335⟩,⟨(R u87 Z1234 87),(R Z5211 u22 22),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2048,Z6388,Z2048,Z2048⟩,Z2891⟩,⟨⟨(R (R (R Z587 u16 16) u44 44) u140 140),Z4500,(R (R (R Z587 u16 16) u44 44) u140 140),(R (R (R Z587 u16 16) u44 44) u140 140)⟩,⟨Z1420,Z5373,Z1420,Z1420⟩,⟨(R u109 Z2316 109),Z6692,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u63 (R u45 Z3117 45) 63)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3548,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z982,(R (R Z4801 u8 8) u22 22),Z982,Z982⟩,⟨(R (R (R Z1649 u16 16) u64 64) u160 160),Z5757,(R (R (R Z1649 u16 16) u64 64) u160 160),(R (R (R Z1649 u16 16) u64 64) u160 160)⟩,⟨Z2645,(R (R (R Z7365 u16 16) u80 80) u94 94),Z2645,Z2645⟩⟩,⟨⟨Z192,(R Z4004 u8 8),Z192,Z192⟩,⟨Z1131,(R Z4958 u22 22),Z1131,Z1131⟩,⟨Z1890,Z6160,Z1890,Z1890⟩,⟨Z2787,(R (R Z7740 u64 64) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z392,Z4265,Z392,Z392⟩,⟨(R Z1275 u26 26),Z5258,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2082,Z6456,Z2082,Z2082⟩,(R Z2968 u26 26)⟩,⟨⟨Z618,Z4548,Z618,Z618⟩,⟨Z1448,(R Z5454 u22 22),Z1448,Z1448⟩,⟨(R u49 Z2490 49),Z6794,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1003,(R Z4847 u8 8),Z1003,Z1003⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5821,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2673,(R (R Z7386 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z244,(R Z4039 u8 8),Z244,Z244⟩,⟨(R u87 Z1181 87),Z5005,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R (R Z1965 u46 46) u166 166),(R (R (R Z6260 u16 16) u80 80) u94 94),(R (R Z1965 u46 46) u166 166),(R (R Z1965 u46 46) u166 166)⟩,⟨Z2841,(R Z7829 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z459,(R Z4323 u22 22),Z459,Z459⟩,⟨(R u90 Z1342 90),Z5283,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R (R (R (R u42 (R Z2177 u41 41) 42) u44 44) u46 46) u170 170),Z6524,(R (R (R (R u42 (R Z2177 u41 41) 42) u44 44) u46 46) u170 170),(R (R (R (R u42 (R Z2177 u41 41) 42) u44 44) u46 46) u170 170)⟩,(R u63 (R u43 Z3018 43) 63)⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),Z4606,(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨Z1471,(R Z5481 u22 22),Z1471,Z1471⟩,⟨(R u113 Z2514 113),(R Z6981 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R (R Z3311 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1026,(R Z4872 u8 8),Z1026,Z1026⟩,⟨Z1784,Z6016,Z1784,Z1784⟩,⟨(R u113 Z2720 113),Z7468,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z289,Z4084,Z289,Z289⟩,⟨(R u87 Z1197 87),Z5034,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1995,Z6320,Z1995,Z1995⟩,Z2871⟩,⟨⟨(R u43 Z531 43),(R Z4356 u22 22),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1384 u155 155),(R Z5323 u22 22),(R Z1384 u155 155),(R Z1384 u155 155)⟩,⟨(R u107 Z2237 107),(R Z6592 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3089⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4724,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1541 u22 22) u26 26),Z5665,(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨(R u49 Z2531 49),(R (R Z7312 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z957 u23 23),(R Z4781 u8 8),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u87 Z1606 87),Z5718,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2604 113),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z179,(R Z3981 u8 8),Z179,Z179⟩,⟨(R u87 Z1071 87),Z4935,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1873,(R (R Z6108 u16 16) u80 80),Z1873,Z1873⟩,⟨Z2774,Z7673,Z2774,Z2774⟩⟩,⟨⟨(R u87 Z342 87),Z4218,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1238,(R Z5215 u22 22),Z1238,Z1238⟩,⟨Z2052,Z6404,Z2052,Z2052⟩,(R u49 Z2902 49)⟩,⟨⟨(R (R (R Z591 u16 16) u44 44) u140 140),Z4514,(R (R (R Z591 u16 16) u44 44) u140 140),(R (R (R Z591 u16 16) u44 44) u140 140)⟩,⟨Z1430,Z5380,Z1430,Z1430⟩,⟨(R u109 Z2321 109),(R Z6712 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3555,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z991,(R (R Z4805 u8 8) u22 22),Z991,Z991⟩,⟨Z1660,Z5765,Z1660,Z1660⟩,⟨Z2650,(R (R Z7371 u16 16) u80 80),Z2650,Z2650⟩⟩,⟨⟨(R u1 Z199 1),(R Z4010 u8 8),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1140,(R Z4964 u22 22),Z1140,Z1140⟩,⟨(R u109 Z1918 109),Z6184,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2793,(R Z7768 u64 64),Z2793,Z2793⟩⟩,⟨⟨(R Z401 u80 80),Z4272,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u90 Z1281 90),Z5265,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2091,Z6468,Z2091,Z2091⟩,Z2983⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4556,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1452 90),(R Z5460 u22 22),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u49 Z2497 49),(R (R Z6855 u64 64) u94 94),(R u49 Z2497 49),(R u49 Z2497 49)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1007,(R Z4852 u8 8),Z1007,Z1007⟩,⟨(R u42 Z1742 42),Z5964,(R u42 Z1742 42),(R u42 Z1742 42)⟩,⟨Z2677,(R (R Z7392 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z4053,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R u87 Z1185 87),Z5012,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1979,(R (R Z6272 u16 16) u80 80),Z1979,Z1979⟩,⟨Z2847,Z7837,Z2847,Z2847⟩⟩,⟨⟨(R u78 Z486 78),(R Z4327 u22 22),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 Z1349 90),Z5290,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2224 43),Z6546,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3041 107)⟩,⟨⟨Z738,Z4614,Z738,Z738⟩,⟨(R Z1489 u157 157),(R Z5492 u22 22),(R Z1489 u157 157),(R Z1489 u157 157)⟩,⟨(R u113 Z2519 113),(R (R Z7058 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3847,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1030,(R Z4879 u8 8),Z1030,Z1030⟩,⟨(R u107 Z1818 107),Z6032,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2737,(R Z7511 u64 64),Z2737,Z2737⟩⟩,⟨⟨Z296,Z4096,Z296,Z296⟩,⟨Z1201,Z5054,Z1201,Z1201⟩,⟨Z2012,Z6340,Z2012,Z2012⟩,Z2877⟩,⟨⟨(R u107 Z548 107),(R Z4363 u22 22),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1392,Z5353,Z1392,Z1392⟩,⟨(R u107 Z2241 107),Z6608,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3096⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4740 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1572,Z5672,Z1572,Z1572⟩,⟨(R u113 Z2551 113),(R (R Z7322 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z967 87),(R Z4788 u8 8),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u87 Z1615 87),Z5729,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2617 113),(R (R Z7356 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z184,(R Z3986 u8 8),Z184,Z184⟩,⟨(R u87 Z1082 87),Z4942,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1881,Z6124,Z1881,Z1881⟩,⟨Z2778,Z7679,Z2778,Z2778⟩⟩,⟨⟨(R u87 Z346 87),Z4224,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1242,Z5247,Z1242,Z1242⟩,⟨(R u48 Z2060 48),Z6420,(R u48 Z2060 48),(R u48 Z2060 48)⟩,Z2942⟩,⟨⟨Z605,Z4519,Z605,Z605⟩,⟨(R Z1435 u26 26),(R Z5443 u22 22),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u109 Z2326 109),(R (R Z6773 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3153 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3599,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z995,(R (R Z4811 u8 8) u22 22),Z995,Z995⟩,⟨(R (R Z1674 u80 80) u94 94),Z5784,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨Z2661,(R (R Z7377 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z221 65),(R Z4019 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1146 u94 94),Z4994,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1939,Z6216,Z1939,Z1939⟩,⟨(R Z2810 u23 23),(R (R Z7790 u64 64) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z405 u80 80),Z4288,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u90 Z1287 90),Z5270,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2099 u112 112),Z6480,(R Z2099 u112 112),(R Z2099 u112 112)⟩,(R Z2993 u106 106)⟩,⟨⟨(R u109 Z657 109),Z4574,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1456,(R Z5465 u22 22),Z1456,Z1456⟩,⟨(R u113 Z2506 113),(R Z6880 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R (R u63 (R Z3234 u47 47) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3795,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1018,(R Z4859 u8 8),Z1018,Z1018⟩,⟨(R u42 Z1749 42),Z5980,(R u42 Z1749 42),(R u42 Z1749 42)⟩,⟨Z2681,Z7401,Z2681,Z2681⟩⟩,⟨⟨Z276,(R Z4064 u22 22),Z276,Z276⟩,⟨(R u87 Z1189 87),Z5018,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1985,(R (R Z6288 u16 16) u80 80),Z1985,Z1985⟩,⟨Z2856,Z7843,Z2856,Z2856⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4331 u22 22),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5308,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2228 107),Z6564,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3056⟩,⟨⟨(R (R (R Z749 u16 16) u47 47) u143 143),Z4640,(R (R (R Z749 u16 16) u47 47) u143 143),(R (R (R Z749 u16 16) u47 47) u143 143)⟩,⟨(R Z1513 u94 94),Z5654,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2523 49),(R (R Z7182 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3319⟩⟩,⟨⟨⟨Z150,(R Z3895 u8 8),Z150,Z150⟩,⟨Z1035,(R Z4899 u8 8),Z1035,Z1035⟩,⟨(R u107 Z1830 107),Z6052,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2751,Z7546,Z2751,Z2751⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4114,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),Z5198,(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨(R (R Z2020 u47 47) u167 167),Z6356,(R (R Z2020 u47 47) u167 167),(R (R Z2020 u47 47) u167 167)⟩,Z2881⟩,⟨⟨(R u107 Z557 107),Z4474,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1408,Z5359,Z1408,Z1408⟩,⟨(R (R Z2294 u106 106) u112 112),Z6624,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,Z3101⟩,⟨⟨Z883,(R Z4747 u8 8),Z883,Z883⟩,⟨Z1578,Z5678,Z1578,Z1578⟩,⟨(R u113 Z2555 113),(R (R Z7332 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3525,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z971,(R Z4792 u8 8),Z971,Z971⟩,⟨Z1627,Z5748,Z1627,Z1627⟩,⟨Z2636,(R (R (R Z7361 u16 16) u64 64) u80 80),Z2636,Z2636⟩⟩,⟨⟨Z188,(R (R Z3992 u8 8) u22 22),Z188,Z188⟩,⟨Z1124,(R Z4954 u22 22),Z1124,Z1124⟩,⟨Z1886,Z6144,Z1886,Z1886⟩,⟨Z2783,(R Z7687 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z383,Z4244,Z383,Z383⟩,⟨Z1246,Z5251,Z1246,Z1246⟩,⟨Z2076,Z6436,Z2076,Z2076⟩,(R u42 Z2952 42)⟩,⟨⟨(R Z614 u80 80),Z4540,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u90 Z1443 90),(R Z5447 u22 22),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6779,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R (R (R Z3181 u46 46) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z999,(R Z4841 u8 8),Z999,Z999⟩,⟨Z1678,Z5799,Z1678,Z1678⟩,⟨Z2667,(R (R (R Z7382 u16 16) u64 64) u80 80),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z231 65),(R Z4034 u8 8),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1177 87),Z5000,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1955,(R (R Z6248 u16 16) u80 80),Z1955,Z1955⟩,⟨(R u87 Z2829 87),(R Z7814 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u65 Z434 65),Z4306,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1335 90),Z5277,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6496,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u109 Z664 109),Z4584,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1466,(R Z5471 u22 22),Z1466,Z1466⟩,⟨(R u113 Z2510 113),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3301⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3811,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1022,(R Z4865 u8 8),Z1022,Z1022⟩,⟨(R Z1779 u106 106),(R Z5996 u94 94),(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨(R u49 Z2694 49),Z7429,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z284 78),Z4078,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u87 Z1193 87),Z5026,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1991,Z6304,Z1991,Z1991⟩,⟨(R (R Z2866 u64 64) u184 184),(R Z7851 u64 64),(R (R Z2866 u64 64) u184 184),(R (R Z2866 u64 64) u184 184)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4337 u22 22),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1361,(R Z5317 u22 22),Z1361,Z1361⟩,⟨(R u107 Z2233 107),(R Z6578 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R (R Z3077 u44 44) u64 64) u188 188)⟩,⟨⟨(R Z773 u80 80),Z4668,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1517 u94 94),Z5660,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2527 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3325⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3926,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1040,Z4925,Z1040,Z1040⟩,⟨Z1847,(R Z6068 u94 94),Z1847,Z1847⟩,⟨(R Z2759 u22 22),Z7608,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z331,(R Z4196 u22 22),Z331,Z331⟩,⟨(R u87 Z1230 87),Z5204,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2043,Z6372,Z2043,Z2043⟩,Z2886⟩,⟨⟨Z567,Z4488,Z567,Z567⟩,⟨Z1412,Z5364,Z1412,Z1412⟩,⟨(R (R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47) u173 173),Z6676,(R (R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47) u173 173),(R (R (R (R u45 (R Z2312 u41 41) 45) u46 46) u47 47) u173 173)⟩,Z3105⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z4769 u8 8) u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u63 Z1585 63),Z5702,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨Z2575,(R (R Z7337 u16 16) u80 80),Z2575,Z2575⟩,Z3415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28513 ok28513)
