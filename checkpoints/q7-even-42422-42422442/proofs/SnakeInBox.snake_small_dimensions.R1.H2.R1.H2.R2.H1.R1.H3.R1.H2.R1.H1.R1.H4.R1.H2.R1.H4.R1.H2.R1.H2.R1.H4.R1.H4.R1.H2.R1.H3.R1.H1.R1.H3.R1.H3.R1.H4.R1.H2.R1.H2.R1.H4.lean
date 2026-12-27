import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s35032 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 12416491657) (lf 918839882200645660) (lf 12416491657) (lf 12416491657)) (node (lf 100344827939109294114947084) (lf 5460866824533992112136) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584161865) (lf 9002839860469435924516) (lf 7584161865) (lf 7584161865))) (node (node (lf 1187977) (lf 105557411520540) (lf 1187977) (lf 1187977)) (node (lf 3825639475) (lf 7379535397975390371892) (lf 3825639475) (lf 3825639475)) (node (lf 114912858316945) (lf 639588116121894924) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129722695761) (lf 1098982770468175920) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44533509398543) (lf 900827140743299136) (lf 44533509398543) (lf 44533509398543)) (node (lf 532539) (lf 9371954901322555981888) (lf 532539) (lf 532539)) (node (lf 1777753) (lf 9002839847275296391180) (lf 1777753) (lf 1777753)) (lf 17249034485)) (node (node (lf 972878685320413320) (lf 8855148803294062952464) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 117111478853765) (lf 122606956314666) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348688) (lf 90170691289124) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440925))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 401451) (lf 1144026463994478620) (lf 401451) (lf 401451)) (node (lf 130305886822541) (lf 7674512142180183867400) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726059) (lf 1044926379994775590) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 139648916504604) (lf 1155085) (lf 1155085)) (node (lf 134702591025331) (lf 8265069185507607035956) (lf 134702591025331) (lf 134702591025331)) (node (lf 132506252353681) (lf 882793497290637324) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419314385) (lf 1099008059235991600) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 114909770817673) (lf 1080969471201927232) (lf 114909770817673) (lf 114909770817673)) (node (lf 69823350956063) (lf 8855392030659290234956) (lf 69823350956063) (lf 69823350956063)) (node (lf 761883) (lf 1153049057351761932) (lf 761883) (lf 761883)) (lf 1720444884026638398)) (node (node (lf 1302559) (lf 7822284257551779889168) (lf 1302559) (lf 1302559)) (node (lf 13490512007) (lf 1004407181514620964) (lf 13490512007) (lf 13490512007)) (node (lf 1876163) (lf 936842191719497770) (lf 1876163) (lf 1876163)) (lf 3424567))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 11476983951) (lf 7822230222052832739358) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644900102929432590) (lf 7674593206973476683784) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057823949) (lf 7010591503803715354666) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 17043571204107) (lf 1008913529518686238) (lf 17043571204107) (lf 17043571204107)) (node (lf 4228325399) (lf 8265042167208377647162) (lf 4228325399) (lf 4228325399)) (node (lf 64327135043605) (lf 6272640659568023879692) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852564565) (lf 8781695118660283990078) (lf 7852564565) (lf 7852564565))) (node (node (lf 46732801187861) (lf 1080976073842098252) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581121) (lf 950340894631034892) (lf 1581121) (lf 1581121)) (node (lf 1728715) (lf 8707628892800135020558) (lf 1728715) (lf 1728715)) (lf 17248952545)) (node (node (lf 10805829777) (lf 9371900831738748370960) (lf 10805829777) (lf 10805829777)) (node (lf 99135164195684672269221896) (lf 1062965521945559082) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564549) (lf 855785095008075832) (lf 7852564549) (lf 7852564549)) (lf 3342663))) (node (node (node (lf 9740205138888510980100) (lf 864780748316999696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7583703057) (lf 8265006123018195828766) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192783) (lf 7674674271766769500168) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114734831) (lf 1153051258388316202) (lf 17114734831) (lf 17114734831))) (node (node (lf 113810124972175) (lf 864793393975787578) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228341803) (lf 8265042170506912530496) (lf 4228341803) (lf 4228341803)) (node (lf 12617996333166321254422) (lf 828739301008605196) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 206715166064696)) (node (node (lf 1302679) (lf 810727101253779472) (lf 1302679) (lf 1302679)) (node (lf 614467) (lf 1044951121422778380) (lf 614467) (lf 614467)) (node (lf 1843421) (lf 765693303735009300) (lf 1843421) (lf 1843421)) (lf 3211529)) (node (node (lf 1400995) (lf 900818886352863260) (lf 1400995) (lf 1400995)) (node (lf 7181279307) (lf 129757338239024) (lf 7181279307) (lf 7181279307)) (node (lf 6912794663) (lf 8560054952304818077732) (lf 6912794663) (lf 6912794663)) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3228003) (lf 1204357) (lf 1204357)) (node (lf 101166211170440) (lf 1080969471201902620) (lf 101166211170440) (lf 101166211170440)) (node (lf 130306155323595) (lf 630578717843881992) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638257865) (lf 8560172045895129923620) (lf 15638257865) (lf 15638257865))) (node (node (lf 1006739467) (lf 109955994902556) (lf 1006739467) (lf 1006739467)) (node (lf 3557187605) (lf 7379562419573154644020) (lf 3557187605) (lf 3557187605)) (node (lf 132506252353743) (lf 6272559594774731063308) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992464) (lf 1062957271447273520) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 44533509398537) (lf 927847087293972544) (lf 44533509398537) (lf 44533509398537)) (node (lf 483357) (lf 8265060189303468556360) (lf 483357) (lf 483357)) (node (lf 6510288969) (lf 1153025967607234572) (lf 6510288969) (lf 6510288969)) (lf 17248985309)) (node (node (lf 1946378251) (lf 7527082309176361648144) (lf 1946378251) (lf 1946378251)) (node (lf 8412634141899923931268) (lf 101165807853624) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 141302345441489) (lf 1044925284241702948) (lf 141302345441489) (lf 141302345441489)) (lf 3473695))) (node (node (node (lf 4630683653) (lf 3195253) (lf 4630683653) (lf 4630683653)) (node (lf 401445) (lf 1144027563506122780) (lf 401445) (lf 401445)) (node (lf 8707854109071898132620) (lf 87970057420808) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846250155) (lf 1153049059096592422) (lf 16846250155) (lf 16846250155))) (node (node (lf 5167521805) (lf 878300893987373086) (lf 5167521805) (lf 5167521805)) (node (lf 101716973625493) (lf 8855446060660679245876) (lf 101716973625493) (lf 101716973625493)) (node (lf 8855446076609906966672) (lf 140748226920460) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1153054011731804368) (lf 9002839868166017318962) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 936836693155233932) (lf 1144019866924638272) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 8523341855) (lf 9371900865823608832078) (lf 8523341855) (lf 8523341855)) (node (lf 1007691) (lf 1153052355886694412) (lf 1007691) (lf 1007691)) (lf 141304358953151)) (node (node (lf 10551960982613777399822) (lf 7527172381168909221904) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8486430125394151096454) (lf 140751649669156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 140748898172970) (lf 1892547) (lf 1892547)) (lf 3350935))) (node (node (node (lf 2617368583) (lf 3383707) (lf 2617368583) (lf 2617368583)) (node (lf 16040419471) (lf 7084387480700872769566) (lf 16040419471) (lf 16040419471)) (node (lf 8191291231262545068174) (lf 7674611221371986198536) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 9002866885365735079978) (lf 1957999) (lf 1957999))) (node (node (lf 43432789794827) (lf 1080971123556745246) (lf 43432789794827) (lf 43432789794827)) (node (lf 1396149972701069334) (lf 7822347331036307374138) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 134704738771141) (lf 765688905688498188) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662549) (lf 8560226106682844512324) (lf 16443662549) (lf 16443662549))) (node (node (lf 14295408787) (lf 1008919579315667022) (lf 14295408787) (lf 14295408787)) (node (lf 1441187619047669808) (lf 950349690724188172) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1663131) (lf 1062927584633159694) (lf 1663131) (lf 1663131)) (lf 1157564758318907584)) (node (node (lf 123705863954577) (lf 810734797835190300) (lf 123705863954577) (lf 123705863954577)) (node (lf 128107132035269) (lf 116010825220144) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241445) (lf 140749837697080) (lf 15638241445) (lf 15638241445)) (lf 3457353))) (node (node (node (lf 9731907719) (lf 927848735286345744) (lf 9731907719) (lf 9731907719)) (node (lf 3959857203) (lf 7822338308443889827870) (lf 3959857203) (lf 3959857203)) (node (lf 62127843418185) (lf 1153025967338799112) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773452495) (lf 1062947375842476080) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13892706443) (lf 918841538850160698) (lf 13892706443) (lf 13892706443)) (node (lf 138001528610995) (lf 7822338327135587500096) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023641) (lf 1044912086343614476) (lf 2023641) (lf 2023641)) (lf 8523833451)) (node (node (lf 12416458903) (lf 918813493921284112) (lf 12416458903) (lf 12416458903)) (node (lf 1613893) (lf 1099000914021089292) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 936830091722620948) (lf 794719) (lf 794719)) (lf 3195149)) (node (node (lf 1026919682161262724) (lf 1008905279020367900) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13893214411) (lf 17181597744) (lf 13893214411) (lf 13893214411)) (node (lf 15638257831) (lf 828752495148138532) (lf 15638257831) (lf 15638257831)) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 127555698213000) (lf 954873077803057180) (lf 127555698213000) (lf 127555698213000)) (node (lf 130305886871693) (lf 8559919828922833928200) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175145161) (lf 8707800041680603316260) (lf 16175145161) (lf 16175145161))) (node (node (lf 11476770955) (lf 112163272884252) (lf 11476770955) (lf 11476770955)) (node (lf 3825639445) (lf 8265006135112823734324) (lf 3825639445) (lf 3825639445)) (node (lf 132505178579145) (lf 7674512144379207122956) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107241) (lf 1071971067906097200) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79724190736521) (lf 954868679756505152) (lf 79724190736521) (lf 79724190736521)) (node (lf 434205) (lf 8855365006862502707272) (lf 434205) (lf 434205)) (node (lf 14564368585) (lf 1153029266142167052) (lf 14564368585) (lf 14564368585)) (lf 140754267570412)) (node (node (lf 10671579283) (lf 7084387473004291375120) (lf 10671579283) (lf 10671579283)) (node (lf 5302198343) (lf 129757338665068) (lf 5302198343) (lf 5302198343)) (node (lf 9445746397716005191888) (lf 765703206855852070) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3211559))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 892977) (lf 1080987063388209180) (lf 892977) (lf 892977)) (node (lf 61028331806791) (lf 140748226887688) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129722712141) (lf 882798990016774186) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 112709673787525) (lf 878304192522305566) (lf 112709673787525) (lf 112709673787525)) (node (lf 1098979476296319140) (lf 7527136375461634375738) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 942163) (lf 7010501415318493364236) (lf 942163) (lf 942163)) (node (lf 16577896691) (lf 7674701319752812838968) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 954873085252239432) (lf 10403094675) (lf 10403094675)) (node (lf 12953575583) (lf 8855446078252865290324) (lf 12953575583) (lf 12953575583)) (node (lf 1827037) (lf 855771899660582926) (lf 1827037) (lf 1827037)) (lf 9445881521099197104318)) (node (node (lf 105014166282395) (lf 7600977371862391160848) (lf 105014166282395) (lf 105014166282395)) (node (lf 57729796874311) (lf 1062965521677123622) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925283) (lf 107762877497392) (lf 1925283) (lf 1925283)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (node (lf 16040583311) (lf 7822257243650597011486) (lf 16040583311) (lf 16040583311)) (node (lf 1712209) (lf 855758700152225800) (lf 1712209) (lf 1712209)) (node (lf 69826438324303) (lf 1153029268155433002) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9961593097067773902854) (lf 878307492533633076) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 532537) (lf 8855392020763685584954) (lf 532537) (lf 532537)) (node (lf 9003002018649834406036) (lf 7231889365801174908940) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443416757) (lf 1153052359644790852) (lf 16443416757) (lf 16443416757))) (node (node (lf 14295670933) (lf 1008922877850550356) (lf 14295670933) (lf 14295670933)) (node (lf 106115624272032) (lf 1004396184787566604) (lf 106115624272032) (lf 106115624272032)) (node (lf 6510321749) (lf 8560226076996030562318) (lf 6510321749) (lf 6510321749)) (lf 3227907)) (node (node (lf 15101075617) (lf 918821190502694940) (lf 15101075617) (lf 15101075617)) (node (lf 8560262142083443769540) (lf 116011630624816) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443547845) (lf 1044949473497514064) (lf 16443547845) (lf 16443547845)) (lf 3457357))) (node (node (node (lf 13490004103) (lf 1080971122617221136) (lf 13490004103) (lf 13490004103)) (node (lf 133603213615283) (lf 8855364983772758523934) (lf 133603213615283) (lf 133603213615283)) (node (lf 62127843418129) (lf 8560226073697495678984) (lf 62127843418129) (lf 62127843418129)) (node (lf 9372026984762366017742) (lf 936849882931986480) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13892837519) (lf 1008913531397734458) (lf 13892837519) (lf 13892837519)) (node (lf 138001260109995) (lf 7822347334334842257472) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728663) (lf 140746883989516) (lf 1728663) (lf 1728663)) (lf 2056435)) (node (node (lf 12416360585) (lf 1080943082922541072) (lf 12416360585) (lf 12416360585)) (node (lf 46734412128261) (lf 1004403881503293454) (lf 46734412128261) (lf 46734412128261)) (node (lf 1843423) (lf 6789203541226405904404) (lf 1843423) (lf 1843423)) (lf 3293455)) (node (node (lf 1892519) (lf 900822184887795740) (lf 1892519) (lf 1892519)) (node (lf 13893197963) (lf 1004417078461595704) (lf 13893197963) (lf 13893197963)) (node (lf 16577781927) (lf 1044925280483147812) (lf 16577781927) (lf 16577781927)) (lf 3359067)))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 15772115115) (lf 927853678659469340) (lf 15772115115) (lf 15772115115)) (node (lf 121510062301325) (lf 639585917098639368) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449960523) (lf 1153049058962374692) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624270987) (lf 123156241842204) (lf 13624270987) (lf 13624270987)) (node (lf 7852171301) (lf 8265042163909842763828) (lf 7852171301) (lf 7852171301)) (node (lf 132505178579089) (lf 738678309214519308) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363537) (lf 1071984262045827120) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 114909770817679) (lf 1008911876090257472) (lf 114909770817679) (lf 114909770817679)) (node (lf 35738356244511) (lf 7822347340931912024140) (lf 35738356244511) (lf 35738356244511)) (node (lf 1777865) (lf 9002947933666353479692) (lf 1777865) (lf 1777865)) (lf 140753864851676)) (node (node (lf 12550627467) (lf 9371783738148436525072) (lf 12550627467) (lf 12550627467)) (node (lf 5302181895) (lf 950352990869733412) (lf 5302181895) (lf 5302181895)) (node (lf 106994141370981130044981282) (lf 93469226172458) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178801))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (node (lf 7315169293) (lf 7084360459103108497438) (lf 7315169293) (lf 7315169293)) (node (lf 61028197523471) (lf 7674584199774221926408) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175177963) (lf 1071950177184907306) (lf 16175177963) (lf 16175177963))) (node (node (lf 112159850864778) (lf 918841536971112478) (lf 112159850864778) (lf 112159850864778)) (node (lf 4228325427) (lf 8855301948771138011194) (lf 4228325427) (lf 4228325427)) (node (lf 1990867) (lf 8707601870102859120652) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 1153029269497610302) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 927853686511222860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325179) (lf 950336496316022792) (lf 17114325179) (lf 17114325179)) (node (lf 1810587) (lf 6272631653468280750094) (lf 1810587) (lf 1810587)) (lf 17249067233)) (node (node (lf 8191210140627843104918) (lf 7822347307946563190800) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120437257) (lf 950360687853895722) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 130852622024752) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260741))) (node (node (node (lf 1122313) (lf 107212047613968) (lf 1122313) (lf 1122313)) (node (lf 130854635782286) (lf 7379562407478526738462) (lf 130854635782286) (lf 130854635782286)) (node (lf 44535523155985) (lf 1062924286098276360) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194347) (lf 8707908131370195288106) (lf 16175194347) (lf 16175194347))) (node (node (lf 87420906365063) (lf 1008913530995081268) (lf 87420906365063) (lf 87420906365063)) (node (lf 1515701) (lf 9372026955618059157562) (lf 1515701) (lf 1515701)) (node (lf 729111) (lf 8781415867995595816972) (lf 729111) (lf 729111)) (node (lf 139654554599654) (lf 8781713142954398154832) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 188435) (lf 1080987068958376032) (lf 188435) (lf 188435)) (node (lf 140750441873568) (lf 950360685840629772) (lf 140750441873568) (lf 140750441873568)) (node (lf 6241820701) (lf 6567779561946705330196) (lf 6241820701) (lf 6241820701)) (lf 3318163)) (node (node (lf 319523) (lf 1080950779503951900) (lf 319523) (lf 319523)) (node (lf 8560262142083443769480) (lf 127557509644336) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274567) (lf 140753461575790) (lf 7047274567) (lf 7047274567)) (lf 3440975))) (node (node (node (lf 110510650499205) (lf 98966985670684) (lf 110510650499205) (lf 110510650499205)) (node (lf 1089970077883973778) (lf 8855446048566051340318) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 62128917192721) (lf 1153052355618258952) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946225) (lf 936853181466918960) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 26939175854093) (lf 1144021520219095098) (lf 26939175854093) (lf 26939175854093)) (node (lf 1126004372998013082) (lf 8265096213702441074752) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2023623) (lf 7010591487311040937996) (lf 2023623) (lf 2023623)) (lf 17114816747)) (node (node (lf 972865490509791368) (lf 7084261372214724771856) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 117111747322053) (lf 122605479002132) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 7674701299961603538964) (lf 1843297) (lf 1843297)) (lf 3277077)) (node (node (lf 11208532105) (lf 1008908577555300380) (lf 11208532105) (lf 11208532105)) (node (lf 51132458639373) (lf 1062972120357503038) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584161895) (lf 140748494602276) (lf 7584161895) (lf 7584161895)) (lf 3408225))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637880997) (lf 927847081589604380) (lf 15637880997) (lf 15637880997)) (node (lf 100344827939107644646129676) (lf 720652915320127496) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13282160193960349040712) (lf 8707718976887310499876) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13490069641) (lf 105564055535644) (lf 13490069641) (lf 13490069641)) (node (lf 31339638579221) (lf 7822257255745224917044) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085573321) (lf 6789041407241773760524) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129722695729) (lf 140750239547440) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 26939175837705) (lf 918839882200645667) (lf 26939175837705) (lf 26939175837705)) (node (lf 4362559517) (lf 9372026958916594040896) (lf 4362559517) (lf 4362559517)) (node (lf 6510288981) (lf 1153022669072302092) (lf 6510288981) (lf 6510288981)) (lf 17249034477)) (node (node (lf 1269787) (lf 9371657637358869921808) (lf 1269787) (lf 1269787)) (node (lf 117111747289221) (lf 14161281072) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457315920) (lf 801730904363253796) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359007))) (node (node (node (lf 872488965) (lf 3506545) (lf 872488965) (lf 872488965)) (node (lf 352293) (lf 954876376337989660) (lf 352293) (lf 352293)) (node (lf 130306960629901) (lf 1153002877594271752) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846282987) (lf 1062940778772693030) (lf 16846282987) (lf 16846282987))) (node (node (lf 15944059559941) (lf 139646432993308) (lf 15944059559941) (lf 15944059559941)) (node (lf 99517816152213) (lf 9371873829932193398836) (lf 99517816152213) (lf 99517816152213)) (node (lf 8855446076609906966728) (lf 936836692819181580) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1153054011731837160) (lf 140753326932016) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 720655664502898824) (lf 1080971125838446656) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 4228341791) (lf 9371900864724097204300) (lf 4228341791) (lf 4228341791)) (node (lf 680011) (lf 8781713105571002810380) (lf 680011) (lf 680011)) (lf 14093884496544365527102)) (node (node (lf 34636696838159) (lf 8265006115321614434320) (lf 34636696838159) (lf 34636696838159)) (node (lf 15503843527) (lf 1004417077119418404) (lf 15503843527) (lf 15503843527)) (node (lf 1876131) (lf 1044928582776586282) (lf 1876131) (lf 1876131)) (lf 3506487))) (node (node (node (lf 1006706695) (lf 3244411) (lf 1006706695) (lf 1006706695)) (node (lf 16040419495) (lf 8264952079822667284510) (lf 16040419495) (lf 16040419495)) (node (lf 100949364644899552838074382) (lf 1153012773199069192) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177933) (lf 8707691958588081111082) (lf 16175177933) (lf 16175177933))) (node (node (lf 43431850270731) (lf 1080950779503992862) (lf 43431850270731) (lf 43431850270731)) (node (lf 1396149973103820822) (lf 8855337977568157040698) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 102762974726248130400632900) (lf 747674507178983436) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852564533) (lf 8781713133058793504830) (lf 7852564533) (lf 7852564533))) (node (node (lf 10182981059645083369476) (lf 1144026463994478627) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362592313) (lf 1004384090159480844) (lf 4362592313) (lf 4362592313)) (node (lf 2056403) (lf 828740400520232974) (lf 2056403) (lf 2056403)) (lf 17248952513)) (node (node (lf 12953329823) (lf 8855446040869469945872) (lf 12953329823) (lf 12953329823)) (node (lf 99135754527527676485877768) (lf 1098994318964588586) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906709733) (lf 882806692772347960) (lf 15906709733) (lf 15906709733)) (lf 3375433))) (node (node (node (lf 1188989884648439812) (lf 878307490117713936) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 62126769446929) (lf 8855301933377975222302) (lf 62126769446929) (lf 62126769446929)) (node (lf 53331750412305) (lf 7231979435594699227144) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194319) (lf 828760191729549360) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892722831) (lf 864793387533336634) (lf 13892722831) (lf 13892722831)) (node (lf 67623924949035) (lf 8855337980866691924032) (lf 67623924949035) (lf 67623924949035)) (node (lf 1777875) (lf 855760899175481356) (lf 1777875) (lf 1777875)) (lf 1693417238545760312)) (node (node (lf 1237127) (lf 837748699420655632) (lf 1237127) (lf 1237127)) (node (lf 1614019) (lf 1062965519932293132) (lf 1614019) (lf 1614019)) (node (lf 14832804045) (lf 8560054943508725055508) (lf 14832804045) (lf 14832804045)) (lf 3293449)) (node (node (lf 1466531) (lf 918833285130780700) (lf 1466531) (lf 1466531)) (node (lf 5167996939) (lf 130856849883184) (lf 5167996939) (lf 5167996939)) (node (lf 16040927463) (lf 8707628904894762926116) (lf 16040927463) (lf 16040927463)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 1335429) (lf 1335429)) (node (lf 127555698213028) (lf 1144019866924613660) (lf 127555698213028) (lf 127555698213028)) (node (lf 114912724082829) (lf 6789032397843495747592) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789388489) (lf 8707745998485074772004) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 80396297311661228071944203) (lf 109962102112284) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 7852171315) (lf 7527136372163099492404) (lf 7852171315) (lf 7852171315)) (node (lf 123709085573265) (lf 666609713886167052) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577312605488510795824) (lf 140750642249776) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10035389073414974177288) (lf 927848738507571264) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 532533) (lf 8855355999663247949896) (lf 532533) (lf 532533)) (node (lf 794713) (lf 7674728317161321299980) (lf 794713) (lf 794713)) (lf 17248919773)) (node (node (lf 3959660571) (lf 7822230214356251344912) (lf 3959660571) (lf 3959660571)) (node (lf 8412670170696942895236) (lf 122607895838776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709622460577) (lf 1062939682751217700) (lf 123709622460577) (lf 123709622460577)) (lf 3490079))) (node (node (node (lf 9463472261) (lf 3277173) (lf 9463472261) (lf 9463472261)) (node (lf 3288637453) (lf 1008922871206674460) (lf 3288637453) (lf 3288637453)) (node (lf 8707854107422429315212) (lf 828750301493657608) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15772246187) (lf 801734195516145706) (lf 15772246187) (lf 15772246187))) (node (node (lf 5167620109) (lf 837756396002107422) (lf 5167620109) (lf 5167620109)) (node (lf 134702591025317) (lf 9371954894725486215220) (lf 134702591025317) (lf 134702591025317)) (node (lf 8855446076609906933904) (lf 6272631652368769122316) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1153054011597586640) (lf 1153049059901898802) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 936836693155233928) (lf 1144021520621748288) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12953575611) (lf 8855446074954330406990) (lf 12953575611) (lf 12953575611)) (node (lf 614427) (lf 1153055654421626892) (lf 614427) (lf 614427)) (lf 141304358887615)) (node (node (lf 10551960982613777367054) (lf 7822320286348798918672) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1646665) (lf 140752454975524) (lf 1646665) (lf 1646665)) (node (lf 1892515) (lf 97867272699952) (lf 1892515) (lf 1892515)) (lf 3375425))) (node (node (node (lf 4765048839) (lf 3408255) (lf 4765048839) (lf 4765048839)) (node (lf 12819161231) (lf 7379535385880762466334) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092566125297806) (lf 8560054936911655288840) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856929871) (lf 7674728333653995716650) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 43432789794823) (lf 1144021518340046878) (lf 43432789794823) (lf 43432789794823)) (node (lf 1515577) (lf 8265069188806141919290) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 6567806579146423091212) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662517) (lf 8781587035567761784900) (lf 16443662517) (lf 16443662517))) (node (node (lf 117110136283283) (lf 1080977173353726030) (lf 117110136283283) (lf 117110136283283)) (node (lf 141300197744825) (lf 1004392886252634124) (lf 141300197744825) (lf 141300197744825)) (node (lf 2056347) (lf 140747018207246) (lf 2056347) (lf 2056347)) (lf 3162371)) (node (node (lf 123708011454623) (lf 837756396002066460) (lf 123708011454623) (lf 123708011454623)) (node (lf 114912455598217) (lf 122607894986800) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443613413) (lf 936856485370658884) (lf 16443613413) (lf 16443613413)) (lf 3375437))) (node (node (node (lf 9731907719) (lf 954852740864573456) (lf 9731907719) (lf 9731907719)) (node (lf 7717953587) (lf 8855355976573503766558) (lf 7717953587) (lf 7717953587)) (node (lf 44535388905489) (lf 7674728314962298044424) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114718439) (lf 1071954575231434800) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671480967) (lf 927848738104918074) (lf 10671480967) (lf 10671480967)) (node (lf 105015911211163) (lf 8265060184905422045248) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777815) (lf 1062926485121531916) (lf 1777815) (lf 1777815)) (lf 8523833403)) (node (node (lf 10805747849) (lf 927820693310242832) (lf 10805747849) (lf 10805747849)) (node (lf 46734412161093) (lf 140751649472524) (lf 46734412161093) (lf 46734412161093)) (node (lf 778319) (lf 1044916484390125588) (lf 778319) (lf 778319)) (lf 3244301)) (node (node (lf 1368103) (lf 1080962874132037660) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 17181696048) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 855774093315014692) (lf 16577847527) (lf 16577847527)) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 1335431) (lf 1335431)) (node (lf 127555698196616) (lf 1008916274136809500) (lf 127555698196616) (lf 127555698196616)) (node (lf 130306155323589) (lf 8707493781512778776584) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080992019110461640) (lf 9002947946860493013028) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624254603) (lf 113262784528412) (lf 13624254603) (lf 13624254603)) (node (lf 7852204085) (lf 8855301945472603127860) (lf 7852204085) (lf 7852204085)) (node (lf 114912724066449) (lf 8707529812508821061644) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303419363565) (lf 1098992666072973360) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 88520417992845) (lf 954870336271843392) (lf 88520417992845) (lf 88520417992845)) (node (lf 1423172670513905692) (lf 8265096218100487585864) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 1777877) (lf 8560226075896518934540) (lf 1777877) (lf 1777877)) (lf 140754267570396)) (node (node (lf 10671579275) (lf 7527109330774125920272) (lf 10671579275) (lf 10671579275)) (node (lf 6912811079) (lf 134155385176180) (lf 6912811079) (lf 6912811079)) (node (lf 8302034753247350751392) (lf 91270202916902) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3309863))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 7315267597) (lf 1144037459110920220) (lf 7315267597) (lf 7315267597)) (node (lf 61028331806735) (lf 6272631650169745866760) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584194667) (lf 936842186350526506) (lf 7584194667) (lf 7584194667))) (node (node (lf 79174300680324) (lf 878307491057238046) (lf 79174300680324) (lf 79174300680324)) (node (lf 1098979476296319124) (lf 7600923351756606799930) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 679955) (lf 7231862344203410636812) (lf 679955) (lf 679955)) (node (lf 16443662515) (lf 7674728341350577111096) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 1008916280780783688) (lf 12013707411) (lf 12013707411)) (node (lf 17114341567) (lf 9371954912317672259668) (lf 17114341567) (lf 17114341567)) (node (lf 1810643) (lf 936836692953399310) (lf 1810643) (lf 1810643)) (lf 9445881518900173848766)) (node (node (lf 105014166282383) (lf 8265060158517142978576) (lf 105014166282383) (lf 105014166282383)) (node (lf 44535120453641) (lf 116009885630506) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990851) (lf 114359947362352) (lf 1990851) (lf 1990851)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3539327) (lf 13355835527) (lf 13355835527)) (node (lf 104465014505614) (lf 8264979101420431556638) (lf 104465014505614) (lf 104465014505614)) (node (lf 44535523156041) (lf 882780298319101960) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438291535) (lf 8560226092389193351210) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 87420906365067) (lf 900827139937992756) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362543157) (lf 9371900854828492554298) (lf 4362543157) (lf 4362543157)) (node (lf 9002984002601856041108) (lf 7674611223571009454092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1103514964915290292) (lf 8707908152260916215888) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136283269) (lf 1080980471888609364) (lf 117110136283269) (lf 117110136283269)) (node (lf 140750441922744) (lf 116007872364556) (lf 140750441922744) (lf 140750441922744)) (node (lf 6510321741) (lf 1153035863346249742) (lf 6510321741) (lf 6510321741)) (lf 3252619)) (node (node (lf 123708011454609) (lf 927828389891653660) (lf 123708011454609) (lf 123708011454609)) (node (lf 7969930299079227113608) (lf 122608700391472) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547813) (lf 140751448309840) (lf 16443547813) (lf 16443547813)) (lf 3490125))) (node (node (node (lf 13490004103) (lf 1144021517400522768) (lf 13490004103) (lf 13490004103)) (node (lf 133602810945683) (lf 8265096195010743402526) (lf 133602810945683) (lf 133602810945683)) (node (lf 62128917192777) (lf 8707800026287440527368) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 1062950674377408560) (lf 1974385) (lf 1974385))) (node (node (lf 7600770206283894702214) (lf 1080971125435793466) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 855786745484361882) (lf 8265069192104676802624) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827015) (lf 6789203536828359393292) (lf 1827015) (lf 1827015)) (lf 2056427)) (node (node (lf 12416458889) (lf 1143993478645252112) (lf 12416458889) (lf 12416458889)) (node (lf 97926681079912863791333380) (lf 122606285127700) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827023) (lf 9002812830075578630164) (lf 1827023) (lf 1827023)) (lf 3375377)) (node (node (lf 15503515783) (lf 918836583665713180) (lf 15503515783) (lf 15503515783)) (node (lf 15772246155) (lf 1062965522885083192) (lf 15772246155) (lf 15772246155)) (node (lf 15503777959) (lf 1062939679261065252) (lf 15503777959) (lf 15503777959)) (lf 3391835)))) (node (node (node (node (lf 1597579) (lf 3408241) (lf 1597579) (lf 1597579)) (node (lf 15771984011) (lf 954875276826345500) (lf 15771984011) (lf 15771984011)) (node (lf 130306155323533) (lf 7231763262812585050120) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960235) (lf 1153051257985663012) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476885643) (lf 123158389325852) (lf 11476885643) (lf 11476885643)) (node (lf 7852171285) (lf 7600977391653600460852) (lf 7852171285) (lf 7852171285)) (node (lf 132506252353737) (lf 765699906978791436) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347177) (lf 1099005860212703280) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 88520417976457) (lf 1008913531800387648) (lf 88520417976457) (lf 88520417976457)) (node (lf 69823350956091) (lf 8265069198701746569292) (lf 69823350956091) (lf 69823350956091)) (node (lf 761939) (lf 1153035863212032012) (lf 761939) (lf 761939)) (lf 2089087)) (node (node (lf 837756402512576650) (lf 7379562399781945344016) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 98531217785703672605851654) (lf 1004396186398179364) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892581) (lf 801734202898137130) (lf 1892581) (lf 1892581)) (lf 3162419))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 892941) (lf 7379508364282998194206) (lf 892941) (lf 892941)) (node (lf 100949364644900102929465414) (lf 8560027915313891016712) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057873101) (lf 1098971775351783466) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112159649513604) (lf 927848736225869854) (lf 112159649513604) (lf 112159649513604)) (node (lf 3825623079) (lf 9371810782835944980538) (lf 3825623079) (lf 3825623079)) (node (lf 1728659) (lf 8781388846397831544844) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 8560226103384309628990) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 954875282128011340) (lf 1220629) (lf 1220629)) (node (lf 140200551866527) (lf 1004379691844468744) (lf 140200551866527) (lf 140200551866527)) (node (lf 1827019) (lf 8707601871202370748430) (lf 1827019) (lf 1827019)) (lf 17249067201)) (node (node (lf 8191210140627843104910) (lf 8265069165716397735952) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729259970569) (lf 1004407181917274154) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 17181179952) (lf 7852597349) (lf 7852597349)) (lf 3293509))) (node (node (node (lf 40133315338247) (lf 734173610343907344) (lf 40133315338247) (lf 40133315338247)) (node (lf 130854635749518) (lf 7527136360068471586846) (lf 130854635749518) (lf 130854635749518)) (node (lf 53331750412361) (lf 140746615554056) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735783) (lf 9003056036550084984874) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9731956871) (lf 1080971125033140276) (lf 9731956871) (lf 9731956871)) (node (lf 1581241) (lf 7527172407557188288576) (lf 1581241) (lf 1581241)) (node (lf 680007) (lf 9002776796880513089548) (lf 680007) (lf 680007)) (node (lf 7852597305) (lf 1153052360450097232) (lf 7852597305) (lf 7852597305))) (node (node (lf 253975) (lf 1144037463741677664) (lf 253975) (lf 253975)) (node (lf 1597507) (lf 1004407179904008204) (lf 1597507) (lf 1597507)) (node (lf 6241755165) (lf 6789140490831622602772) (lf 6241755165) (lf 6241755165)) (lf 3326211)) (node (node (lf 417827) (lf 1144001175226662940) (lf 417827) (lf 417827)) (node (lf 8560262142083443753096) (lf 127558314950704) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274535) (lf 1153012775078117412) (lf 7047274535) (lf 7047274535)) (lf 3457359))) (node (node (node (lf 1122437) (lf 107214463729692) (lf 1122437) (lf 1122437)) (node (lf 8929061900174174208146) (lf 9371954882630858309662) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 114912858317001) (lf 1153055654153191432) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913489) (lf 1044939574134423600) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44531361898509) (lf 900825483422728227) (lf 44531361898509) (lf 44531361898509)) (node (lf 1126002723126591642) (lf 8855392024062220468288) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1630359) (lf 7231952416195958210572) (lf 1630359) (lf 1630359)) (lf 17114816699)) (node (node (lf 972878685320429716) (lf 7600770206279531741200) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 125907840344261) (lf 116009483894820) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 1153025968144105492) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293461)) (node (node (lf 15637733541) (lf 1080966172666970140) (lf 15637733541) (lf 15637733541)) (node (lf 100344827939109294114947140) (lf 140751649931332) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047274569) (lf 6789203550022498926628) (lf 7047274569) (lf 7047274569)) (lf 3440993))))) (node (node (node (node (node (lf 1106053) (lf 3162467) (lf 1106053) (lf 1106053)) (node (lf 15637717129) (lf 954868679756480540) (lf 15637717129) (lf 15637717129)) (node (lf 100344827939109294114897932) (lf 6051162634893771505672) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404873) (lf 1153025969217847332) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13490069641) (lf 105557613084700) (lf 13490069641) (lf 13490069641)) (node (lf 64325255864371) (lf 8264979113515059462196) (lf 64325255864371) (lf 64325255864371)) (node (lf 132505178595529) (lf 7674485122781442850828) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129722499121) (lf 936856480001851440) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44531361882121) (lf 918839888039215168) (lf 44531361882121) (lf 44531361882121)) (node (lf 483381) (lf 7600977402648716738632) (lf 483381) (lf 483381)) (node (lf 5973385289) (lf 7674701295563557027852) (lf 5973385289) (lf 5973385289)) (lf 16846332141)) (node (node (lf 2080612379) (lf 6862999522521609830416) (lf 2080612379) (lf 2080612379)) (node (lf 8412670172896167502018) (lf 14966587440) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345474257) (lf 882795697656070180) (lf 141302345474257) (lf 141302345474257)) (lf 3408159))) (node (node (node (lf 4630585349) (lf 3391859) (lf 4630585349) (lf 4630585349)) (node (lf 352269) (lf 1008919572671741980) (lf 352269) (lf 352269)) (node (lf 8707854109071898132676) (lf 738678308946083848) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943819) (lf 140748628820006) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946296333) (lf 139651063988252) (lf 1946296333) (lf 1946296333)) (node (lf 134702322573477) (lf 8265096207105371308084) (lf 134702322573477) (lf 134702322573477)) (node (lf 8265082710607389065360) (lf 1044923083876270092) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367919587536) (lf 140753461166128) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7674566190327676371080) (lf 1144019866924613667) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8523341883) (lf 8855446073854818779212) (lf 8523341883) (lf 8523341883)) (node (lf 1007699) (lf 9003074034455920082956) (lf 1007699) (lf 1007699)) (lf 141304358985975)) (node (node (lf 10551960965571011592206) (lf 8855301925681393827856) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13893165191) (lf 1062965521542905892) (lf 13893165191) (lf 13893165191)) (node (lf 1925351) (lf 1062942981286101034) (lf 1925351) (lf 1925351)) (lf 3522871))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 12819193999) (lf 8855247890182446678046) (lf 12819193999) (lf 12819193999)) (node (lf 114912858300559) (lf 765686706665242632) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906676941) (lf 8560145027595900534826) (lf 15906676941) (lf 15906676941))) (node (node (lf 17043571204103) (lf 1080953531370700830) (lf 17043571204103) (lf 17043571204103)) (node (lf 1396146674166186006) (lf 7822338323837052616762) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 102762089264516544363790356) (lf 8707610877302113878028) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852433461) (lf 1153052359242137662) (lf 7852433461) (lf 7852433461))) (node (node (lf 83418980840616371454885892) (lf 1144026468625399884) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362592305) (lf 116009215295500) (lf 4362592305) (lf 4362592305)) (node (lf 1728667) (lf 936826793187737614) (lf 1728667) (lf 1728667)) (lf 17248821441)) (node (node (lf 15100813471) (lf 9371954874934276915216) (lf 15100813471) (lf 15100813471)) (node (lf 99135754527527676485861384) (lf 140751649718314) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443580645) (lf 1044936279357980728) (lf 16443580645) (lf 16443580645)) (lf 3408201))) (node (node (node (lf 1188989885118226438) (lf 900827137522073616) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1369155863667154960) (lf 9371810767442782191646) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 62127843434513) (lf 7674701293364533772296) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203773485263) (lf 936846584397054000) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671480971) (lf 878307492936286266) (lf 10671480971) (lf 10671480971)) (node (lf 105015911276715) (lf 9371846814931498893376) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827033) (lf 882782497342357516) (lf 1827033) (lf 1827033)) (lf 2056315)) (node (node (lf 10671546515) (lf 864770297587531792) (lf 10671546515) (lf 10671546515)) (node (lf 1630403) (lf 1071972719187050508) (lf 1630403) (lf 1630403)) (node (lf 1810645) (lf 801722100888240148) (lf 1810645) (lf 1810645)) (lf 3326217)) (node (node (lf 12148056197) (lf 927840484519739420) (lf 12148056197) (lf 12148056197)) (node (lf 7181295691) (lf 134154579509296) (lf 7181295691) (lf 7181295691)) (node (lf 16577798375) (lf 8781415881189735350308) (lf 16577798375) (lf 16577798375)) (lf 3473749)))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 1597573) (lf 1597573)) (node (lf 127554490237064) (lf 918844280247222300) (lf 127554490237064) (lf 127554490237064)) (node (lf 130305886871749) (lf 7010393326728413020168) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145189) (lf 1153029267752779812) (lf 16175145189) (lf 16175145189))) (node (node (lf 9597722763) (lf 109955995164700) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412501) (lf 7600923348458071916596) (lf 64324987412501) (lf 64324987412501)) (node (lf 132505178595473) (lf 6567707499954620760076) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488242360368) (lf 1044949469739221040) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10035389090457605750796) (lf 954868679756480547) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362510365) (lf 7822347338732888768584) (lf 4362510365) (lf 4362510365)) (node (lf 729161) (lf 8560172032700990390284) (lf 729161) (lf 729161)) (lf 16443613405)) (node (node (lf 2080595987) (lf 8264952072126085890064) (lf 2080595987) (lf 2080595987)) (node (lf 8412670172895966150788) (lf 104464342736958) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 141302345441441) (lf 1098968479770247204) (lf 141302345441441) (lf 141302345441441)) (lf 3522847))) (node (node (node (lf 10000343173) (lf 3309941) (lf 10000343173) (lf 10000343173)) (node (lf 7315267621) (lf 1080980466318344220) (lf 7315267621) (lf 7315267621)) (node (lf 8707854109071898083468) (lf 855771899257929736) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444023324234301610) (lf 828755793683021866) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000833945388945089052676) (lf 837759151492251678) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 134702322458773) (lf 9372026952319524274228) (lf 134702322458773) (lf 134702322458773)) (node (lf 8855446076609772716176) (lf 738667307924226060) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7852679219) (lf 9003074055346641010738) (lf 7852679219) (lf 7852679219))) (node (node (lf 936836693155217544) (lf 918844288233209928) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 106115691405471) (lf 9371954909019137376334) (lf 106115691405471) (lf 106115691405471)) (node (lf 1007643) (lf 87970460073998) (lf 1007643) (lf 1007643)) (lf 9445881521099734106334)) (node (node (lf 86441664369572064459407374) (lf 8265042144118633463824) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 44535120453701) (lf 950352991003951142) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990891) (lf 101165807632432) (lf 1990891) (lf 1990891)) (lf 3440961))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 16040583335) (lf 7527109338470707314718) (lf 16040583335) (lf 16040583335)) (node (lf 8781650092566125265038) (lf 8707628889501600137224) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856897103) (lf 8560172049193664806954) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 9961376916589078724614) (lf 837768497676632116) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 4362543157) (lf 8855364999165921312826) (lf 4362543157) (lf 4362543157)) (node (lf 9003002018649834406084) (lf 6789167508031340363788) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443547861) (lf 1153035866970128452) (lf 16443547861) (lf 16443547861))) (node (node (lf 12147925125) (lf 1144027568137027662) (lf 12147925125) (lf 12147925125)) (node (lf 141300197744801) (lf 950350790235832332) (lf 141300197744801) (lf 141300197744801)) (node (lf 9224371956932425629850) (lf 7674674275065304383502) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3187075)) (node (node (lf 12953329809) (lf 864777994168942620) (lf 12953329809) (lf 12953329809)) (node (lf 128107668906181) (lf 116011227922480) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676933) (lf 1044942876427747396) (lf 15906676933) (lf 15906676933)) (lf 3391821))) (node (node (node (lf 110510650499207) (lf 954870333050617872) (lf 110510650499207) (lf 110510650499207)) (node (lf 92487031319405306755432466) (lf 9371864810638310735902) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62128917192781) (lf 8707745983091911983112) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911055) (lf 140749434142768) (lf 16040911055) (lf 16040911055))) (node (node (lf 113810124955783) (lf 954865386523361338) (lf 113810124955783) (lf 113810124955783)) (node (lf 138001528610987) (lf 8855355995265201438784) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728711) (lf 1071933684510490636) (lf 1728711) (lf 1728711)) (lf 13946306040905086091322)) (node (node (lf 12416458901) (lf 954842291477118992) (lf 12416458901) (lf 12416458901)) (node (lf 55530505183301) (lf 950350790370050062) (lf 55530505183301) (lf 55530505183301)) (node (lf 1040479) (lf 1062930883168043028) (lf 1040479) (lf 1040479)) (lf 3162383)) (node (node (lf 1324114368157466630) (lf 1144013269854748700) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 13758980235) (lf 1062965522482430002) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 882795691481890852) (lf 16040911047) (lf 16040911047)) (lf 3473751)))) (node (node (node (node (lf 1597575) (lf 3244399) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 1080973869248479260) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 1152998479547695112) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976939) (lf 1153035864822644772) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403045515) (lf 116559171977244) (lf 10403045515) (lf 10403045515)) (node (lf 64325255864341) (lf 9371810779537410097204) (lf 64325255864341) (lf 64325255864341)) (node (lf 132506252353741) (lf 9002677717688710758412) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107217) (lf 140751447654448) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114908697059469) (lf 1008911876090232867) (lf 114908697059469) (lf 114908697059469)) (node (lf 1564735) (lf 9371900862525073948744) (lf 1564735) (lf 1564735)) (node (lf 15101272265) (lf 8707800028486463782924) (lf 15101272265) (lf 15101272265)) (lf 140754267504860)) (node (node (lf 12550660251) (lf 7822257235954015617040) (lf 12550660251) (lf 12550660251)) (node (lf 4899528711) (lf 17181179987) (lf 4899528711) (lf 4899528711)) (node (lf 9445746397716005191840) (lf 855775199403425830) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3326247))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 303117) (lf 1144046255204073500) (lf 303117) (lf 303117)) (node (lf 43435743043599) (lf 738665108900970504) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722662989) (lf 1044928579018031146) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 918813498284261508) (lf 900827138461597726) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1098977826827436180) (lf 7822284280641524072506) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1745107) (lf 7674584201973245181964) (lf 1745107) (lf 1745107)) (node (lf 16577880243) (lf 7674728344649111994430) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403111059) (lf 1080973874818842696) (lf 10403111059) (lf 10403111059)) (node (lf 140200686117023) (lf 9372026969911710318676) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810635) (lf 1071944681774759950) (lf 1810635) (lf 1810635)) (lf 9408965512754617893054)) (node (node (lf 87421577519247) (lf 8855355968876922372112) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729259986953) (lf 122606955397162) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990819) (lf 127554087092272) (lf 1990819) (lf 1990819)) (lf 3195205))) (node (node (node (lf 13356032135) (lf 107215269134371) (lf 13356032135) (lf 13356032135)) (node (lf 130854635782310) (lf 8855274911780210950174) (lf 130854635782310) (lf 130854635782310)) (node (lf 53331750412365) (lf 936823494652854280) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503584176538450182222) (lf 8707800044979138199594) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9731956875) (lf 927848737702264884) (lf 9731956875) (lf 9731956875)) (node (lf 12953526453) (lf 8855446063959214129210) (lf 12953526453) (lf 12953526453)) (node (lf 9003002017000365523092) (lf 8560054939110678544396) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783987) (lf 8781695128555888640080) (lf 17114783987) (lf 17114783987))) (node (node (lf 954862087049461892) (lf 1144030866671910996) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 140750441922720) (lf 122604942131212) (lf 140750441922720) (lf 140750441922720)) (node (lf 6510321693) (lf 1153049057485979662) (lf 6510321693) (lf 6510321693)) (lf 3260675)) (node (node (lf 1008911880453079184) (lf 954849988058529820) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8560226109437932765320) (lf 116012436029488) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15369543845) (lf 140753058922600) (lf 15369543845) (lf 15369543845)) (lf 3539277))) (node (node (node (lf 9731907717) (lf 89620801110044) (lf 9731907717) (lf 9731907717)) (node (lf 837768498751226002) (lf 8855392005370522796062) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53331750363153) (lf 8781587002582412951560) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946281) (lf 1071957873766367280) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1187857) (lf 1144016568389681187) (lf 1187857) (lf 1187857)) (node (lf 1126004372998078634) (lf 8855365002464456196160) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2023647) (lf 9002812825677532119052) (lf 2023647) (lf 2023647)) (lf 2056379)) (node (node (lf 14564139169) (lf 6641539514444890226704) (lf 14564139169) (lf 14564139169)) (node (lf 97926681115941660810297348) (lf 950352989795991572) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2089183) (lf 1153019371074240532) (lf 2089183) (lf 2089183)) (lf 3457297)) (node (node (lf 15503515783) (lf 927843783054671900) (lf 15503515783) (lf 15503515783)) (node (lf 8634004080183119200394) (lf 1071979319209607224) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870068535266164902) (lf 1071946878650023972) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (node (lf 1053944578863022218) (lf 1008918473160097820) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306960629957) (lf 7674485120582419595272) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846266603) (lf 1153052357497307172) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 131952334995484) (lf 13624500363) (lf 13624500363)) (node (lf 64324987297813) (lf 8265060178308352278580) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085524113) (lf 87970325856268) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507057856721) (lf 140753058463792) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114908697043081) (lf 1080969471201902627) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362592287) (lf 8855365009061525962828) (lf 4362592287) (lf 4362592287)) (node (lf 761931) (lf 8707908114877520871436) (lf 761931) (lf 761931)) (lf 1720444884832075870)) (node (node (lf 1946329101) (lf 7527136352371890192400) (lf 1946329101) (lf 1946329101)) (node (lf 13893181639) (lf 116009482977316) (lf 13893181639) (lf 13893181639)) (node (lf 1925349) (lf 828755800662409258) (lf 1925349) (lf 1925349)) (lf 3195187))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376584917004) (lf 7527082316872943042590) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 100948774286038799349235726) (lf 8707601867903835865096) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726093) (lf 140748897255466) (lf 15906726093) (lf 15906726093))) (node (node (lf 112159850864772) (lf 954852741804097566) (lf 112159850864772) (lf 112159850864772)) (node (lf 3825623063) (lf 7600959380553625829434) (lf 3825623063) (lf 3825623063)) (node (lf 1744981) (lf 9002749775282748817420) (lf 1744981) (lf 1744981)) (node (lf 7852679253) (lf 1153035866567475262) (lf 7852679253) (lf 7852679253))) (node (node (lf 46731190509587) (lf 954875284275494988) (lf 46731190509587) (lf 46731190509587)) (node (lf 17114325151) (lf 950352988990685192) (lf 17114325151) (lf 17114325151)) (node (lf 2056415) (lf 1153011674090078222) (lf 2056415) (lf 2056415)) (lf 141304358904033)) (node (node (lf 8191210140627843072142) (lf 8855364976076177129488) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729796874249) (lf 950367284923760682) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258181) (lf 1098976176351641650) (lf 7047258181) (lf 7047258181)) (lf 3342661))) (node (node (node (lf 40133315338245) (lf 878288798419763216) (lf 40133315338245) (lf 40133315338245)) (node (lf 4362477585) (lf 7600923336363444011038) (lf 4362477585) (lf 4362477585)) (node (lf 62127843434569) (lf 7674647250169005228040) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194343) (lf 1153049059365027882) (lf 16175194343) (lf 16175194343))) (node (node (lf 113809185431687) (lf 1144021519816441908) (lf 113809185431687) (lf 113809185431687)) (node (lf 1531963) (lf 7600959383852160712768) (lf 1531963) (lf 1531963)) (node (lf 778263) (lf 1153014972490792972) (lf 778263) (lf 778263)) (node (lf 206715971502168) (lf 8781713156148537688168) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 188423) (lf 1144046259834699888) (lf 188423) (lf 188423)) (node (lf 565315) (lf 950367282910494732) (lf 565315) (lf 565315)) (node (lf 15101305045) (lf 9002749779680795328532) (lf 15101305045) (lf 15101305045)) (lf 3514795)) (node (node (lf 1351843) (lf 837768490630152220) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 129749620514864) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 765702099828031524) (lf 7449927751) (lf 7449927751)) (lf 3490127))) (node (node (node (lf 13490004101) (lf 102265520603164) (lf 13490004101) (lf 13490004101)) (node (lf 1089973376418857106) (lf 9372026940224896368670) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085573325) (lf 720654015100207116) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913457) (lf 1062953972912341040) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 26939175854089) (lf 900825489529700416) (lf 26939175854089) (lf 26939175854089)) (node (lf 9224227823600260169882) (lf 9371900858127027437632) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023575) (lf 7674674273965792755724) (lf 2023575) (lf 2023575)) (lf 16846315707)) (node (node (lf 972878684649324680) (lf 7822131135164449013776) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 112713432342661) (lf 122606553661476) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517712) (lf 8781587009179482718228) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375389)) (node (node (lf 15637880999) (lf 1144016568389681180) (lf 15637880999) (lf 15637880999)) (node (lf 100344237589254090412032012) (lf 1071984262045827155) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584161893) (lf 9002812838871671652388) (lf 7584161893) (lf 7584161893)) (lf 3473761))))) (node (node (node (node (node (lf 1138821) (lf 3195235) (lf 1138821) (lf 1138821)) (node (lf 15637880969) (lf 1008911876090232860) (lf 15637880969) (lf 15637880969)) (node (lf 114912724082885) (lf 6272523563778688778248) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145191) (lf 7674728330355460833316) (lf 16175145191) (lf 16175145191))) (node (node (lf 1646729) (lf 107215269134364) (lf 1646729) (lf 1646729)) (node (lf 3557187621) (lf 9371783757939645825076) (lf 3557187621) (lf 3557187621)) (node (lf 114912858284177) (lf 1152999579327774732) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129454063665) (lf 1044942872669356080) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44533509398541) (lf 918841539252813888) (lf 44533509398541) (lf 44533509398541)) (node (lf 3959857181) (lf 7822338331533634011208) (lf 3959857181) (lf 3959857181)) (node (lf 729173) (lf 8707718963693170966540) (lf 729173) (lf 729173)) (lf 17248985325)) (node (node (lf 1946378259) (lf 7084360451406527102992) (lf 1946378259) (lf 1946378259)) (node (lf 7822338331541218279556) (lf 122607493185586) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 141302345474209) (lf 936838893184614436) (lf 141302345474209) (lf 141302345474209)) (lf 3440927))) (node (node (node (lf 4630618117) (lf 3178869) (lf 4630618117) (lf 4630618117)) (node (lf 892971) (lf 1080977167783411740) (lf 892971) (lf 892971)) (node (lf 8117504253868195217548) (lf 765699906710355976) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943787) (lf 1153029267886997542) (lf 16040943787) (lf 16040943787))) (node (node (lf 42333143965709) (lf 810737553727979550) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702322573461) (lf 9371900851529957670964) (lf 134702322573461) (lf 134702322573461)) (node (lf 8855378520966094717072) (lf 1062937482385784844) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1153054011731837136) (lf 140753863868464) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 936828446616682632) (lf 1144019869408149568) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 69823216705567) (lf 8265096221399022469198) (lf 69823216705567) (lf 69823216705567)) (node (lf 679963) (lf 1153051256375050252) (lf 679963) (lf 679963)) (lf 141304358953199)) (node (node (lf 10551960982613777399830) (lf 9371810759746200797200) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503777927) (lf 1062972118612672548) (lf 15503777927) (lf 15503777927)) (node (lf 1990887) (lf 1071950180540858410) (lf 1990887) (lf 1990887)) (lf 3195197))) (node (node (node (lf 4764803079) (lf 3359103) (lf 4764803079) (lf 4764803079)) (node (lf 16040583339) (lf 9371756724247253647390) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092566125297862) (lf 7231889363602151653384) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080994218402152652) (lf 8707718980185845383210) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 43432789811215) (lf 1080950779504255006) (lf 43432789811215) (lf 43432789811215)) (node (lf 1396149973103722518) (lf 8265060181606887161914) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 102762974726248130400632852) (lf 1153012773467504652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724904574675183108148) (lf 1153055657777070142) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12147925139) (lf 954876383787122766) (lf 12147925139) (lf 12147925139)) (node (lf 4362543153) (lf 122606285062156) (lf 4362543153) (lf 4362543153)) (node (lf 2056395) (lf 1044913185855242254) (lf 2056395) (lf 2056395)) (lf 141303419248833)) (node (node (lf 106113677910161) (lf 9372026932528314974224) (lf 106113677910161) (lf 106113677910161)) (node (lf 128107132035271) (lf 116010422517808) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 1062950677867495480) (lf 15638241477) (lf 15638241477)) (lf 3424585))) (node (node (node (lf 1188989885118226436) (lf 918841536031588368) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1466419) (lf 8855337962174994251806) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 8560145008904202862600) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718443) (lf 1044932977064558640) (lf 17114718443) (lf 17114718443))) (node (node (lf 113810124955787) (lf 900827140340645946) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015911276699) (lf 7600977398250670227520) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777863) (lf 936825693676109836) (lf 1777863) (lf 1777863)) (lf 8523833459)) (node (node (lf 10671546503) (lf 900799095143366672) (lf 10671546503) (lf 10671546503)) (node (lf 1663171) (lf 1098994316951322636) (lf 1663171) (lf 1663171)) (node (lf 1810637) (lf 828743699055116308) (lf 1810637) (lf 1810637)) (lf 3391755)) (node (node (lf 15369412773) (lf 954862082686615580) (lf 15369412773) (lf 15369412773)) (node (lf 5302214667) (lf 134155384815664) (lf 5302214667) (lf 5302214667)) (node (lf 15638257863) (lf 1153014974101405732) (lf 15638257863) (lf 15638257863)) (lf 3359063)))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 1138823) (lf 1138823)) (node (lf 1044936279761125512) (lf 927851479636181020) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 112713566560397) (lf 7674476113383164837896) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638241481) (lf 8560226089090658467876) (lf 15638241481) (lf 15638241481))) (node (node (lf 10403029131) (lf 109964249595932) (lf 10403029131) (lf 10403029131)) (node (lf 3825639461) (lf 7822284277342989189172) (lf 3825639461) (lf 3825639461)) (node (lf 123709085556937) (lf 6789068428839538032652) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312604388730732592) (lf 1062963868517138480) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10035389090457605734408) (lf 954868685058244672) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 532509) (lf 8265069196502723313736) (lf 532509) (lf 532509)) (node (lf 15101272277) (lf 8707745985290935238668) (lf 15101272277) (lf 15101272277)) (lf 1153058959936815324)) (node (node (lf 3959676955) (lf 9371756716550672252944) (lf 3959676955) (lf 3959676955)) (node (lf 1630279) (lf 122608701145156) (lf 1630279) (lf 1630279)) (node (lf 141302345375905) (lf 140748495519780) (lf 141302345375905) (lf 141302345375905)) (lf 3162407))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 401421) (lf 1144030862041055260) (lf 401421) (lf 401421)) (node (lf 1695823) (lf 936836692550746120) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 855777391849898026) (lf 1941613) (lf 1941613))) (node (node (lf 112709673787531) (lf 837756396606275614) (lf 112709673787531) (lf 112709673787531)) (node (lf 828761849185206420) (lf 7379562422871689527354) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 696403) (lf 6789140486433576091660) (lf 696403) (lf 696403)) (node (lf 13651140117478999998514) (lf 1153055656971763762) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 3422724115) (lf 927851487487967304) (lf 3422724115) (lf 3422724115)) (node (lf 140200686117051) (lf 9372026966613175435342) (lf 140200686117051) (lf 140200686117051)) (node (lf 104576584825608356753915930) (lf 828750301896310798) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445881521099733975230)) (node (node (lf 88521357615247) (lf 8855337954478412857360) (lf 88521357615247) (lf 88521357615247)) (node (lf 40136939708425) (lf 116009617195046) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925315) (lf 104464342564912) (lf 1925315) (lf 1925315)) (lf 3506497))) (node (node (node (lf 10134610055) (lf 3473791) (lf 10134610055) (lf 10134610055)) (node (lf 16040386703) (lf 7600896314765679738910) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092016033906830) (lf 1153014972222357512) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574799) (lf 8707746001783609655338) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9961593089371192508422) (lf 864790095440904244) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 466997) (lf 8265096210403906191418) (lf 466997) (lf 466997)) (node (lf 8117540287063797563540) (lf 7010528436916257636364) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443547829) (lf 1153049061109858372) (lf 16443547829) (lf 16443547829))) (node (node (lf 14295408773) (lf 1008922875703066708) (lf 14295408773) (lf 14295408773)) (node (lf 141300197695649) (lf 950352989259120652) (lf 141300197695649) (lf 141300197695649)) (node (lf 1810525) (lf 7674728318260832927758) (lf 1810525) (lf 1810525)) (lf 3195139)) (node (node (lf 15100813457) (lf 900806791724777500) (lf 15100813457) (lf 15100813457)) (node (lf 128107668971721) (lf 122608297689136) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676901) (lf 140750643003460) (lf 15906676901) (lf 15906676901)) (lf 3440973))) (node (node (node (lf 1122439) (lf 1008913528579162128) (lf 1122439) (lf 1122439)) (node (lf 102816485367955) (lf 8265069173412979130398) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750395921) (lf 1153029265873731592) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718415) (lf 855785088431358000) (lf 17114718415) (lf 17114718415))) (node (node (lf 13892706439) (lf 954870335869190202) (lf 13892706439) (lf 13892706439)) (node (lf 102816351084699) (lf 9371864829330008408128) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023635) (lf 1098955282677366796) (lf 2023635) (lf 2023635)) (lf 2089211)) (node (node (lf 14563942549) (lf 1008885487810871312) (lf 14563942549) (lf 14563942549)) (node (lf 42336097181701) (lf 122605076348942) (lf 42336097181701) (lf 42336097181701)) (node (lf 778271) (lf 140747420860436) (lf 778271) (lf 778271)) (lf 3211535)) (node (node (lf 1368199) (lf 864793387331960860) (lf 1368199) (lf 1368199)) (node (lf 15772278987) (lf 1004407182856798264) (lf 15772278987) (lf 15772278987)) (node (lf 16040911015) (lf 936838887815643172) (lf 16040911015) (lf 16040911015)) (lf 3490135)))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 1204363) (lf 1204363)) (node (lf 12550758539) (lf 1144024264971190300) (lf 12550758539) (lf 12550758539)) (node (lf 130306960662733) (lf 720654014831771656) (lf 130306960662733) (lf 130306960662733)) (node (lf 8255283307) (lf 8707908128071660404772) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476787339) (lf 116561319460892) (lf 11476787339) (lf 11476787339)) (node (lf 3557072917) (lf 7600959377255090946100) (lf 3557072917) (lf 3557072917)) (node (lf 123709085556881) (lf 1153002877862707212) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419363561) (lf 1062977062656868400) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 88520417992841) (lf 1008911880586788928) (lf 88520417992841) (lf 88520417992841)) (node (lf 4362592315) (lf 8855446071655795523656) (lf 4362592315) (lf 4362592315)) (node (lf 1843417) (lf 8781587004781436207116) (lf 1843417) (lf 1843417)) (lf 137455329968348)) (node (node (lf 12550627475) (lf 8264979093723850162192) (lf 12550627475) (lf 12550627475)) (node (lf 6912860231) (lf 17181696160) (lf 6912860231) (lf 6912860231)) (node (lf 9445746397716005126304) (lf 140748629737510) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3391789))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 892965) (lf 6862999530218191224862) (lf 892965) (lf 892965)) (node (lf 61028197556239) (lf 7231862342004387381256) (lf 61028197556239) (lf 61028197556239)) (node (lf 7584194637) (lf 1062942977795948586) (lf 7584194637) (lf 7584194637))) (node (node (lf 918813498284261508) (lf 918821190502735902) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1098979476296204436) (lf 8265006138411358617658) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1728707) (lf 8560027917512914272268) (lf 1728707) (lf 1728707)) (node (lf 16846315699) (lf 8560172060188781084734) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 1144024269602144328) (lf 12013756563) (lf 12013756563)) (node (lf 12819325087) (lf 9372026976508780085344) (lf 12819325087) (lf 12819325087)) (node (lf 2056413) (lf 140748226936846) (lf 2056413) (lf 2056413)) (lf 17249067249)) (node (node (lf 8191075032088930599054) (lf 9371864802941729341456) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 57729796874309) (lf 950357389318963242) (lf 57729796874309) (lf 57729796874309)) (node (lf 1597603) (lf 129753110380592) (lf 1597603) (lf 1597603)) (lf 3227973))) (node (node (node (lf 7305658333200028598407) (lf 89619861569552) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130853293572238) (lf 9371783745845017919518) (lf 130853293572238) (lf 130853293572238)) (node (lf 62127843434573) (lf 1044909887320358920) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735787) (lf 1153035865225297962) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 113809185431691) (lf 1008905283517022260) (lf 113809185431691) (lf 113809185431691)) (node (lf 12953526453) (lf 9371954898024021098554) (lf 12953526453) (lf 12953526453)) (node (lf 729159) (lf 8707628891700623392780) (lf 729159) (lf 729159)) (node (lf 17114783975) (lf 1153049061915164752) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 1080987066810892384) (lf 1237015) (lf 1237015)) (node (lf 1153027620231119008) (lf 950357387305697292) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6241820749) (lf 738671705970737172) (lf 6241820749) (lf 6241820749)) (lf 3293443)) (node (node (lf 303139) (lf 1008893184392282140) (lf 303139) (lf 303139)) (node (lf 8560262138234951729288) (lf 122609505796144) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449944167) (lf 140753327358060) (lf 7449944167) (lf 7449944167)) (lf 3359055))) (node (node (node (lf 9731907717) (lf 107212987154460) (lf 9731907717) (lf 9731907717)) (node (lf 1089973376486105250) (lf 9371900839435329765406) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 62127843385361) (lf 9002947931467330224136) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946257) (lf 140749836845104) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9346855575561) (lf 1144016568389754938) (lf 9346855575561) (lf 9346855575561)) (node (lf 1126004372998078618) (lf 9371873836529263165504) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826967) (lf 1153019370537369612) (lf 1826967) (lf 1826967)) (lf 17114816755)) (node (node (lf 828750302433935496) (lf 6862900443329807499280) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 97926681115943859833552900) (lf 116008409235476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1826975) (lf 9002839851673342902292) (lf 1826975) (lf 1826975)) (lf 3522833)) (node (node (lf 12416508069) (lf 954865381221548060) (lf 12416508069) (lf 12416508069)) (node (lf 1679437) (lf 140752455139384) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 1098968476816900132) (lf 1908841) (lf 1908841)) (lf 3375457)))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 3288686629) (lf 1080976068271767580) (lf 3288686629) (lf 3288686629)) (node (lf 121509793800333) (lf 1152999579059339272) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726091) (lf 1153055656032239652) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 131954482479132) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740197) (lf 9371864822732938641460) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178546321) (lf 855771899526365196) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419347153) (lf 1071986461069115440) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 114909770817677) (lf 1080969474624847936) (lf 114909770817677) (lf 114909770817677)) (node (lf 8523358271) (lf 8265096220299510841420) (lf 8523358271) (lf 8523358271)) (node (lf 1007709) (lf 8781695091172493295628) (lf 1007709) (lf 1007709)) (lf 1720444884831944766)) (node (node (lf 10478164980977407000588) (lf 7600923328666862616592) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15503794375) (lf 122606552743972) (lf 15503794375) (lf 15503794375)) (node (lf 1990885) (lf 882798996190953514) (lf 1990885) (lf 1990885)) (lf 3359031))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819194023) (lf 7600869293167915466782) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644900102929465358) (lf 1153011673687425032) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177957) (lf 8560090984400371990570) (lf 16175177957) (lf 16175177957))) (node (node (lf 1171471) (lf 954870333990141982) (lf 1171471) (lf 1171471)) (node (lf 4228325415) (lf 7822320309438543102010) (lf 4228325415) (lf 4228325415)) (node (lf 64327403610181) (lf 1153011673955860492) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679221) (lf 8707908142365311565886) (lf 7852679221) (lf 7852679221))) (node (node (lf 46731190509573) (lf 1008918479804039244) (lf 46731190509573) (lf 46731190509573)) (node (lf 1144019871287689374) (lf 116007603929096) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1826971) (lf 765690005200125966) (lf 1826971) (lf 1826971)) (lf 141304358904001)) (node (node (lf 8191210140077751713934) (lf 8265096187314162008080) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135754527527676485877828) (lf 1044951123436044330) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315693637) (lf 140749435043890) (lf 7315693637) (lf 7315693637)) (lf 3162439))) (node (node (node (lf 1188959098322862084) (lf 878304191582781456) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7583834161) (lf 7822284265248361283614) (lf 7583834161) (lf 7583834161)) (node (lf 44535523123217) (lf 1153019370268934152) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203907735759) (lf 9003074050948594499626) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671497359) (lf 864793387331960867) (lf 10671497359) (lf 10671497359)) (node (lf 4228341811) (lf 7822320312737077985344) (lf 4228341811) (lf 4228341811)) (node (lf 581655) (lf 801717702841729036) (lf 581655) (lf 581655)) (node (lf 206715971371064) (lf 1153052362060709992) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 1237139) (lf 711647907975233552) (lf 1237139) (lf 1237139)) (node (lf 581699) (lf 1004410478438940684) (lf 581699) (lf 581699)) (node (lf 15101305037) (lf 1153011674492731412) (lf 15101305037) (lf 15101305037)) (lf 3178761)) (node (node (lf 1368227) (lf 864790088797028380) (lf 1368227) (lf 1368227)) (node (lf 5302231115) (lf 129756532932656) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 7674611236765148987428) (lf 7449927719) (lf 7449927719)) (lf 3539279))) (node (node (node (lf 13490004101) (lf 107214866432028) (lf 13490004101) (lf 13490004101)) (node (lf 1482805) (lf 7084387492795500675124) (lf 1482805) (lf 1482805)) (node (lf 132505178595533) (lf 6272532573176966791180) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856716849) (lf 1071961172301299760) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 44531361898505) (lf 900825483422752832) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362559541) (lf 8855446067257749012544) (lf 4362559541) (lf 4362559541)) (node (lf 9076798002143725928598) (lf 8707691942095406694412) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16846250171)) (node (node (lf 972878685320429704) (lf 8264852992934283558928) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 125908377215173) (lf 122606687879206) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348696) (lf 765702107344224292) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391773)) (node (node (lf 15637733513) (lf 900825483422728220) (lf 15637733513) (lf 15637733513)) (node (lf 100344827885064449117683724) (lf 5239505895649074839560) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7047258185) (lf 1153019372147982372) (lf 7047258185) (lf 7047258185)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p35032 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbd617a81a6a053144c0bd50278a6e14e417b50258c021a32811c0db02553dc60d38f710691408605f8fa8a03f020c792501d8ae21d1c7fb501b9e4220ca80cc07500d2008280bc74306b1405636286dea02700ac05b479f90921e7a333c667201940467c48830a01f0e443f3c8490fce1382806c6d50dae16e2805c52d1f01134628984d0a0131aec36f449b8ae2126c28a85908f631ecc3d85007909e1f6e41087daa00b190c24c8428a0071b44800c5650e253ffe16b81769def0b3c77b4ffd85ae0d627fdc50b0aaa15fa7fcc64f0d113e462b486eb064a3e427fbc4a10b2d3c267848fb69feb1d147f74ff38aee0cec77c4ff18e723fbe2b085949fdb05442684feb8a1a3fa630086e08af71424239857a9fcf038478a4fe5897215327f1cee500413f8637887129fbf12342264fdd8abe12542c84fdb86d6372a7ebc5771fad3f6628484750af93f5e1968ef89fab038c78a4fd38a72152c38b4fd1828e00827a9c4b51ea51e363d9878c9f9f157c24b85929f9b0a646ff4fcb85861e8641b87a09f9315847e3c6f50e251ffe13382f68f071eac3d7884910021e0c3ff81a70a4215fa7e1c5771f853f1623a8dd29f870cdc77c4fc18aee3efe19b8f6a9f7b197c2234f939f261e0a7ddc6f90dee16e27dcc4b90dee1ae27dbc5750df60cec39a4fb581c211227d9c4b50ac613427d8c4b509a13ebe1bc84cc9f5b12041f484269f57056c7bf4fa98142048a7d3c4b509993e9640087fe9ec7186c3488f629f4704cc13a4fa18aea0cf433087329f3f0e8427f4f9d8aea0cf43974f9b8ac21c4a7ccc6490d193e5e333866b0b71196e330872c8caf195c32d85b89f2b15b47c84f9390921fda7c8c57f0fee2124423c8470e3d3e3e0c980d3036d1e963d987a49f1b1ffc40087ae9f171fdc7c4c849108d3e1e37a8f858ace190c38a4f838ada0c7c38f4f7d82823df27c0c56d06521c7a7bfc56f0632063c0d347e38fc61f1642287c49efb15647bdc4af0a06131c7bccf231dd53dde2f1872c8f1720043c5477f908a1dfa7bac6df1ee71ffc400883a9ee31e0c42487aa9edf0c747b6c2d11b813dae0b08ef887e706641f9854c9e9315c47a4478f8ac60de426745f38f1e20fc3af45f18be617c427f4f69857e30e41148c549ecf00cc05d4f65812202ca7b1c5c30c8d3d863108091043902f604d854c817302e400380bc9ea30afc1478c38854f078c153458b89ce13a42c542a782660a9c7a84f538aba13427a6c54d1dca103c05d47bb8fea1eea794c0bb1dc71044211854c98e70e7c1ec4c7187420082630c5c30419317628884fe988300ec79448298332065c010482786560bca3b4c8410ed11e6e2b387128e971d2c001474f832e0bda3a6c74f00050afe62a8f4d18aa07741178221181e312401a81e9057e31dc15582a518c220a462e42bf98aa08c46398221189218840ee822f181e00d40f48091043a0b744168c6b1dc6170415f8c6103ee080c14f82a918820f5462e8c2103b23d4c356812f04da1e6c3a688270d8d0afe048862103ba08744148c5d05ca319415f8c4103f61b6c638482d806a108405d482985720aec632823f18811e664148841101d09963cc8264871b0d8c210838c8eb31444268441d883a10342a641458d8e051438cc75910591c4638885370e31014e02984fe9ebf0d8c1c6482b80aa13fa3dcc35d06ee1b1c3dc8817105520260ee88089ebb16643c88841100d3d2e0ee8f4a9eb720fc3c74ee39dc631747ad828118c13d6e7718c5d05123d6c6104f4d8b9e08c46394ee384fe07747a68c21007207a42cf8ee29eb705b4617461d8c3a187c2a647998f1e20fc3cc4f4d84fe3d347acc1dd0ba61acc0f4800904f13d5e1b1803d0baa0e227aac72b0e913d4e25e84c118d61dee1b1803d0baa0e2a3acc7590ef51e763c888410f3910b62b3842c8f6f14641ec476b8ed620bc3db4f518d6609ea7a7c62b013a08727a6c29b18ed20262e986b304f600240f447538ea620242cc4f4b84ea09dc004859f03d13d262ae850f0b253d1e3b98f4590921e0a7a1c5e31e053d062f186129e7f13843c388370fd53cf635982a50da53cee02285db03d93ce610882090b92184a79bc09d0a993cd63708349106a20dc3d6458b8ae216342c5872d0a8e111a3e4c8210f913cce2b88515093a164a51dca3b0c022912798c57108fa0fa42244f2f8ae63c4a312c6250ce13cb637f86fd0b713cae78281bf07b7064c01043d587b6139c1ea4f2986c6132c2e8838c8e531ca43a446258c4a188c2a64f278a3205f2792c51902fd3c8e3fc8f21908a1f8a78fc193013d3c762aa819f0afa3c6e3bf88450ff13c661ef83fc8fbb0fc4227420f83ba077c107475d8eba1f7278bc2d902a205f226ec4dd0e3d3c562b9839d07d211ec2244f13873a1132788c6fb0e613c3e2b8848f0abe1642786c6f50e2d3c2e1f484249e13092417c4f078ade063c37581a905eb1c7c0c0c78b100221420bbc18109d605da179c2f50a960bca782c165032206fa781c5c50c253c0631e86450b713bfe187830113f13bf61318471014e043277dc56f030a3bc277cc19503713bde13482c29deb13e42748ef3810e0f5a778c31d1dd13bbe04081789ddb0b640be4eeb8ad2140c2a8857e9dd3056c0d34ee78aa611bc1fe4ee5811e024c2a64ee3826609e2770c0330169) (ReplayFast.packedGroup 6 0x15fa86ec7d10fc9436e2a886c5218543662628f2121af1fe42be50a38aae0dac85184c48ebb10ec344875d104543560b28020a1a7152422750d1817e048a867c5d10711433680d84c2a1970fa422350c98722431e1ef843ca18b14ac21e50c38afa3c8c26350c182ca04e285fc4d51eae0ada85ec62f0e2142de3778730a1571d5c3f6509f812202ea1e2c60107893fee01e85d503d13f7e377872e9fb33dcc2c14fbd9e8a1fdc2c14f7b8dde1cb2795d0af0e593c761ef843a9e2f0f7405083fc9e0f0fa4224484988121532422c64f0875210e3a68760908300b401884ce907f15742c8483787f610ec3eb87ca906b15ac85b482f8a2642aa1bfc4b506fd1e0e2b487828f7317043dc48258aee3caa410c5691e39205e28c909e902715447bd480b8a163e42403c3271e0d20162428fbc900315cc7ef47f58ad23f623f9c5691ff51fc62898f16835315bc0d445838ad2160a136c1db04d907b60ec81ec86e70d741b9437586ba0dd21bbc35d06ed10f62b5843c898f12bc26344c3895e130a2c0c5690b011c7e2b6871e835b15bc0d641a58ade06920d5c56f03551c762b6871c8e4715b439144438ad6110a220c56b088110ee2b5843a887f15ac21f47bf90021efa3a8c82f0ea11fae42087ea8e9b21043a647b590821ed23d3c8410f4d1f4641087d08eeb20843ba47c1906e1f023f4c83710691abe42286ae8f9b21143f4408b908a022a3d4c8450f991e5e42287968a5f2124297475b8f521d6a3f7c7a910251ef63d487bc8ee31fd43b847638fea1d8a3bcc8170ef1166641f8598873720fc1cd474b907e1d2a3b6c83f0ed91bb642186ec8d5f20943574599900a16623f6c80b0b311fae40385988a5f1fc429747e98fe614ba270c7ed09c11f063f584e08f7f1fbc27047678fd213821cdc7bf07351d6e3e0839a81171d9c04540038eb6000a3aac75500051d463a88002a0731bac0c790388af715a42bd50bb82b6069e2b781a68afb15a42be4faf8a22158c7d747218ada1c82778c56f1de13dde2ba8f769f9f15c47e74ff78e823fda844c51921113c4e2428f12a0931bbc824501d83a640727d1c1e31f453fc62ba8ff09feb15c47fa4f3d8ba63cf2404c2a510113d661528f589e2315d478847dd8ae61f720f4c1dd03d10e161b1838487170d8c1c546b989721ae209cc4bb0271165e2b885968b2b15c42ca45938ae2164a2c8c5710b21135625a84d4899f12d426744d3896a134a1fac36707e90e1e1b183869dc3023c770438986c60e22224c57308910ea61b283a8843b078410e444b8ae6112a223c573088d11362b9844c889f15cc22747358aea1cd2396c5750e591cc62ba873098730afc61c427b83c609ea13ec1e304f909e60f1827884eb078c13a427783c609da0dec577037906de2bb81b69df315dc77c41b98aee06e20ddc57703751cbe2ba872e8e6715d4399506b8a2a41aa7dcc6d51f713d860f08f609e9f07847a74f0f8a2a3c3a782c5771e0942e60af8178837f15dc0df50b7834a14ac21e50b5873a121c1ec5011a0221b7a859c707085942c624983d29eef1b5c7bb50af8d9a1b2432b50ad8c724032855c17b02fe052480c4f8f8aee3e3a854c36907a5429e2608be4a0d715c42af848f0b251f1e83587c68fa720043e94fdd8ae23f723e2c3911e320f043e287cca14b15dc0b08195017e0cdc0df50a38fc60efa069c0d301b20082850c1611fe515fe2b4857ea13f127c0418179213b13ec1ec509b87d242662af847d08493dae2b881c51ed5425e22d906ca12b11cc34650938de61bc42dc509189021092847c8370f8d422e31f908aa11b1cdc3778f848937158424d4ff78ac23fda845c6390b7142260b081c1010605e2789c6631e25196e39b86ef0cb5421e377833d209142162b885610e821652841c6e11062211e424856d108d3fbe2b88fee8cb715d432d50819ee61b8283fc6eb0ada0c9438f4f958aaa1bac0c583271f2a136417a507d814e328a83dc1c102c215dc06f812b036e01a403a819107b541e60e081610aee038424681b70a92198c2254ff78ae207247fb50778a161bac1938f949f6b15dc1ce84871f693fb62898fec9e2715dc789507581620082789c0f11e25131625784c4a0e715dc2b08517038a1652838c46f1a3513361ef840086ff13347d7837f0c8d3dc62b78f70a0df0dac767506d87220f0a818c55b206141ae41b881ca0d3073c799506783ba0ac2832c6bb09a11d5e00187f50ead417637a905c9fdb1b447f650638b8616e2268c4b50aca1342830c19907da153282fc49f0255417619c90489dd315bc1948ee8a0b71aec38b5059895e04ec2634fbd873a3ef282bc519010604b4095808d017600dc01983d320ab13ec0bc47b39ade05b473b47778f661dda3ebc8490fad414e2f18670a0a300ac059449b8e82126a7dfc571038a3efa824c5752091413e248842ca09b12bc28381410d8a15642634faf896a3eba825c0a708b204323c7c4b50f1d412639b86610e61207e410881ea08f159c321870ea08b159c3874759896a15943688758a0871eac1a44fed896a15947f650418ace1c5281fc643207b159c38b503b896a3fb281cc32705eb15b417a5037a0361b7a0a9c1530296008281ac601078540ce2b28716a063029c0cf502f8e860d4a816c3e90a9940ae31787169eeb142c77586c51ee9)) (q (ReplayFast.packedGroup 6 0x1cc2944cffb04194a1e042812aa49f071c92752538e86494a8f0c15b030a0ca48f081a6a50b123476650d786d6154478c87a921ad4a0e30886a8a5031bac905527f8a8e109293ec32d032a0bda93dc12b0246105424f917ca4f306540dd527789d613ec1eb5275a3c242ea939c3a501ba1122938c08507a549be2d686d2a477021491d50118e863e123d2d07f0f4a4042936c249037d49ae0c88165037149a624f812ca183064486052678646056c77b818f0f461e2c0d652658a06156423780a70afa20843fc852b0f523c8420090bd098d20463b18810a4c706442a6526188aa497e1ef843ea4833bdc9209144a4bb1bd417b525b8a8e1cc292cc64f0e4143560b390d4908b11a41ef83911089491e2af9246a4af05042ac86c50a0e44c292ac48b0b2d403e0ad900ea4a70cac1aa52519fae13ac7fa524f8662493606f81bca35746ac370524b866206f2924c56b201d491e24b8596a48b15842cb5037a06e130a77bc15b1ded490e2d68646a4831e2c3d150dd8aae0dac86e4ef786463bda91fc2611b7548f61248734a477184424f83d4995732ac1148223046a3322655ccab195a08946ee4cab844208bc65552399d5e184c91bc5a70da548d667782251c7548ce01c92318ba607a2917c03b1ebd48b628f857ea4571c847c5857c878f0f3c1e384fe8bcb179c2f284fe84a3094422452298aa2131a128c251088d489e2e986d2a3ff19b42254fcd8f521002757c5c523fd387e11182291c7936366c6828b1f9936367578e1e9b07360c6c6520ba41615f26c1c28b1b0548962e781e89b7b15448984d8d9b1a36f2911c50724431b142ab9130a43f0dac262521d8dbe486e7b9857c9b1b0a1c6c64d838532360a90cc4890b2d485e290851f05e93abe1438eae8f4b1e944295011864a3bda696c3bb1b9d31f6808907e982f31f460b81031a59485623c8580a427142c41052118aaa0614117819ea41f1cbc39886d5215a195c3678710a22b126c2b084950c8644547c2520d814e0dac6884f0b8c863c2a905c8470fed3c8e791904ca413159c3218424a40f11bc0538820a40b03c478a50bd8d7642f2001c7bd0005480e01a80b2a403025c01051ff8b861c428fec0f1089d47ee3308730a3f314d42c851f785aa0d4a8fad1030fed47ce23f844aa3e30d9c2a651ef8cc21cca8f6d1d90afd47ae39f832f23d3198478851e786560d4a8f2c5510af9478e32f8446a3c33e4c775418183021c828efd1632289477627e81bea3b73bac8ecc323031e475e3fb8f45217547563d187a10f16474e426900aa3a300d40f451cf8c12183c2dc51cd83de08228e5c61b0b711eee3f687bb06e54726307837b07a1471e37d82f6a38b189c2dc5141818e450421f51c384320be2334c0c70349199633486650b7147067d88fa70e1e053c8dfc5cd071146f601091bb8326039c0db51b98c0214342b683df0722193c21d87d90fb60f0c42785250e3946de0c28ee8a36b06140d351b3875213fa81cc15b207144461e9911107b146c606390f0a1bb130c86e8404a35f1f4c42851ad8986406e80d86dca32b180432783c30fb2213488443c38fd2423c3e086e10786055c1659194a3571efc41d514da29a06928d4c3a501de3cc28d3d04b0cf210028d2c5d10709468e1f6842aa2d31aec8b44f1b9e3615fa8b4d16910763e942bf4d33818e34ca8d0c5c70425467e321863f0711467604680b2a3371fa436f51998df61cd28cbc4f907b1465602c817ea327179c78151918dde1c5a8c7c39d088d4636037816302f1462e3f49189859e1b7a8c3c6bb0db946162948400a3071fa436e51819f4a1602856c63f215945fe27484fd02f145f601b8386a2f713f40bd51798a9210a28bbc0370ba20e2a8bac3911e3945ce2a8850308ce0dac86c517181ba00828b7c38b0b9a10a28b6c1bf22d703940758020a1cb11fc1f490e487c70eec36e43e187c60f848554f0b88fe3c2a8b4c2cb0dbd459e3318800a1df0edc2fb83bb21dd45960f78056a2c73e4c2be5161810205da8afc08102fd457622080fd0d19456e27384fb02f93e6605f80fd1f32113a8acc66f089d455e0ab81a4a2ab17547af515389fa05fa8a8c7db0ff9453e0b0817ea29b137c21e514b88aa3c728a4c36907ad451e12182170412079401051458646063c85d51438c9e110421f84df228314ac0d2513f873a12a289ec61b0c8d44ee1b486bb1f4d44e63bf819ea26f13e422751358c86124421285470e2d44ce3ed884f0e4144c681b84c6a25f00dc1c4512d8cc6111a895c43b200e1c72894c4fd0371449e24290f4a24b423c1e051238a8e10aa7cec6ef1f39448619e911f8df61cba88ec7db0f113e7e0278f9ea237424c2a65119883602da82cc6bb20b1445e327871ca22b151c2148425006e0e2a889c55b0efe1ea40cf852b07f944463078f5ea21f00cc059510d9e020fac212510b9e021c5a884c43b220f14a438e5105842e0be2881cf451f12402e8058ee8907f143c41f510185e2153287fc4af07b20f541c783690ece3c8426150fd832a06fa87dc66f08951f8e3f184c2a1f318bc34550f78dd61c7a87ac39d089143ce1f68426a1e30e4421e50ef857e084a876c3eb0a9943ae04680baa1d3038c22550b39f5e0de485950e781c604aa872c6630895438e79184c2a1c315542bf81850fee3d140d250df9f16) (q (ReplayFast.packedGroup 6 0x842219cf3b0c9211449b986a517de2dc429f853d05f6078c13884330036023412b81f1211510ce5f7853d0a7e0bec137826703c60b645b8843326f6046c089821326e22fc2219c5730aee0054219811301e510ce32485730aea15dc5b78257086607ac4a682c911754dce2288f3b05b22fdc5f78b710ae614fc29e853b0aea15c42bb85310d36183430387170d964e4417d937303c616e400d800d06c6109405b811326f94e4616c8bf70a7a14c479d869b0e2e1b2c303860d270a2fbc2b985750ae215dc0f08219048a16e49becb6f086625244a6921711753cee16c937d17ed2df65c2822916f907660ec8f3aa6e313cc27b916497af08a45eb4bab97d608a45d5536d83c208742d7802097f3002c05d4bef868215dc2ba833f17dd2fc601a8020868f2f5c1a38bf097df0b649c24bcb846208845fc8f6117752dc616c8bf517960b649b6834116de4dc49c68bef0a7e14f45b882a327212dc69b8824b04112dbe5b8834716dd2f2e16c8bcaa72315d42bb833f271f091417d4b4ba71e2d541148b4aa71f08d41178b9ea70f08bc5e7536d85b24db45fb537b86824d2a86bc50d21ad4db69bd9385017e0d049b6934b01024d2c2ba8571270d4e3627b84e502f94e1e093869f0e914db61a0938726b64d2c9b686a1040a049a9b6d35b269615d427b857709ca4e0415282ad067e4e249b6538786824d6c9a59387271702049a553898a7a14fc12382faa70f049c3508212a70b2f2c5f7cbcf068e2fba9c1c5a50c8d4e0629e85310e2d4dfe1558712a6fb0d049ad537b85b22fd29bcc2530bde19c29bbc9f7064a28ba9bac95f12e6485c4b753738a7a14ec32c862ca6e3045c9a5536f8d2e4d6a0fac5a903ea00829b1ca5f06d629629aec5750aee4d8c524ca4926ba29929b6c6a5024205f29b4c09726d14dae29884e505460a947d853698ae615dc1208209022e4d1a9b3c707056d4d9638382b0a6a7082c9a9825a97970d141a18bcaa2bf0b648af5363863e15d42bb8317063a295a5fbcbf7068e2faa5facb85068e2e2a5f1cbe3068e2fd29b0c5750aee0cfa524c329064a29229afc04526a14d761918abaa6b715d42b88748a6b315cc2bb808d02224d1a9abc67d0bae180a9aac04926a14d4e2f185730aea186c3488670a6a3177c0f6534f8bb607b29a6c1850aaa067a8f2c50323c94d2e2b8857703a94d263f78794a68f0134079476b8a2e1652164c15b065247541644027804e0dcc3b580ac80ab01540288448a68b1d0c992534380c21ef63de87649ae34d0c6b882971bf54d0e14482871ab53f3e28b81cf1f9d3ef606384631f7a06a29a0c39108b610f299fc461087d4cf649e893b00414cee0e68350a6731acc13c4b1196222c2c22d8b1c960b11b45824f1f88ae11745844b0588c211cc5824b1188aa119c58840e781ce3c7a88dc5672235437628290dca66f142499ac45b0af94cce098809500414cc62848582a30714343009182a65f1184327932ba6561c72996d15108754cae42788510fb63e9421d84d70af92116327913310894ca62898075029e05e2993c50908e6482a992c6212647173c3235321806a02ea98fc89f0c02223a95ec50b257a160a98ec81f0ff94af695e87fca63715942b38f5ea633002c00c80b2a62b13e42749314a62f17342e88710a62b0f5c1e881210951435e23390d6997f32fc6fc823519e14c4e6fb823519dd32fe114822f197d4c462e982ab0da53786988822104523782988cdf1044638d265bd31119d208a465b5311846a08bc6f8530f8ace191438a530da61a379c11a8cdca61b08941118cbea6170adc099827ca613142c236921ca60f006c00680baa60b4c1411482311c054c166f582371cf94c0e9819305126a11b4496530588e6119c4a0530392b224cc22e8948a187140c86153018eee200a97fc1c303714be623e85909feb07447fa4993a5f202ac0528992a5fb1cec97b52fb9936088c64c52f992c602a44f952f785b60d4a97ad16303494bce772910ea5e337e465f82331c35486e90d86e0a5df01ec976c06f00414bae00b8154a5d33b9494a80b2a5cf00cc0aa52e58016003480652e38aba143c2ca52e1814a265a96fc50b0afd1b362b2863f0d9a1c3a96ec51d0af94b6e39887330dae3eea96cc5530af94b5e19a80d2a5ab154c236857ca5a7159426a40ed81da039c01052d18aca133a967c6f50a994b36120820ca597077c0ee820ca59300e426a52c7807200f426752c586f248ea90bc15b0a160ca490b90afa3ea15fa1edd0af07b61a9a961c71507b61c4a960ce95023e33c295fc12b082a048a7ecc50b08e63f647f441db83b2076c16252bd903e1a2a7e6cfcd0ff14aee0f78020a573181c32e86a8a56f0c5485d52b58f121f6c3c3856f018e0e443e0852308794ace3378f10a2731e14053855b22714ac6294843aa55f1fa47f551af87be193c20091af0e3906061948181236d4ab624f861107b14aae0f885f4a5531bbc2a652a789561e3c25452a5889a112c27d92a38a9206fa3c7c5110f1d4a8630f83f4a53f14441ec529d833a338a94dc3b10fcd4a662fb86e0a52f16943095295806600dc26752938c023b7a948c06b01b6048a069d26b01a50f6e37790ad1e5506ee0f7825281a7034c0b3d26b037a06ec0b383daa51f4034399528d81aa036c010528b806a4892333c72f0cce) (ReplayFast.packedGroup 6 0x18d619083491ee21eac29688468c6318d431887ea8fa71f4c4115037859e40da9f9c7391fbd397e1ef8391277d35066f982231c6d34ee69d82231a81390e72186db1cbd4fc610e859d03d14fbe1b284b709fd1a2e31b868aa7d74fac22a8a0ea7db15d425a85650dde3b9285cc513029242e29f5c45308ce2892866c50721994fa606d81ef0256015c1d284a2a7cf080c1e4803ea7c309bc9f053e589d213f477753e399de130464553e182be04e29efcded046e3a228bdc4e922f54f760b18056a7b7036c8b2c3a122c94f6624690e6a0ab139c82a53d78742015a9eac519010e05e280ac50720294f4e238846d08ae26ea3f1c4af0aae1f32033c895112e0082032c7e3077d0006032800100cd0db6234863506da0fea9e8c663231d4f3e3278721200e497a866d0cd0dc54f3616c9160a7970adc15786b304f91f7607487dca793058c0388178a06f14342ab836b0d8a40da9e3c08705b205da9e2c33724f13e767f784e91f394f0e07190f5890e43d29e0c6631e5d4efe375864f22554ef636a82788ebb0e443ae53bb8a2a120c2c953b981c619bc2265287893e4a1a2fec3df0c9e1c84426884f0fd21e843ed881f08761a3434584df09ae0e5c1cc85fd0c620b0c16386df0d5a4ede7ae81eca76b15b47c487e72767149438f53b18916164c27384eb089215240db53af8aae487a97fc555215d44563a091149fd314247f451358ace44d286dc50b21b5428e28290a283eb077c0fa4b11960a2c4278fc4611e3d430e2a890c28d5f12c4357475b86be1d6a1cdc35f0735132e2e884caa5f3157c97c43f182c24bfa073c3f101cd4c860489320900b15d44024fd782c23f5a5f0c50f17c13fd628b8ff4a4670ab491953ad8dd60c6c38f53ab8dea400a9d4c2711f714ac632792b10e454e9e2bd8473274b1ff440f868e9faf070c7eb46578dae1b547dd86570e61317625a8c5ca747116c1c8843a8d3313ec27586110d320f629d0c0870fe120de1ef8836a2bf11bc202915f23c94e7e0ca85770dea159c2a6539d832a06da9cdc3df26813db67b68343068a36b29ccc33325f94e5e096812301c6128a9cac44f09454e4e72a82211d1d4e461958350a35f115c8d7509986c60d9c84c538d8a1e15747d3538b86ce0d9424580e3089149c61b183650a2a127493853898156219a9c3c33306ad4e162498fd0a703021c9b94ed39da63a3433c8ed4a6fb152c38a53098aa64c229bdc49f1fa14dce1b183650a320f5a9b8d2771e494dbe006801b016602ec9b4c49924114d86175854ca6bb1bd438a53598a320d8c1b286111de54d4e1b1813b0a26133a9a5d34b08aa119c497534b9272116c496520986c60d9c9044fcd8aa611541ef8fcd23c9457e3e887fc9fa30d8c1b280831e7714641e94bf786c60d9c2b3864308552fd61b3836523c52fc6483836b122525564a2893706d625523e3c45d20da1f1c3474be381ae0fc42244be18aba133a265c4cb0715188e2f186230b712f5e28b8ff0979f0b541a84ba7854607e40be4ba3818e2e2a5cfc7f71e8a2e2e0ad81a497030e2c2124b7f96fe00345be8b4b173613d45c88b8101224cec0594b7f97362d2c0488b7d170213d45c8835126d24d4c12181ef1ec214f429f82f704e209bc31081e116fe2e2a5cdcb9f044208a45cd4b9f973e088c5da4b9186563d825c0c2d509e92dfe29f853d00564d6412c80910042087413782f696fb2df4114823717c12df65cf8231174d13d627a8b7d16950e3601b85cd07192df627a8b7d05b213d45c08b7f27162e425c9c9a315d611ac5704b9189ee13949a5817e9717084c10485e903de16e401085c5170f00cc15b4b818aea15dc19f935d17212dfe1a382d917462e4c5c081e304de2e1c5bf8020970f02041a384f5015e2e0413382d909ee139410481eb02fe047c5c28b8705922e2a5d1c4f709ca00cc03b817c974307c41044b9385b213d403591cc97030b6427a8b8117ea08fc1048b9302362df25c9c4f526962df25c8cba104522f3a5c5c5730ae215dc52e8a6108aa296a5c3c5730aea15c45808af708aa2bba5c2cbd717452dfe2ba85710aee20b227ac2d909e92dce32e86590b7120b6495891b242e22ca27ac82d09ea4e2c9c644f5905a07940f381dd26960a8c1568b8116e60d8c27a811b022602449b88fd089eb07745bf853d0a7e0bdc9c4836309ea1ae49c086210b7218841b181dd09e613d411f82450bea08148e7812708263d5a5c0c53f0a7a0bec5fb936126ba2f8c5dd4b73855a2dcc5bfcb7f043a18849c04b7f8aea15dc048833f26ba2d6e9c38b5a96e7085c151853d0a7e0bdc416824509ca0ab42988fa703ca07741a385750ae215dc9c59371028e0084495891b1166221c8f08912905b2e145a3822104622e045c88091105a2dcc5c58b8705462dfa5c3cb8504622e445a38221170202444168b7317252dfe5c38bf5047e0aec5bf4b9389ca2e3e27b817a96e72e3c1a3853109ca0aa41558b73099e2e4c2608bf097eb14fc29e82f717e92fde29f853d0aea15dc17d833f17eb4d745e5cbcb179d2fc62ba85710aee2fbe57e8af9242e297a5a3cb85045e2d1a5f1c22516b52dc615182f6886713dc272915e868f0b645fa82d9270a2fdc5b8834126f6046c08f834708662f8c9b7824d04212dbe0f181e105f510ce16c938506824dcc219823f2716)))) (q (q (ReplayFast.packedGroup 6 0x537aa86c7f31dd627daa85c4b313e54a66a8493cd05a254247f6850b0aa615fc3fb8f452a161fe4790813b098a0da43fd87e901060b6480f929924ed542e77d89f6aa1312cc4ee5167a2ce2a06540830305fe2782540ca81061a27c210fc0f520921cdc330865b1b9236ec6ec93e502e230c4000875f1eb64d7c6cb823f03ee087c6d451679fda459ca84830323b62842a84cabf13e212c47755167a2ce2b02a83c5610e8212842cb53f386723fc427493f2aa0b18443a45503861627a2a80c25f14613c1e24f8f070cb553fe169850b063a534414594cea7730e749dc53ab83c60784179529b806e4c5c7af50338da240ca85fc565217d459e1818a128c9b15943688f0d0d3e4eaa259c7f309631fdc7a28efa875b0eb4a66929b10610dbe0719166819345d421e84b109660db41df864d0c960324065836ea9fb048c09d80a1269953ee02c813b02ed0eb628384af0dba52a4418883b0fce3e941d6857ca9f349cc41450cda0aa05dc1e982cb219953de27e81631052451aa7ac0d502550f061c88453078153ce85c8020a8eb06b41ee83df017e43d45795157817e455a3efc7df0f1a06921b7c36f21553c1e27c84e90c2251d2566c5630a992b0e2408f06957b2af4239845b15992af655e8461158553c6040812ca9df4a3409154ed80ee048aa75c129025a03540268020a9d33d749a854e785b23db2916d22d0e3d4f860cb93e0a9cb0354091516fa2de109aa71c07b029a05da7b8c31d02b63dc2a70c4971e9145ee16c917aa20b441401047998d8e1e643014f6f89022f8a3cec499085909b616c83391edd06360c680490bb609b43ce81eca19b0da486654df8356537605f812a8e5b4a5405a43818702210494a92c7007d162e2c5865f091214d429b844709f21cb28bac45322e9536e276854ca9b311f42c954d78a2e164a892d1250ff5533e0ad94cea9ab16e431d94d387d6086431654cf85861e8c7d2878b299d5346a42883110763d147d294cf9de214842bf532d8722116c99654cd8a164872a5dc15b2975532e26c86dea9930f742005149871e4522863c455218d531e8dc8af0a98b0a2c36f54c3859e2a52a60c36b230952d619094b4a97f0b3c4c354bd952640dc57154bb872246aa8d6c55706d618048d654b9859e2a4aa4dc3df2935461628385570985451e37d83392332451c17c47ad8f5a13648c247ad86321eb2a31c7e10fca3e243e894630e3d52de6788c5b01ee352aa5ac63509b21eb2a59c15b0c6942a622890a8a3370b2c8cd43858b9a0e128d6c50d235944461ce8487222152c636786cb0b7152be2fb94ad8dba1a3c35d862f1e1952ae286855706d6130c36d83be9eef3ddc30954a98a0e46b2a53c2930db9529612f868aa30f17dc8c347d588e202a43ea9490a94714542418590a9431beca04949f85f20fd631583f4a93b116478c549b88b210f28d8c46b07be46c23d6c7ad0691526639e91e9867247a27a9c50f1ea5525e28a839d09060f4a638c36518e11f5608687770fa952563ad8794a43f155c90f8f2110663faaa49d38d227746fc38b47698ed21d82371c7e9211e1b8c89d83be889b0e74226549188e202a4a47c6370801162e39e865f091248642c58590a91b136c3e6548b87be115c1fd54898c221a92a43c48b1e91521616886dea907170c309548187be1f8aa3fc6ef0e6e505c32d547d8d9e1b2c7cb547b810a049aa3cc4871e5d51de2fb860115c2121c288839d28eb02141ec547387be1f5c29784db1e3951c6a388ab706422b5aa38c319064e2c02a37c2971c0117be2f78210a8db16a42d986d927dd51ae2d185ab0c2551a62d085a90c25519e2f28612a8cb168c2d581df03ba184c10554638a520ff2a30c31521ed49a60419268a8bf0b6c1ac545d9f121c82a2dc3cb0792084c8aac03d22a941be300906ea3430e1c1c28f5700624682a2cc6950e59515e98b8384a8ab18dc3475453a3aa0ca4161545183ca0adaa27c48721cd513601c9224a6174c2c158544b8b4616c432354498d6a1b62a23c63704c202a46755445a6723f1aa21c70719dd490e2cf9242a88308a470d543b8c420872202c213239e50ea1ffc3ff0a3a1012a1fc32306522b5aa1ec0db03de095a85fc6d1217d398e1448e62a877084c10485e91e0550e609982f6a86f0b6c1a85435818e10f2272c4e50a9950ce2e585cd09a950c6283850d162550be1d083d8a70f1cfc9c3542d88aa4b62a15c091016d50a60718128a3a71e1c8e954279c7a08a46f35425874a113aa11c6ef0e295086246866321d131762b9839d18b9506616a9418a83f025c12d444d8fba1134a0ec0ef00414f0628585530d8a438a10fc21f1b1d121624293c0a8371d0c80154198e86479a721ce431cb1505e8568714a7a312149e854158dd611bc905541388aa2bd289fc3d7227e0f52a08c1a5017e113aa00c55308ce5002a07c39d17c550361b58ecca1c7119c1b590e30af9502e225844f073a12b2a04c5750df63cdc17c50bf9f62144485f526f8b3a49baa03c1dd055d26be23389aea80b0b3c7ba54038bee08421bfc7170a220dfaa00c3bb08094ffe09d93aea7fb079c15b53fb864e4a029f4c06b27d1416e317905aa7f321040bc53f7863e0c5c52b47ada3361eb29fac3df018e069488e843ca30b063c18c8f709037206440d8f890f521c7c423c51f2309) (ReplayFast.packedGroup 6 0x76c8938a09233e141c257856f13fe020c28c8a01140e27bc2ab846d031e056c19192d90fee1fe43fd87fd1e8a1f9c79087e9103e06b41c7921f245b17dc1eb93cd06d204ec262521f83b6020c28c8a010a0e3fb437082cb29c6444450184390c6e1a22893c1db233e141c90f8a0b224e4f84441888720ae27fa893d19f0ade27fc5008a0713de155c0c786eb27f641fc22a884b14061f8c07183dd224d487e0ed8fed0cb613a427c89ff0106127c1ec83d322fe182c917519f9fda28128c6c60122e3529c370516786122ae28a5c309156d44360509508a19f18bc3a48714a12b4bfc54a4077825604a403b86cd9dca02ea32bc6ef0e6e1b3432b50818ace124c0428faf06f21b241ea8609221a473a810c7c10ff51cbe7d884d50a223d5a32bc6570e5d375e86881a49b8f11cc2368ada89971bbc39b84ca9b83116c57a420fa8d6083a615c5cd1ebd228e6d482271bad22260ed950714112116289918d099e0e0c01041db861e076a3d1c6bb290904ce099864b807205521d7c36b127d09ae810934c843f3d6c0f641db843e14341d78c2b1b8e1e8c422827f05a6540c2b08fcf0a2e164c18e84510916056c7f588310f3e0b0c13581db144228641c893b483b7056c7f588310f3e0b1c0ed88390f9220cc3d48f890c0214343259083276a1c8428f85290dd20d7c1b6c39507260db4a74464b8c0214342b788a3111228a429385250a36148ca39906d06da192c2ef8f5d26bd211610f83af18561e8c6e390810ac23f3c28b8593063a122c42282d11b8121164f689e3108a27926e0c5610a2e087c1d78c2b1b8e0c747e785710f46020428683ab03423fb416c93cd29c6051c0bf813b09e2058c6e0833f0dea5254a3280670042487c4485081985627a416882d91856087c1d78dc72a311e8e6e3850d0ade28c451a85611f9e145c1908a1f0b26122c0ad82d1144e0e449da87a310621f84161948521020a2c4f550819fda4f349ff8a2c9b8f2f5c5188dc72a05411e04090b90a2615945eb9397252a542c0b193e89b8f18045eb8899113614342b78fed05b24f34a718147145604ec257815b05a246ac90f838f07222874512848107d22f8c6e2d171089130ae16894ff043e3f6404083af043e14344f58fed05b24f345168c2b02763bac2a887f90ff63c843f484c507761b821d7c2d1075d365635d826d8ace09b25f5c5650dea4ed441886df17131aec3dfcfa71f6200ec8cf87168f471e8c3d087bf109a4eca265c49907b6411a1d7d507043e14341d784cb1712417451989e902b6474ca2987e929892e2626580812a0e087c286856f05b237245c4815b0e6e28cc8e993d90f820e4451244cb875e087c82e84cb210117f6418922d1075132e0408fed05b2539c6e48dad18562fac1088dc504960eec93d8dc2875f541c2fe83af253227e21d7c5fd2102020410f83ab0ade1bbc39b8b951862196c27493e5075e373c01d84cb233e411c3878565070d0ebe28683b907760ebc99883c30ff517f60d082d91b921cdc2fe833f1b812fae34d82311b8d2e36300909491af133c8678fb0911b0e4499887f70fae452a444c50d0ade52ec51445fd86320c844fe426d8c863c3210fc30f043e145c2b0859309161144799950717ae3f3c444888d142e28545068a0f063a0b4412f85fc843f15bc8b386f504da020c28c8b8d043e0c746ca82d117d60614a8b88d702b63bec8e98f7105ea0c343c687e90a4a2a9442985070e421b843e0867d071e4ab4a8748d791ae540404184b50aca42e4a8a905f0e922e5ca1c94950041235e18688d6aa030c3446c549581aa3b94091526981061844965905e97d709b45c69167043e3654168831d0dea15bc51989e902b62fac51584af0a0e40544188f450f3e3e243f382c70e3e1c8402585e10a5a06b421c949526a92fae04184b50aca42e4a8a8beaa0bf1464041928724d24ab40468c7097d7226444d80832872008406a905f02461d24772950117d554663a48dc8aa2f0c345555513804220a4772854d0132049282bc083093e417c09680d501b641d482b53e1828e4f8210fc30f043d543e1868aa8aa17159425a85750dea20a4010854d27da026409154e58106159485c951529ca0082a1cc0832a15087e5c6916705a20c7410f83392a0236ba5c6c26d171a12cc6ca9081a42e53fc4f64f6d8a16543a6cac2d10106146416c901f1b9213ec9568748971b12cc168916704da544c7b6850b0a32020c5c6901f02ee13ec0af8155007649dc1e985f708a242042c14b8da2ce09b4a898f6d0106142c19c9439171a00cc096812308a202fc2c187f71e8a056c18e81aa971b459c13683390a16146404180f50ade4f9477790552332055ca8b831d171a30b46ca8001008a1d7c7ad81ed03b217848d5551783fa093c1eb8037024550e637a951702aa04c4a1c55178a16146437a93c9063a533ca7f826710f221ec41482f69edb0b6419c8f6ca9cb4fb4a725513a2ce4174a8955158a32053c1c055139fda0ce4a7f89eb063a097c6d7426d84da54461878a12aa1f1eac3d7922d9f123e94916426d84da12cc90b8a1684db459c13694ff09662782a86c2310801542e0b193daaa13048c09680bf08a210f28b3d1671dfd4a6617f89e8a2cf459c1809298a9bf055c16c901ea53353fc04195091fda4a64a8687f71e8a542c249831d02b6)) (q (ReplayFast.packedGroup 6 0x222450591b91405205e37785130aca205a440c5130aca3fb45488a8b17ae541c7998f49152a2a4c5448451091646e454643db83b60f6c4828881280a2ba2440c90507b615e42ef83b30a16076c2338553278215f43fd82cf0fd23fac57d8f1d11024bfc5024f1d8a1615f43fb879f1dee417455a4c6b830a42ea482c3db0af2177c1d583b30a16076c2b78a8b151e119c2a984af22e60dac0ad857d02761fdc3fd87e70fd20e44546808122c20b2c7f586e1297a0ed42468c6b22fa04b23dfcf231dd50f6e2bc85df07560ecc28581db0f7e241c4828a8b059e28042aa8fd915da0f6c97f8aee8f7f15e42ef83ab0a16076c23385530afa1fec3f48f1d1eba3e048b886010f7e42bc58147bf83b649ec37a85130a163cac2b287be9f03142c8578a0a9ebb142c2a985790bbe119c2be8f1d03b61fec3f487f71e8a0eac7ae918d1246247c82392989ebb15e42ef850b0aa6119c2be87fb1e3a1bbc2b287e90a260eac39b91c11e571aec8c44f1d83b615e41d985df0fee3d141d5850b119e23444ef914514fe4254783d05d208d205e39b8f2b2381177e1d981db0bbe2bac5488a07102e221657c850702820b3c910481783b6177c5758a070ab606147838b0115c2146404183b31522245c48d84b50aca42e4a8a815b06521e9455b86f520be1d2457f93d910621f2c40b84d7110a3c5c5798573090e50e4a894f178c9e44cc78e48858a32020c48b891b08a2115c5798573216a544c0b180dd203e07f49eb4817859e15948c486e10d7651dc7d3870f15e60da4317948a8bbf3c1c0ed850b22763c5c2ef850b0766076c2a98817212a15fc3fd87e925fe220240bc5530766177c40b81db0a162824236857d0ff61fa44ef82cf22d1220657e94c32029205e041849f24764a1c30894f1102e0e3491786a50baa093c10645df8a16076c78b81db010642e428583b30aa6454c3a485df24f615fc37a87fb0fd2425480086bb26721b7c1408dbe8bbf154c2858a0908da15f43fb87fb0f3e3e243f48a0b13be2214440815b06520b3c7c09189276a0b1c39086e90dce1b0c02593510bbe3d728a9c5652a2a020c85c9268a277142c0ed8ae51f534bfc4ff4f078766076c7838aeb15c22a4450382cf1f522be4283814124413ea60ed83b301062a4448b891b0aca42e4a8a943900423ea49f68ab721a2499a7d4c9171236542a783c0810766076c7838adb15160b3c7d48f7515d13ea6482890728725392783c50b0766076c2a98f072276455c8a981850afe1fdc3fc8f450efe3ea409d919e9f53154c285857f0ff61fa43fc87a90fee3d1428c81db22c24f541658157034a02fc37085f724ee42d41b49057245a40547d48af0a45b2a347d4cfa91e31454e1d981db141211b4916813b22a62812916c50b0aa611b42be87fb0fd2076c8b082cb13be45a680a8a04a2af2a245718adf059e1b14984513b83b60ecc78385530a161bbc89d9157027645a40c2857f0fee1fe47a2877f233f4d340508123171702fc5c55169a1721594a8a85530a160ecc0ed8a09110e277c441846d0afa1fdc3cf8ef713de50e4a8551578aca144c2a9850b22c245a47d8513b8a2615945448ae3059e4c2435d8fa71f6200ec89d5153a1b6277a888c3071571415e23694129e0f154c28581db1e0e240447e8a89059e0f6c56f9221028227fa1edc7370dde159428991c10d760f6c22894cc8767454c82b81db22222bac7f68af906d60ecc1d5874905b2538c1c38dcea2a7076c8888a07030a0ecc5808fed15f22bac82b850d02b60ca49e6813b275e1f84400cf451f124ed40d68721071e0e4405f864910022bca78bcaef25fe28021d9c08103b63fb48888af920ae2bac1d98aff08d21804503836b0ab614341d593cd02764ebc85187e5071e0e443e88af301c63c5a893c4e922a53c5e33793971e2e113a1d9c0810e6e076c82b911102b62bac7f68af906d612bc28683ab0ade0b649e691a1027631bc9d787e10fce0e441d9928515e5444682b850d222206142aa857f0fee3d140ad81a5017e02042aa850d0afe1fe43bf919ea223415c7f681db279a04ec50091731409415e7f681db224e06148ab922d010614649d98aeb15f22c042ad85070652056c82b874915fe4f643f0881905b24f34a71901f0276444426384c515e61aec1b484570c9e1c4493b862f0bee1a229eccf451f1206b439080bf0c92193ca3c8af2a0af020c28c89171236487c82b53b383b63fb48939157245a4ecc37a81850a1615542bf87f71e8a4bfc85d892712560c5416c93d8a76706142b7927b15d651c457c8b01156e1bac83f815b109621443f1878b28e949ee28585550afe1fdc7a292ff228a2aea8abd12703b648b40418519243e4ecc8ab891b122e49ea9ecc0830a32487c80f817702c60534882c829220949ee16c927aa767076c8ab914aa43f057c0a38178a2af142c2aa857f0fee1fe47a2877f030a0b6490f9157203d4a668a28ab8a45b449c0c28fed03b62b8456f8eeb0fee1fe47a2877f02b6069405f921f8102467ea7e93cca24f3fb40ed856f233e12bc28391271412487c5008a0713fe155c23680830a324b643fb87f90ff63e2479087e902b61f9c1c7922d0dc24a641658a0b29c60ca43909111255b193c501522d8a32020c283922ca533076c041888711064f8437082cb24f7538ca7b901ea43f) (q (ReplayFast.packedGroup 6 0x6142aa836d0afa02840ad87f71e8a375a361c0d7075a0f6c06a81db22c20b2c7ec84cb8996282206bc3ad07b60354286803b0ace076c2b7851321721b0c09d814f0f421f8c44388830dc612041f49273004202bc06b47e383b600ec06a850d075a42e42b786c30276053c3d08513030a15541b6857d01421fdc3fd8f450fc64abc165817f02ae375a3f1c923123e53ba371c50d0ade28244ef8a0302b6180416783910dc646ac3fd851b0af51e86228847308662824491891f07d20db493980a10042035e06b81248d8742e4289856722c241547778fb3099e0b2c0ab86bb06c61b0ca66855511061e847b788448f4314345048a030c020e4490e851b23551b0e28984cf06c611442398433123e2f8c42244cb95261efc57d44c79412277c502847321b510ce2398dc0875b0354286803b093204ac05f83ad030a15545cf857e875b0f6c06a850d03b615bc4ef815b059e10cc50284af0aa21b141d690148867076c01d8499025602fc1ed89df24ce27bc167815b110653c405880af2412035428683ab0a2642e42658021141603741948a0307222faa1edc08100763fb406a850d0ace3f3c0ed84331236245c57c8a070ab2131c57f860105b24f34a71813b028e09ac35d83db251a048c20d8f0d22950f6e7e7891712360eac81183da898f076c01d8fcf0866281c0c28fed15f215640ad80d50a1a159c321908d16020ca49e687a102761f8426383090d763c3455b443381aa14341d581db08661b0c2aa857f0ff21dfc9e6813b028e05349a680a105b2083c908823b0766248ca7746c380763fb406a850d03b615bc4438a05110628240ad84af0aa215ec3fb87e7071e0e4450182d9279a538c24083e917c6051c6e244338076126409681db0076423432180d50a1a159c05084330aaa49ec1b6857f1e1a04ec3fd86bb233605da219c03b016202bc0ed849924123fb406a850d0ade2814441815b095e15449e68147004204ac06e8a030722408499b43b38c024e9a1b6c5551e364d32135d01b098d035601d8fcf03b60db41358083092603541d98a9115f21b14283918910663c8482686c28767035401d826b0926020c1b68fcf03b6142c36181850aaa15fc3fb87f91e8a1dfc1d9813b269a02845c581248767020c9ea815729ba069206ac03b04d6124c9c2851901063f3c0ed921f0866245c1d981db00763f3c0418519122e487c2499385279241541e9837d004202bc06a8124886710cc0c2826b010600ec249850b0aaa15fc3fb87f91e8a1dfc9e6813b269a028409280bf29be0692219c26b0106146490f803b09264e140ed8883279a0ece0a682d90866407c27884fb02c60f648e480210c120fb4057911b012a0492135c36d00763f3c0ed8ae115be0ecc0ed815b00763f3c570836d15be27fc0c28eeb01024f343fb87f902763d143bf826b03491f3e2308adc8d8714642b789df140a281c36282cf02b6141c2a8913121fe04ec2fb90cc8bbf0b64a7143db80420fb4057916e87672a243df89fe86db00ec7e781db1fda144c1b683b301064e142498faf06f21aec1e99081073a245c467891f1212220c28582cf08c2155490e43b38a263fb401d85671f9e076c5708a890a16056c4ff81850aaa15fc04087f70ff63d143f481a5231202fc35d92bf1f4d0db601d92c503b600ec1b68fcf15c22b942858fa886db126490484cb258a23f201dc1db0ade0f6c01d836d0a1a0ecc5758ae90ac2145c5eb95070b2612bc5778aed08a2122c573839123290ece1b6803b03b60ecc2b0851717ae541c2c984510916177c81b8afd298e2bea2efc3b30a2e0db45eb85610b26114424588890ab606140ed850d00761b0c30080810bbe46e45468af1279a0dac0ad832902764ebc3f094631e8a028486881ac8bbf2a5457e8af70bbe4f32361c3b30ac2145c2c9848b03b62f5ca83836d0a1a00ec57d8b0315ea2a4c194815b07224ed43f093ff27990ece1ed803b03b60ecc5488885140d177e1c8813b2145136e36291ac86db00ec0ed856f0bbe15c42b0851717ae541c799859315ca2b8c56d890111fa2b7c228848b15ba27fc32783df030a0ca49e78721017e212c79087e3209a1b943758a89155e4f8404082d929c605fc09180c989e2058c7f1403b87b6076c44084db00762bac5eb95071e920b3c5778aed08a2122c19492af15ce1f644268391256100ee26d81db07b6220428986c306da2f5c7a48451091622242ad803b106220cc41c87e90f521f248e987d70a1a24a44928b0315ee1f3c300839107be032201dcbd71fda200401d82cf1fd500ee28683ab02b646243d286bb15724e347a986f500762412400d4c31fd62c0a3e7c56f201e2bda1b6c6c307b6136c28683ab03b6220448a8919140e2bfc2ad860102b60b3c37092af106221343e7879f1dee2adc4008b010652420c9da8721058e14a437486e706d9200648b891b1e0d1b0e1ed84db0a1a0eac0ed88810a261594a838a07030a056c3618b0106521e9455b86f50f4220c45c491888f43143440046c383b60f6ca8389171236136c1d585650dde205c39b941689b7076c1ed88810aca15bc2ef8bd72a0e3ccc7a48ae515c62b6c47d88ff08a2122c19489ff02b60b3c56e8f17030a156c32783df09ae136c1cb83990e42212c42687cd0fd21e8437486e723120b1c36193b6920b1594a49488983b6) (ReplayFast.packedGroup 6 0x116c4d5498b93162652876d0ed0b714ebe23e8782931725b4183898aa72f469c3fb50df8a16437c9d6407182c601c4792538fa01a3dea8eed1dd0e69445627884bb0a8206fc2128429006e45aa2e8c4950c861d042b087150e2244542a385d09ddb0c3c4b648d789e2138c77640d58a120e4406a48419082235a3ddc35d0f754d46195821c9bfb50cc26a8fb10842144489745c78b8e0e2a6b9cae108be2bca143cdfd052e0a641438d729bfb4d44144829b1bf94d466ac828b1ab94c0635886b505694bd624e85150b211dae0e7876aa5d31464638802100e20f4a96ec191036d4b160e8876a898f1f5c7a28185098d1f7e24587de9bff058c0e080d9036d1c6604185190ac60de43c784932a2a0f4c0a48c71015e43ca363c12f09821ab40a187190d8d011e02380629aeb44fc2564d5f9aea357c1448dfe9aeb0a5c1438d7487df0fbc22752bf8262066a95ac64f234d4ac62a885530aaa286a94cc55324354a1e0ee81df05b6082290dc50b24354a162aa934d0efe1fe42c0527b830a142c2aa92f4a4db142c8704fff839a020c7ff526983923cca933c46f0152450488fd30102191ef619d8195223e3c4427e926c86e716f41dd80010f7a0dca927c33525f93dce28586010af63dcc36e402d82fe05ec026802d26650d5e1988356a4973a7436d8ea6a45f48bc74e867b1d2948be33f867d1dad48b605490d6a45305840e1924aa443144c0a793f8a43f1acc13b521d82c2493a0d6c18f02b60c8c0d652118086008c07b8060997316f40ec83730f6a1e42656ccb9195947eea0f821c9e13065437d8f08a077144c81d43818a220e02754c629043938067008dfd051e3aa2700c281050e38028f9d1b31f164eb28d9c50b0b05469e3eb8f89087d32e61148237046a33aa656ccb9046208ec6564cb99be608bc65c519b8be246ca8a1c6ef0ac21ce438943db8fae3d141ed447b9e2a02fc131847aa283154c803c46f0b0110ee40c88230fae3e942c085830a3a135c21d4817868200ea21fd107087d1f7e070919b039214d429c844909f606da399c6631b81137e39f87328887110c38f884d10a21f043c585270359110e29685251e7e06b20d5c463102e1fdc8a09142835306ac0d484df0a5614b422190070e4506961ef8459018e156c0538185034a1f7c3c287890f521dd48d351f187760dca6bbc0f51e2e2b8423b8afe9ab735dc14c8d5aa3df155440551e38aaa15fa8e4c15709f65042840c0ef2101470655d864f1571205e3eb8f45102d46e63ed84d70881450e2c085830a3a450a88ed0370fee44728b2c07322c946ae04293da9f3b1ce47ce519f863a4fda8cdc1c9276141561999054a32b140c9144beb8a062faa8c6c50b2861461628293ae878714341e1518188ae46e28aec46522b93e6607f8f98a2d312d4974515788be4ad26dec5071b791f1622987c48e670ccc82a866123de1be435386412019195689b87328c5b0fac3164633872618cc32a51538c9e517223dc10d014211ea898c15b05e9447606384632262160c290851d09ae06a488e9434a29b4e3c17b514389b21f7a8a0c5210b011f7e06387df087d44ee3379124a1f3440c87c513388ea4cc2898c4630b0240dc3fb48358d421a6c216443d88c6031c28487f507221fdc21e87d71069449619c91988fbb0e8c3ee50f98fee16027c9cf930b0143462e490cd807207a2862c1f1042142e6919944d0e2d351664281031a89404637a9010a16b12ec25c8278a14713b422450958cde3702840c3e928491f3e78a8a8c88671f3c2198ae28f9f11cc3e7505f85aa4ff282ac73f23f5413e8c08850a08f2f442a645d18ba2109281bc7d71e8a031c0d581a909be4312816c087201d17f628585fca04308a470a501f890e4ee248cc2d91231406e8c2905b07f5182e243940e8c0b182c30243c586d60f1280ac0352855403e28c927702f93c8e37a8f0d0d3e1c4a0c6d4ff03190ec63248f22831b0ec40c646058c0a16e2802c2d1063a0d227f2c0bf2681027e1f6809e922b12dc8f8465f8cbe24527f1c25d02193ea64ca80c715913e0623c85829edf266c7aec46315b93c5e78b899b08f22b8a791c6010d113c7623a845b133d3c6e34f94589e2f11d423989a49e0f190c8274ef78c8612442124eef89721b4a357c6af2155375e0f194069b8b01c47934dc181c61e66240878387d2112a28dc6c523110ec6168850b02b60c743c1825f0691063628594d105a20c74a6786ad02b615bc0c6857f1dd6160c290851b1de21e1c3f487c10dc20ec42dd85d90f310636168831d02b61fdc3fd8f450f3e1fa48a28ef103560b1c0c686e097d715442614be3897612e413e4b8b87d2536c2274b8983de4f72580c6e50e2d24660438f26922b0fa48f949058ae640b21c1c383099d22261f493d0910b031c8a1488181d25072407c60306e61ed44074817818e205a422c26128a91a2e130868a88f70fa423d87e30852192487c4817a282137c220480184c21a3a3f1c3e908f6463a3d0c3390ccd1b8e36294c0887b1e247a287db0fee4b7421e46c388c6154c2be87f71e8a1f5c26344cb8b723cb47f244c787be0f6e063914c875b12348f141db8c0a0f5201dc0810075035e2b3900481ab116c8929336807700ec7e781db01aa0f6c5488311140d03561ed80d50a1a076c1d680d70d8604ec26584c708e6))))) (q (q (q (ReplayFast.packedGroup 6 0x242a46ac893129a242c7f688d49fa3224c47588bb034e252428b894d121642144a59459276a098c43448eb91d6069c4a48dc38a2e05842b8946c91d7069c4a4851711d607147f848eb834e2524449894d12160d8c475894717c2054446a48eb834e25244a6890b112622ec77d87870fd215c428382d10ac21ce4377947520123f2246ac30d11a9069e4a6890b1126069c18188ea834f224c37a81a70a6222ec4a684b3121514c62bb81951229069e4a6890b11261fcc3fd87e90ff23c843fb8f450a16159c2b28947209a23540d3853111760b44a4284c105b20d8c006801b1b8606740e080b519f514c64a68efb1215069e4a6890b11261fcc3fc8f210aca251c2bc85671272069c29887fb0fd21fdc7a2850b230a24bc28c93ef1fa23bec45d4fd1929a242c1b185b30b521b6416890a10dc217dc82e9314929b3f44197894d1fae3fd445d921712913f467e88ff512913f464758fd1129a202c2aa88929fa33f4446a88eb249e4bf4377873b11760c54801818f24ea251a7e8cfd111d5401ea3194649fa30c1c44941a7929215540ab8161117606140d38869200e533c18e832312160cbc47541a787ee25247e894d10fee3d148a281a71de223aca67832f121553462c089489fa311447e8934aa00f055c44991b51e8a1fdc1fb800d003603d405a94d10ab6401c4a454d182ae44e409d80a706c62f844a3814111aa5344650836b278e24baa68c1d1061e242a89cc185227246d2a67c3291299425e284909680f301e40964b2f938e29f40638b2ea23f447c2be537d8a724df2a63c5651f4d45762af8590a13b047c05c49b7815602944db506d8ac21642814cf250a3242727c5c3dd0c92502a601d15d20d91f0e07c8c028ecf0b5c0a8902889c31bac38f8f8b25bd0f062298391095e155c1b587670fce13843d487c30fb60f026ecc64f1bb153162b38904a72f11843279396a98706dc2a48fb4a98307247ce54bd83924fdaa5dc74506b1420e3009082a94f098c9da54238e72508a821c263063e454c821549587b20f541be8c70a2130e4422e864f2211524e07890e4a91b1d047ee47ff8a921092161c7ff0585162e39e858a9b7b1b141678dbca76b0b449da51d582c207047e142c782b64754163548b88ca0c840d454778f9610029dfc161275f037c0db52c7a77e523442541a98c9e4ebc06381a887830f0402c910ca58b157c96249bfa58e48c2009c013003203cc4df519b9056466a032c50506d6114c1c88064a4c712ec93145c78162171a785c5671e15310627e8ef5010e3104793479b8de21e6c9215129839a405a725c0251c953e8624984288f8b0dac3e24335866a41547d0854b225151d600d801f0336245292ac1d324a949160e792448f7b1ef46a854738a1a455a961c5650dde4b0a7a6c0371e9916fe2df86c6a8e3144c7d3546b844e51aaa37c563259151ae1188d98a8cb35fc1138d8aa8c708dc1118da4a8bb089411a8d7e8d5b286c054802c828b02e40a2822f0442326a0a2c0b91b32089464e412f898200a409786ad051a05123dcc4c100521ab414687b8a8b3073c01d51bda2d62092765c30f1441129e0b085df05b24f5c0bf817b094e01bc0a391bc98eb31d41dd8ecaa75f1e3442987890fb6031c327843ea3f3145424191f9231d3dfe9d786490e41137642587850dd613747bf52c9807a4b22a2ac1d5286b058487e5433a1aa13fa886c39107be443478c54318722117c2205397a72e4792a12c50b08b62f1c9a087d70fb61fdc427857d0a3e1c7a5e3c50b0a5214749054baf97922f1c15d8baea83f0c741918ab8a20f441c9d1525b832a1532880c2ef2201195692d8654a4a3072c92843818aca0e02a0ec55f08fa109aa0bc45f21e1504e2ad80a7293950462b2854ca73b05840e0939ca81f058419b90fca80f159c5c54dcb87560dac2358ca322fa372aa02c07b02f94ffe0178176a7fb0c5499d53f9a23e16029fbc0df27894fb618a916ca7d313e41e951f18a9214e4249837d0162109a768c2a31f45392e2de91f09aa3065437d833b05f1307660e8d5098f331e476f83bb1da1307660e83bb1a9d312672583bb18914f962b1837908494f6e19e80f10e6a151c2a5844f09f606fa9ecd0b50a994f5e16c93cf810e3c929e4cf4f0c4202f410e53b9842608440f281ef22094ede2548faf09554ed60c28f70a767078c0f082fc87f70fec33a83bea76305840db51f78e56095a776c25d10e1014602882549bf70b3c4684d5b993a03dc61449c19cf639fc33a8e7c937f077c0f082568193057c06449b9832606da4d0c0b90ace3b924becd5b053651ba14cc2991bf525b61458e0082eb0704850416982ea05a427f486d9f121c72016ceed134200b443689c1065f0cbc97e486d90da00b477689a10ac225b2436ceed134200b4436896d937e142c7eb897d25fe25b2436ceed134221b496249ab865647da4cac06f03de4f7412d85ed1e7121b677689a110da1d144df498b8abe5362436ceed134200b47eb897d0a1625b497f873b138121ae9a882fa805b3bb44d0802d137e21ac3a2945e90d73bb44d0802d03a226fa1aac33106a900b6435802d13823bb419989a090d73bb44d0802d25fa2702016c98b1dda268416b8995064a1bac77689a110da21ac4b68f950aaa25f419881c302c20fc40de802d01e2140428c89b92416) (ReplayFast.packedGroup 6 0x3b26130868c9d670c3c4594e399fea3756459830f10ed372e22c845310c9353e2b88367096e15849674d33a8d636da642c87f014e23a262fc0831e4d2fde04183d692930c8488e49378aa60f7c99548d38d2a1a4c68d80f91d2922e6401877702151fd6a2a93c487b7193c8834335839e2f5a171c2e3034e0cd41ed8309113e11843fa87f723651fd67a28f89097a2294927914510ed1cfe28c836306ca021c1e943c18aea0f0225ec6eb222d0fe628591d923c50f6e71c830911350f0692794da86ab317c1448c22866b0b8c0d3833526f60d5428583c1111e116c1ed88a507f24fec90e887687f3154c9b4889087b7073416d938687830d5419a82e3034e0f041fc85550a164dec1ed88cb126e451422d916287b7155428586eb1f2a22d422d8bf724150f06927937b07820f6c18388a887b71554285914524823d1446987f726690f060e682d7270d0d5617183351c72069c90e88c102b64dec499850d039a15ac9b4893f078225449208fed11b10cd617183551c720cd41ed893f10de069c46080c7097a201c4ad44bd85ba375219ac3db05c6069c19a83f9097a0c5497e8bf7097b118c28582dd097a15542be87f7206e22e46ea9281119512f64a4850b1f7a21da1fcc2e306ab1d0c17181c306a90cd617183db10ce0fe442e81c3066a21cc8f7885886af1d0c1ab43358e7e0cd21fcc8590aaa0b740d090771baa21ca1edd35907ee38e417181a70036005425284bd0386252407983db10ee217445a88c1014e435c75988be87b7003400d83f7016a0f7c1b1900908b2031c1ed8c851a9e1fdc1fc80a7111e1fd444d44bd87ee38e425281a706c6006c00a8ec9097a06840798d3310de219422a8fda897b3b2425e83f71c72129417181a70e8640948718877116a029c6e550e385c641f63a18354a04b0d8c437886508aa5032764c3f71c72129476481a7003600540d080f31a66402642c886f0aaa142c22a91de9a6711646994ec9834e38e41fb84a51d66003400d83f7016a254444b802d08aa41f2759ce39034e0d8c2898565099e04ec764885d08b23aca764c2e30aee0584927946c9d67252443b88c1014e484a71ccff505c5379671c82291bc9380671982291bbd254e3a48dd89177098c1a4458985a20d22181c46308c221c2171c2e326b20b8c90481a70b1222ec181889f08c20b441b183650a32020c9c283d7112217dc94c48bba4120b8c2c49271117524560e08161236116261719209034e1624181889b113e2164232826305ba4ed4452831b22a6193c40c868d11ab17dc9c0458985c648242c483030a16225c44f88590a223e043fd87e90a160d8c2b287a31f4d162690481a70aa20c0c44f885908c2098c2c088030f620b4418b834886330c5c47542e3a4120b8c2b283630a263fb47d386bb0632142ca42883b1f4a1fcc21bc2ff10f50c661718fed2412162417f88d885c7162418c82e32606128c8c6946906c610dc49a895912a625042a8836b21c64f0476486db11b60b6475944378b120c641719303094648248c694691c020d8c3008ec9068e235421b92d491ab003400f801b002a4cf48f284378ff61fa41d7c2d11fd10d1e1d7895085c7482446a92091c0212bc2c4920906324634a3481a723e649342a8845b0afa1fdc3fe881f068e402444f85771f124eb40d3856705ba15ac1b183670b5e16cc00f801b0c024aa42158425022a229410e86ef04be24548128e351a8e09f40c184371cce0b8c29752a98c5e097c9d350098ace0d8c0068367003612ac8044347a41216240d3924d08b646342be87f71f124eb42b382dd06ce12dc00f801b05fe21ec452819b068e4aa2926c589113546c619e924c911b070492643fb88c247943fd908f0ff21ea42a8850907220f7c1b583fb11192ff6255916e8b134fbc18c92090b120c0c44f4589a4120c642d785a90ce251a42c481a6925f0584a364589925e4eb4426864f0ad638041c8845d0c023b7c76a8bfd0b12163c1e1502588ba409224ac0c710e50c6690481a70632533c18194dd10b2125444893ef114a4eb442787db0e8246c48398876a9bf0d8c41f8ecd06d6225aa6ec4a10e824912a6dc6ef28e953660e49246a9a30daca09449586c600341b3801b0929533e70092088633482418c8e018606223a18cd2090606533c70081a724121424a1687f71e8a53444a48877063242eaa68c509285a1fdc7c493ad210e2292700ce01112247ce18192089c03482418181a72412533c22d82dd23e622942ba85670dde3802a67c8bb241107fe0ff825aa5a3144c96854a78a2e073c7f7546583925382a31cbe124664e329f7c2dd276b15d42b086ef0e7241cca3a52098612221a827c5f70c024e044804c0388ca14343008391180512562af8495201302cc2134fd186c620fc5f88d0a9c03421ca3a4dd58dde15d42b394749a5b140c87142999c020a641498e0097ef0c8c19288ca929b413c83f435783860d5a4a5d163236925260c7818b10ed234618388d0928f0cc41f84939a6de2fda391c31b0e4524be18188a4921734b46ea47238dd6193c39148eb831e49d246ac303112d22ee181889a91271bd42984869892a48220d3c1a71176252a0d3c8d5128e069c4a48fd1039e21a4449851706c6003400d874109363f744978939016a483245dc1a712923f4444988eb1176073c434894d294e)) (q (ReplayFast.packedGroup 6 0x241c48080ab08a63f421cbc441034206a418181a70036005407983971fea221a1cbd36f10d21d0424a83970a63031c64344b1818e0f7c2ad8dcb098e1dcc3e5950d20950e5e7fa8862860706a42978441034e0c0c1878396892b02949c443978e82126c4348891111e114c1cb88590942537a1cbc4530722353c0c1815b27e90c0e22083030faa485c28588a50962478a181c52f20ba06a62978303065e0e5c0d48441034e00ec24a891b110e14c443144958a5e0c0c1978397088206840d4803b002a006c07981a7092a031c19c831d1a611256220886f09662162181c397035211040d081a70b5e006c2d480150ce21bb41a08749007603cc1818d371bb21252181c95912ba21c418189488ddb1bb44ae839711962562376c5af0b5219c41cb81a9034e1bb44a9892a8ddb14bc0d4832b286d185e42f889a872f06a429785af0b52353c0c183970ce2185c37684410342069c00d80151fea24ac327803b01e6218c0638d348ddb3fd44914617888206840d3801b002a185c18e8ef105a23d143c687ab10a61bb440b830d01e621c446d80c705b234ba376c3410076496445d88728c2f0d0444f88a50076522c42c439783524fcc29742e389d23dea0d4c52f08820b8c0d487d51a9e060c18e8ef105a21e1c7a287e90f560e5c44f88bb1fd62164938888e872f0c3c0d4435b8a2e41b20d4c2e3035214bc22081a70b5e16a4491891b06b624ac338864f072e163c30b873f1201185e1d5845d0c0251a476a439792460e5c480946925250e5e443800d00363c3c9388907016a218c0538d2886b7221c6a7818312461ce40ad835b294e218a1adc669034a241c787947312010b8e0d4844105c6069c2b5835b0a16232c47384610b061fdc3fc87fb0ffa1fa440f88e910aa221c0c2855502b649b4827921b0dba37ec7f68913095e1b0435e87e7072e10e421a86890f9a185c3a986ec91d3063422048e7924612cc44f48cba42e11020d4c4410352485c0e681a90a161104297832f114a478c3fb8f451196069a442c0a5021906a60d485af0b5214bc197867111ce22147fa895a91cf3fd44ac48858a5e069c327844106560ca476241a98e8a14bc197888512b625640e681a7088221bc232832903512216297832f0882069c28581cd0606160c3fb8f450fae232c44f88a5110a2162465c185242e2e8c439485fa42e2292297c2e31196217c297844111f2485c3a288f0919714bc39d885f88820b8c42f945911ca232c478485f85c623942978441034e217c47388f108c60c7488e48e790be2394473873911f1239ea45874111e514be17188e911e214bc220945908820b8c47488f10342069c00d801501e6217c063851711de3f7478788f311ce51a43008d5491df217c006801b016a321464348e985c614bc4728441119712cc43f452f88820b8c0d38ff511e214bc42f887f0a63031c231815b24f514be0e6853105c614bc9bd88e68a5f14c41718ff511e2142c22081a708b606842b583630b062e546e98b971b9e1fdc24c88e907be154c1b588ef10fe061429786e50aca51d2298c2e30882069c7fa88f10a1621fc0c291e30fee3d1429888cb12aa4e145d1885e92ab14c41718ff511e223cc0d3846111ce51a43008ed7039a12aa465c50b10fe478c3fb88f308c223a426381cd10bd14c617188f30b5e069c2d4939911f219c46ec4441919615dc0b085310882145ca3644418882232c4aa8fd71b87246c3eac30f113514c646589551fae058422081a7067605d47b590fd10de246c05f825d0df614c42a78367096e4e7c843893f12b20f7c3ea49559196110417188f10a2e07147f88dc28fb31f6442691088883232c22088d583860cc4a1b44d585460a9426a444191960b8c22088e5061e21fa446c1611119110622088658aca224a220c89310ca069c1b384b7273e1104483891323aa1464431922d120111061b384b7273e21942a78441034e23544aa830f112125560d3845506ce12dc9cf84eb09d215e42bb836505a20c7c19b8fc302d2070428c84a51d6123561b384b7273e142c4a288a507be1154a1687f90f5214644aa80ab07f921962208577125d1cc61248d508883142c1b384b7273e110439b8731120e22444a087f30ff61fa41688fe90dc223544964731867650d40d3850b285a200c3bb87f70fae1154220873706ce12dc9cf8579017e4e6c92f86491f6e13a427e8ff30e62240444789351dfa05d4432473186c60d943988119022e0f4a398c4a90e7d110637d85310a9e0cec0ca850b034e448439884fd0c9206fc05f857f0fee1f5c9308367096e4e7c37d833b0e6219240ca912109fa06fc05f85310a9e142c7f9857f0fee1f5c22087fb0fd215e41b1890705a21b842fb91e9262911060d3934b24be11041c8892c91970b8c45888cb1baa3ace3a18e3985b6479a465ceb3034e38e446088c908c20b8c4588fbd1fb6232c327850b10ee15542be87fb0ffa1fa440f86dd217a1a227edc8c91f7a21dc2aa921b05a20cbc4594eb39d6621da7dec60111aa22d2759cfbd034e38e446088c908c2142c2aa857d0fee3e243eb8eb311961d2432783db0e4222d418a88d524360b2c1a84eb385c622c41978eb29f7b3ef40e68eb29f7b069c71c88c11192118428585550afa1ff440f87f71f121f5c17188b110ba075419788cb0c9e0f6c45a93810bee) (q (ReplayFast.packedGroup 6 0x8846fc444786ca0d9c22381a69a8335046ee82210462378a6eecdf3044e37726a0c229046e35027f8cff119c208c467f4ff1847608bc739474f84de1d3a7f7c0911ec23f76754871494a750fc529832514f53f6e182831113f13f463a18cbe9f8f494c10e4ec581223b127e1c09104393ef637a82710d964c0435c4cb199c608a46584fa781224d42784cd650d45398e2b286f10d921c4a6b3c3651e12069a6b2c663034e2dca5fcc01917f115ae2b5948099b748d4117822119b52ed66b28bb51acd35967318bb585220a046b24b55844a33c25a8cb5116aa08945da4b51844208bc5a84f6b802e002405d4f29896a5042784c48d08913bf6005801d02a9059e8b581669a6b077491480f1034e34d48b54ef781be53b276bc5131d613b56234836b07fd3b2e7ad935e9d8b00ac05d4da5a8d63692758c565137f3fec4df8fa69cbf02a44f14e37801204dc7944dd9802e0024059422d845a338a6e7c00725d5372e2b380b89b8b071c95f4d5d8ba647426aac10901fa3512116cd07045a32c26a7c66b0dae4492171c2e31fdd34de97181549a6b00e49ff4d318a16462203ac1cd00ea05da697c1631b8934b637a910499af09c435c4cb982c23fcc19d8175201a252ca2a412585364622018c5490a7202c424080e1084e00c4092476f859653323a6c3e921210346068874d0edd328616d92ef02ed0f8e3fd87e90ff23c8428483e317d522e645c91e4991f05f40bb816103a90f16a7d83c498c31bec17e4bf789f213a45fb4c2f9dca3d9a5fac2d92809254e19d8952978b36cc6178103194517ce02f85f326bd2f0e2cd93829783159c214427384e61ae25dfc56312092ef62b093ba8df3159c21346f78dee1be47cb928e9773077c0f08254976f0a640b68286976740640bc41b982c207140dc4bad8b9e31825d1c08104252e6619b916c971706cc08c81d496eb1544a664b3d83c212e425b8b3c969f078425c84b70c42173c2dc4b3d8c42418a1c2c4b509da138c615838500620f6255fc9450041087e5c58b99043e2afc1518bb705522ee45d68b8b1732087c55f82a917720ab45e28bc2957f2ecc5e08b75169e087c5c58b990a8a150c25a838d177a2e8c14f82ab0402080c5db82fb17862cf45df8bf5025e13041dd8309157d2e8e5d18bb909e2138c5e1817d1716323c5cc4c958a8614cc38b4c8f840a2f1636d8bbe969f2ecc1178b4e843f12ec25c85430a8a2f1410f4c85896a12ec27884e302aa05f210fc21f190a2d3a5d6c1fb175932165d98b8b17324a2c5e0c23117812fd625a84ed09c60f5c1ec841522a92eb615d8bac843f12e425d827b176e2e2c5cc821f167a07e41008bad05762ee210fcb8b1732087c5d681f700b22e2c5cc84f109c605f4325c4b50976192a10fc0231766040c25c84bb04f62edc15d8bb917162e645fa8ffb177e176c0228bbd0776018410f875e97eb2e2c1018b98978b09e417d4b978bc62e5a4a4c3bb12912e8e3838bc4972f12e425b85c323952e5602180fd00c12e2e1148bb2870f150425a853322de0e1a3b8c771174a089c5cc4771846e088c5e044e589c61392067d3550f261dc40674b8997122e2c118822119ad2e2e1178b89971208ec1138cc8971333ac1128e3696173b2c5774b0988ea11e458549bd937a11c423689ac937b26a423c8b0892db2b8c23589a4853325b414c497d92fa0a4414782931ab90bb6176936092ab4f8c6724953832a471a442c26111090dd61dd83748f431bec3d0494b86763c2248dc1c725ad137e48d84de9293009465c4373804a0dca1e2c46907890f0619783c0825f170409740658aae01924a2c06f171124ce2a98d2c92634e2c0d343f5813a0fd248dcbf5034d23e684c81a691e7155c80d437f8aca0dfa477c53529410f1628383c484d7141c13548e988ae397a473c20727cd236e22c93f49197154c8af48718ae62e2a345c4710d152116238884490d3056ca294855a8b6468240bc19928111f562bc93ea8a37141c28d47cd8ace3bda3d7c06b20451d4e2aa894a8a43098c7b883490a421ebc7d292148e4b058499480d28ddb00ac8ce4655806e0e34210929f237d0e0e2b183828c2f15dc2a684f1037114c622a89bc850b323c64a8285191914be28c807d02f112c66738cb5045a3452196c32d01c249e224ac737241d110633793da872f0cf433780f10caa4f6c39291dc868f19bc0b0833d01e24f6c0df84f921a5028e2ac80a3027e067a181c2d9041106a6195933a834f0e5c18181a90a5e11040d081a7003600541a380f30c2e06149b78939092a1bb419787430a6224fc4379359096114c624a8531242e21ca376c91b120e218c28586c28c2f185c44390111121185e1a3800d00360fdc05b88870e86216406380a9190d0d1e1a38887065e185a1a3d369068e24fc483832f242e25121a3c36324760d1c22a845312650d1e055818506c60d1c3a1891b1202142c86b8821122604ec968434781564dbc9b483630dda1d4c2b2918d0faa1f341a381cd19411f36055855b07be50b43fc87a90f9a10023eac0ab126624c47e687cd846233c23a9c0ab0ab60f7c37a8fc70e2a1aec31784010f521fe418887531266142ca1647538a1a4374a16895128362362376c1851236240428590d71042244c2b29352872f0c0c0d481a70ac21d04434849b26de0e5c80e84a1110e) (ReplayFast.packedGroup 6 0x4e645118ad31fea4e645998b350cb611b42ad8f939f263eaa86ec083289d41f66788c870202346a82ac0a70ab60f7c26394769f57451453b4f83a81612a277dc5470a920bda6e0c535164f151c3894ac98cb600b40538ad10c6e52443458885108e46bc1ee8649017e502c5644b138156523a511cff514460fdc1868acf20220fdc1868a2b14462b3c5898b2706222a92593c2d727212c4e1fb830d166228ac5118acf065e2ccc2b381cd005a3f5c53982612206060441888190c92193c59387e31626463430084772959288e7fa83f7061a288a69ac2d702c2251c1988dc10322053469a93ca94470c2451548978c9e300a44ac2d7060e2a9232fc33106a10c3632d830d1506197c5168895112e281418b82d1117600b40c6891513a922ee28588ba927b47647c04897a732225644a83011409225644a921d0cbe28b4517907f109e1f6c16e9377112a00b423c9229017e03c45118bc7127922564ea9039145d197e44a90871df6197c50248959df6281451786eb1f0621447d2878b1f56275444a802d2366118ca498a22912b225444b85c69ffb051c0334efb91da275477ad039273228ba6e0d26b22d606f265cc6bb1ee52c562aa921487f30fe452f4b078492049a580c6ef20a92a0e184830c91db070c83e44df860e2a9a186c65b061a27dc44a88970af2142c26f8a0505a223b40168a8313aa06540b08337037e02fc0788a2308c646cc3fd87e90dc217dc5808a2d1fb211ec5088a2f1aa2086465c894b06f63bd2580c4df140a23b40168a8313aa058419b8195037e03c4511846323661fec3f482d10a162c1a541c2d1063a485c2908a2f211a28b2476d1d50cbf06344ea44df9fae275490b832f145d11ee231831f22a6496432787f7109e46e47c043338a9e11ea186c65b061a0ccc26f830f1569137e26f939915a5137e568850b09be485c0168a5108f23e0491487f7017e03c495a8ac889bf487452881810c92193c6e08ac886670c3432d8a8315a60ccc55a87f30fee3d1477d908714a10cce5418ad320aa0ccc2a583f114a2056c47684df0cbe114493d4a83a42e29442598ab5063e159c321850b0fe60b442fe86df0fee1aec7c48b011f05171e24c907a8967070c3a18ffd06222a0a186cb15096615e418685c71f82475419b945501e2069c0758337032a4f8437a93b320eb4414821c2f91f53090416c81e516513e3613093f88b8f0c3c52f430d8b8e15e41868fc123aa0cdca2a830f017e47540168afb08f21fcc79ac8030eee2212186c30d14bd171e32d830f0b8d2ca603d82088b8f417432185550af2297c57e8fc123aa0cdc2859455005a15fc05f80f1014a1fdc4018af10fae1ddc23191a70216192402c8b1f15be43c429583dd24260c449cf813b11ae2a3a259cb150966196c0ad85c724da02fc5918af1018e00b43f987fb0fd20ce46a786fb0a16244c487856701020c4454793e105b24ee42fb86dd0d763c349d48f008b8f485c57e40d78c86159c24c80d70b8e109258acb150cb52c6622781a6962b3f5c58c8b15065e29da58ac15b06563cd416b933b005a3e3493687f30ffa207c40187770ff21dfc06380bf065e2cd4594847907d23c540528261162a4d340878601027601648ad8f989f1b47ac93680bf018e43945944f3582b64044590802d24da02fc0639399154e2cd459482cf1e2a3f6458a4b2387d219bc89b912496430cac16d933a9633485c58c4b1f8922522258ccfd70a1622fc45e85670dea404453a87f30ff6200c3fe87e90eee207c16d832b267600b423c80a504c2043c02c831114824f84a5793b8960f365436f430d861a2902562c461234d29a605790748cbf02fc47684df0cbe12647d44a1b84320962196c1c7065924f6327933e8d474a8ca05465b8cb62c8c3518b1f143624f48f78ac4927b24f432d8b230d462c7c90b8fd714d12ba613080a519c1196e5838a690cb64e6457448bb9f023e3445d493d927a286a583ca1b249e24f61878ae89277149486e46a392762c8c7fa8ae90d4629a483981c5063e1d0459082d1127a00b41318b19177a2c1c28686011e692c66590802d05a2410c58c493d92762c8c7fa8ae90d4629a483982d10e822c842b087df24d22c6458392af0fb124ee39c90731fea29a457486a38d462c7c32d921716451a8e8908b230cb7196c016818d163e0d04a2c465ba2522c7c18e893d12760b442908b210e6e196c330947f215a1a8c353854f0bee114490d5129863a056c50d91b51e8a1eac16888bb1642162c24d8b1928e62c1a890c34128b200b488ec25d220f0b44a5950fda936452478c50e387ea0bb22f8d19b0be21b6286ec523225512f625e83df258d434e2af8904904f07840f18826a16b2f8420a883e8d6f15dc13c8275216a1adc92d509988ce4cc26b3cd67203204aa700c3371c01424693983e92045380633192a49bef3dac9734cbd997a08a49894cbd9bee08bc65e4d579aae0a6c6fb41718a2605c44204df39c02088c6f9507785b644a2831c1cd05b64582827d22524621c42812c2d52515408e002800f017540761118c44852f088c11482971ac1406e27384e90be940269258e769fe71bd417d4d6786ce359a70fc6f104f9337667282251c612d5666e8b551c793376110822f19b937ce70082211bdd378e6f18223045236626f1cd81044235fa6eed4271c3e)))) (q (q (ReplayFast.packedGroup 6 0x307e0cb8829251a07bc12d43a981f2307a0b4c3a902d13eae7fd94628ccf0cf4333455da1aa2fba1bcc55d096a15c478783792a2a123c8598ee525d13e5e1fa82f89f27190c5d9c4911f264f92150c1c102c23e3c417851302a240ec5d982a1218103a60cb80e89f270fb43c78379092205249744657832a1bec19d93b310ca195a77ac3df1de92ece0b081c11f1e2eca55ec5a10b662af27c5cfbb0e693dfe39b92c28def0d941b38b188ccf1bdc3334f11839e521a290c31d0a413bd622990f08707053c1c14ee9a7523ace3cc91249a6b0c1c4c74bef832a0cdc5f74bf59f721e625f7d3b322d92e1e79690ec966b05240a7916a95a7115456992609667118474a4b0d83824efa569d1510b012b4601e83d49537118454d4acf8892069a250c4a124891e363c685929593069c9464ac385b202048a74a5194a20ac255ecd6506ce47f40d34aa7815626ca552c545037d29de20580b890e303849ce40d18a5614b40c48187265e0342074c6f50ace4204414802101d221c253ac5e304ad29ce2b38fac94a341641574a4188fa432a511c0f1281d286e44b8951a2d6503a0efc1df03ba08224a7c56d236e056c79f4911838a4282486c5670dde4c3c38a87130c7a51f49c748bf8d964ea244bc14d17e922562cc875e88830cf4220926b034e059a220c33d088203c427e81bc911b1bbc39a42fd8676065417e485388b241523ccc66f034e3e5a3c6c539036d1afe55e8ad5157a2b0455e845d15951a8e07087988c63038456140cb81960d5c1878afa88870ce439c8f1128fa3f221fcc1c51f390c3606c805685eb461c10940cb861e0c342b0851706ae032c57e8913121e0bd452f81c51f7e164c55a907f060e21344278a8f211e1f6c40f83f9005a129c835847d15be225c57843f99f9e22fc32d42f5861a0d5c0658afd030a516401683f90cb6156c881815b06521f2c44a82f487f306142b68ee90302056c194878d0c92193c4298af11efe11f43f180bf21962b7c1c7850d08850c361ab8af9061a032c57e850b25aa200c3bb87f71f1211b40d2816107f200b43188ab5032a0cdc0df80bf110918c657c850b25aa1fdc7c483f708da15540c590f7097a1bac18a8af10e3a03c432486a287f347544469461156906961ab8bee81970d5c0658bd7038a073c0168a5f0e72056c0d283091569049619d87f481970d5c57c830d0a164b543fc87a90aaa032c1a3891515e200b41ef949081970d5c57c830d0a164b543fd87e914be0614065802d03aa481c361813b15e219bc1fc8125156a2a3c8bd91248197297c57c850b25aa1fe43d4846d0aaa1bbc1fc8ab50672056c93680bf019619bc39a84f9089e18dc05594c88197297c57c83f9156a056c93680bf0aaa0ce428592d50ff61fa43fc87a90fee1e7c1fb846d12222434489890f15e20f7c065894f151e0b3c8c491710d7e0a2c2fc82c503d607b412d87910c9218c495e822f0801253e0408d4f06721bbc9f082d9277217dc36e86bb2752253c30791cf1f2e286a4a7c2d927c202042518f39132a049c0fd8b871a59069619c81851e2219243378af1034a031c334865b0f123c3c3ed943115bd23a6106937f04210b0e3cf82c28fa71a2c3e9949080ff01fc0398d2c897b1bac2b684bc917f1f7c9348af111d22b7a45ec45724bd1e1e8f8882886af0d5c3c389d51fae27dc511865b117a3fd49279077145628bc9bb802d0aa6142ca0a48bd86ae1e1c4ea8fd713ee288c32d8a2d1fea493c5158a2f0aa6142c23686eb26ee482a3c3c3570f0e0cbc5178ff5242e28aa3c3c3571dea27da32fc68b292202fc7c543578cbe3acc1ab465f8f0e0d5c7eb8a23117a197c1888a408cbf288c1ab8787117a196c32f802d065e11bc0539141250a1fdc3fd8f450fd246dc553850b024922f67eb865b05ae4f844a78a7508da137c01680a72282200c3fe8777103e0cac01688bf117a1bd432d863704c2200408785f700b24ee24a7c65b05ae0cbc26f802d014e11bc8a092850fee04ec263894f22062cd24a7c65b005a45043fe881f10061ddc3fc87a908de029c2bc855b0c6e0984442949110021a2c1ff810f017e0f742fb864906d20164a00900f28162c323c3c3571fae288c32d894f1fea41dc1978a73005a2ccc4a88aa502b646dc19491390f0e0a241488fca92a3253ca0c8356929f0d5c7eb8a231fea29cc32f802d0cb60cbc5988b33236e1e3442987850f520ca42ad871f112b14a4a48465f96420d5a26fc2d7035112ce0b1817e86af0d5c32f84b3129d0d5e1ab82d7112a253c92791ef09bd22567fa889506af253c1ab865e80eb053403a494f8cbe288c32d855b1fea41dc016894f14a22b3c237939915a63fd487c8ace929f3fd432f9077005a1d0c511865b0ab6253c539846f0b021fdc7c4830714820b5c1a9831521ee4e6453b494f9fea197c83b802d1446196c2ad9399129e3e542378f92929f40e4599465f8cbe3eac9278b351fea2cc48f78ad08cbf3eac511865f1fea493c90e8acf15a600b458a87fd103e200c3bb87f90f52196c236855b1591197e7d5865f1fea47bc4a78951060e2a940e18d348cbf493c0e18307154e0b5c32f4fab9f563fd48728ad114ea3e5459850e59fea3eac511865b0ab643945288acf08da43e2872cff51f56288c32d855b21ca29cc2368ff5129a29ca872d0391f57) (ReplayFast.packedGroup 6 0x472a7bdc7371ef545a61f69168804703dc0114f9392723e4a014c28d005140de187950296230c3c81b483788a620da582cb05162126f607a89bca233045488c52db883626d2848d091241d1b1e14686c693ab0d5c4ea4ed79fda3b5a0f6c42103d91bf62db86fca1fb4dac5bf4c1f88b243f25dccbb9183d38de00b8e36a3870aac1ac4fbb896e3eea7c9c3831f252b4e2a98ad28b8f1bf42e3407fa7561bd48e7807f1f9545ae07881a722d51bfe37f91c2a5af32aca1d8caca23f15540528479223d42060b08919028e05348b59080a5a3058427484f9112e45ac4a291bc9fd3140c2578fe9058249227f3c4610a0618041c883bf09823dca399c73308e62aba399c46108da2acc7f38ab080ef15cc399836f091a508407184ed0a6a151c03b4079893e01e4a754a6593b60c3c53252cf883e3d323b3c1c30ecd4b1e4b39141141908e62318ae6846708cc11c4079893e01e2961ca61061e275a95ac03b13494ace18789d89fab3f544e952ad9dd628b2955d1d5134d1d9e0b08766a55335b474484c11d410bf60f181e105fa2382952c36928262ac2951c5530152447a94fc47508de2b6a0dec0e10c6213ec0de519f939e45144f8483786d6155c41b503784be09744b847c586724aca282c5050f893f8e06390370ee602a47f143a98752305241bc391106d21060b588409e7f0b4ca5a456f8ade056c79f91449493467c5244f47830a031c3348f47110946d68da8a088fa70f7c32787d2847308e46f55299a6f2096294bc66d25554a4e7df8ab894bf125c21649d594be0c3c4ea528f93220c3c4b1528992f20c3c4af528194b20c3c4e7527b93360c3c4b350358a1a40d2938c261014a327268cc2cf151531de68c8c7702063a4a935cbd5167e04145a94daf8b3a4a5a64fc10302123412616cdaf193e040c61650a9805a1b144c350838a1a420a0b3d26b02cd100e29488472152100a630c33918c1498623292b4a4bf1a4c22347c58aae1f1292dcc291b620eec6da525999c604146284bff8202041c5ff5257820a3202929c46d133949361878a148eb314c44e1414b82961d62922c1f9024d48b6916846708aa2b721bac02506e949068988afa922f11642378af29133245c44c4b1196222c5c592845316552c3e0658a2c960b2c145874917861e245a0b2c16525b92b3e1b28367159d48de0f0824525b5111622283f4a46b0bb412d50138122404a88cc08d22312c9e2b38b270df148b6570845315e548a698c8f0101713dee8568f7aa41f001400780b2a413024408d901284cb09949af51fd8122480a8f9c971061e26923ffc5390ffd47c638a91238a6e448a8bcc53922f147be2a38bc0a3d705840df51df95fe0c3c518500783aa401a584c5b306ce1e6458449bd88ee26f202ac3e900a9476627493e8a397003449880b4a38f003400d8939016902b60ee80aca25f15dca194eed85e2387a5cac035007a10aa029c0f3009e014a58cceed1245019650089ff14060194502404f809e03ca584c365163120461dd88108ed307847968ea8815b174c6b24023804602249088769015926d608e80b8935f1a5489e4811804a16f45ca881126ad17862f089a988de2c22298c531136917862f0846d135d17864da8473135107b62e6912e8097178402581eca37f021491d8611251146e65758af906d62b828dad2ad14153c7e78f8317063e27f278fc9ef064a282a587cf1f161e11a458d51b188d226ca8d7c9d1139e0dac4ea51a793b218044e751a18b9e37728cdca2106d6285a8c3c0a9144146169b18a5aa2f749fc21684250a824bca8b8cf0d0e2e3aa46a0516987d63d3c9a88efaa2c7144c1ab515f8a2626fa8a8c48107d253e4482514f88ee2a228a4ca8b06d62a22898cae306d62bb25d9c30f014a02ac4ce493b87062eca1e2c3c5230922f619491308e5b12d4396437986f205243c747d98c9e22f225ec45709790f0e32783c3072224ea1e1c56d0c021f641c883c2a26f0b3c92b512b806e109283ac2d10dc14156089811f04ae07ec3525043917e353c2b38f011e1a51f482a94b097334f8483a4ac3a0862e6255fcb0d0322037c0e081611f1e2b0c2ef84e7157d44a60a694508b7f2cd43c74029805216fa890d32929e54456088808d24060822553c0a5154d443605c856322d1439600390e49f673ecc7ab51058932190c3524e418db63902562c64f158922ee16888baa1f315642ad865aa1e31d04244835a86fb0df447750a188ba18048504ecd9d9a45f468d4ee19dc206da876d15b07a543961f6916ea197163c1e9507ba0f64aba859c73906b523e62878363034e23e4a63870725f14286327868d10321f5c7c49108a10345948de472583821c9249bc455126d0b1e19482c691b7061446d46c780521b1a3cdc5490f3541ee16894bea0b31bf483d4ac383822b0a82ac6ff29a538062cd923699af03c47004abd822646721bac5bd06e9131e22c84c68dfb0d9455e42fd8df60bf203ac2d700e90b8e39c82e28ddb1bf466b411182221bb2502c35714090e0e28983829f97077c9dc44a79586129a7e4c45322193eee2999114880b077c20248efa756441224ac6ef0929032627b80c88d8f1704363444d888e11323cdc54111dd13763cd8710864f0c9c26e4c178ae6501a3e1cc171ab603f43e14fad98e20f62396cee50e592dce7968b7329a9)) (q (ReplayFast.packedGroup 6 0x133c23788b900b2179454687258c22307a2f2c195066e4ecc0d39080899f069c8408a8a887f05c477587f706c203d402e871b11aa15e418784a90e92503c05c80bf014a41c4573926115d90d8602e8a2307ee2a0c0b88eeb0fee3e243fc8f2100ba159c44986f510061ddc3eb80eb032a058446a8577061e0d84a078337017e03949d980a5110a22e402c84b10922190c7dd939f07d6133c1888a8d087e192458f44cf892214649f0826d292a1794a5844b1861e41348408a9286c3159c44988d5061e118c4848337210244520b8c05d11aa0c3c1bd90a881d70174511817101ea01740ca88d50aee155418781a71e3a16043fb87f90fae1ea437a872501d6144c7f685651e520f74a0783371d62443405f93b3014a2cd426783691dce12c41b0941715b512c6321840709610d862bb80eb02e203d402e88d5061e3c7437a85650a261cb42bc84a5032a3ca41ee8fed0aaa16043fd87e90ff21ea456e8ae7151a142405385c707fa328c35d88410dbe1b741dd8f5081d705c446a80f5061e3c742aa858110061ddc3fb87d7034e01742bc940f066e02fc05290c91172043441284a50172341446580eb26823bd41b089030622016a075c8d50aaa1604a0780eb066e1fe4790819510d9232e052830f15ba2b9c1b58231119520960b8830f11aa017407a8f1d0aaa16044018777014a503c05f810d0fee1f5c86480eb066e1c9437a87f91e42069c0ca8643104a21b49a083dd273e08c411484bb16c623bc01a8ba490db1bd49d9830f209a2e64544482582e20c3c46a805d01ea3c742aa8581014a503c05f87f70fae432445c872515ba36541f1472582e2235407a830f1e3a15e425587250e67144c02e86f501ea1c6c46a85770af2443405287491a351c960b888d501ea0c3c78e85550b02200c3bb87f90efe1fdc3eb805d281e02fc0528885219222e457a8ae300b24d0477a852b07ba2bb4188819f273e2a4c09d88d682e3017451181708b8f2ecc2e3417180ba05840d386f502e2017437a81a7032a23542bb8555061e42a47948dff07ba266c4cf93370fee1f5c329cfe5281d0dee8ea886082e3002c00e8bee80bb0c2446a8555061e2384285817125be1fe43fd87e900ba0dec55a8fed14fe194c7c98ab108de1c92329c05d11aa0c24187837b156a1594a8a855502e24b7c3fd87e90ff2142c0b08ab908f21ccc62e86531562029c2e386bb0dba53342fb82cb18811cce55c92df0fee23944708ab322a62b1418a80bf22ca20921bdc05d06122354187837b15663c4c18488d5061e0dec559855502e24b7c3fc8f21209a29fc02e871b02c215e43a48653156242ac9324653a40a01721bdc30911aa0c3c2aa817125be1fe4790904d14fe12bc02e87fb0fd21ea43fb850b11c2239447188df0ad2118c3998ab91f921aec36086bd06f62ac4a0983710982481c2968189030e21b4328c6530ca13f2628586dd2186533426185f702760b2c417c36920590dee32184910ace44d438b837b0de61bc43028d650d491cce47088e522a60c548404725814e3cac2e3c51309a2531c09d83692225017618488d5061e01747f6831114fd01760b8830911aa0c3c55784750aaa4b7c3fe881f0ff6423c3fc8f210f5203d447188df156a413453f85c70e4a524c55880a7126645cc1b586bb027604fc16c805d056e02e4a55915519f51c9646a8309061e2ad4557855502e24b7c3fc87a915661c94a688ab08e4b0c2446a830f0aaa05c496f87f91e422ad48268a7f11ca2abc55982d911c21fdc7c487fd103e171c07a88e311be05842b386430e66465435d87171fa61c94372814d028e4fb438f47338aaa4b7c3fb850b095e49240ac84750ff61fa47c480f50ad204ec09f87250d761b74a6685fb0bfe0b0438f8721284a1b9c06186508e4b159c38b82b3056e151c378877b04fa376421545c788ea1c6c2bc8ab90e9218047b986bb0e2218bc400417186122354187850b11c21c6c47281610aaa264485481c10e4a0c540b88dbf20b22acc55c91c10e6648aa0b8c8e502c207044708f8f105e0b2c2898565155e0e5455c907915664cdc22d85c70fee1fe4a668ab102e21f5c3d486bb1f920da4a6352ab874a2512854d2ab25c647547bec8d5061e00b44c390a91ef94b8e18488d5061e2ad489b8a7ea5574aac51192ab034e1bd4561d3e1032a0584a07833715854aae18488d5061e4a3c4728abea1930c3c5788a8321922b7a890c9a71bff06540b081c11f1e37fc04091209edf4aac55d4f1d9e3a3dba82cc49f20b141968329188a4a70c1c4c35115861e44dc54650ab82762462833c47924a506f67aa81bca003118c57a4dc983c6419a6dfc0e12985059e19881669b2f37246df82bb1b2d2efe33a8e908fdb48841ab4779869e084a3abcddd1fde32fa3aac4b5177d194632890ab02ba0e643e046e182420f4230cc5670c6213b448243e18d7640021cac4730c02486a1c9c84300c5050e18789072062218a02ec55522e60dac233893307260e5409e83fd0d7a1b041f0405b8fe61fec3f487f90efe1fdc3eb850b0aaa017407e805b268250c429585230c320f9c329819f2492056416087570eaa532c37087790b76050c35e87ec849f02e478a87e3049e4452951c46f25454b766908d030db634aa7c5c1f104863e2a068c55501a1210628988409fc711647f151cb8036) (q (ReplayFast.packedGroup 6 0x2fc1f48f151f32180452540ed946e3e4452340d5a2062ab203ec07d0899016e28185550afe1fdc3eb805b017e030c06a852b2746192412c825b042e4aea06ac4af0a0615542bf87f72492056423187fb211e1fa43fc877f0ad2028c0cf813b01da425c06a85ff09821b7c160920b24561b9c32840ed895e140c3fb924902b23e243fd856900b20f8c8ad86c10d7a251432888ef0dca1c7202dc4630aaa50949fc805b117103ae1ab87bf06ae03ac076826d065e0dc41f3d217131d0f162b3910a86e301743df897484db2c8407540d1804a0342076c0eb28320dc4075835704da0f1419780ec87cb168458440ed8656155428182d71dd61fe479080ed0ff61fa43fb93e1095e15a4439815b0fce438417a838f017e251469643db82c645944ca43c581d60dc4136805d065e260a1d3c087205109b61b883570a0601742aa871b074e09b44c043a786e203ac1ab850325fe140c02e855510ba216c16b93e10afe1fec3f4832b05ea34b40f7806f239a0f1410881e707420e9c30942f583ca01ec17a9128878b0dec4a2897b017e4e5a1bdc0ef25550dc626f80ea85fb47841ab42bd86ce4f0c0d3406b86560acc82f82b704e209bc0f288ef251a01ac0f78fcb04b6094c2f191c484db42bc4e340ed83c6077452840eb81d62c0407680eb04da41dc90b899884db017483b897681db03ac1ab826d01da0af497e8315031649d2076c26d01da03aa136c26d01d6017483b82fd2732260a17ec2d70aaa40bc18a84e0857b41dc7ca8d3481db41dc07640eba7320d5c18480eb057a47843df8a86857b03ac0c2830906ae0af44cc82d726760c5493a42bd86ae4784075c30906ae017452b897701d644dc51b40eb80ba22c44568a5506ae140c2aa82d7039a01d415e8fff00e2051c01080eb0c161fdc5278f890c9e4ff439042bd80ea073416b88b1115a2954525857b0fee1fe43fd87d71f123c8484783db078a293c526856709020fa4939916f14d2051c831426da3b60d5a076c05d060e25d2075c57d0af61184525860b149d017615e8a23057a03ac076865705fa03d415e819504da03ac076805d11aa15dc1878927152a2bdc28587f30dea3ca423187f70ff21fec1ee87d70fd2194c5728f9315de3cac2e342fd834e0af407580ed00ba23541878657124e448215ec30911aa0c3c076805d210e2aea136cfed01d5057628987f1112e4bb2075c0ed210e03ac02e88d5061e2bf43df8a9481d703b4843830f11aa0c2402e837b15762bf4075830911aa01741878abb214a118c18788d5061201740768abb125224943f988030eee1fe43d487f70fae057435d86bd0d8209b457780a728262b4c8638ef502163f341b886150bba2254023415d895e0c3c46a805d125224943f987fb0fd21fe479087f70fae142c0b088130dbe1b745f5813b027e04f42de891915ca49242fd815d057a0bf21bdc0ed061e2354184805d210e3dba17ed3410a520f941f386ae81db0bf407688d502e215e41bd8175024a02fc1878555014a0efc1888a92877f11e47c642fd9fda05c41a3830f0af223540b8830905fa0dec0ba812501960efc2aa85030afe1fe479087f70fae248c07680bf06762bd41fd84b115c50fee9a094311dea0f743248aed273e13bc7db43bf91aa05c42bc837b02ea049405f80ed08f2032c28185551e6a15f2076c17102c20dec46a857902ea0494184830f05fa1fcc3fd87e9077e03b49d089870a1605d44318b3520c903b61df851302e20dec2bc817511aa0c3c3f987fb0fee1f5c8f98125017e1bec0ca830905fa15dc4cd83fb133e41ec0ba886302c24f8444b80ec87f712d49a08ef507ba2b344ce43bf82e20dec0ba88d51efa0c3c43186fb06120bf4561437b82e20d1c1bd8513061223541878ab902e224544c88b150ff61fa43fc87a90a162acc7f68a7f077e2abc7958faf254a531a1dfc2cf255d0dee0b88347061223541878ab902e224544c88b150ff23c8455a904d14fe239417e837b067a42021bdc30911aa0c3c5598ab902e224544c88b15156a1ff440f87fb211e1fa43fb87d708f2142c47282fd0aee15542bc8aaf095618041fd8c0307222ac432483bf0ace0cf41b4888d1fd21b5c36a8fe71af23c048bd417180ba2354187817115fa3fb41888a9482e3235402e830f06122aec511817086c33dcc85e83b282e32354187805d160605c44938309157615e458a87f91e42413454a93e10ff61fa43fb847901ea1d24495816106c2146450d436195ee2c0c2bc8ae509563fa419b8ebc82e3235402e830f06123dba075ca2315ed017602e80eb02e20d840ca837b0aee1bd47948f13066e3e5a1bdc6f516de3e4a1b0c17100ba065438d857706c21bd479483dd06f6159446a85550af2450423780a70ff21ea4867840086f703ac0b885652a2a017443286f506c203d40b088d50af20c3c5118bef02921e3c9538aed20ce1cca1b0c17101d6146402e88d50aaa0c3c7f685652a2a21941b083f706f605248448fb1134a261c35d82cf20ce53321bdc37b12a10d86432837b1bfe26742df940e82e30174511817101d6146402e88d50aaa0c3c1b08af11506118c1ef9141014e503c3fb87f9100602fc3eb87a90eee52440858afb00b21c921b0c1711dd61fe43d487f70fae017437a836101d614640ca88d50aaa0c3c21f940f066e02fc9d980a50622) (ReplayFast.packedGroup 6 0x3a8a21fc2251c5d10be64e822919310fee6568f651a810f8e37083d680ff0a9403f43bf8b923d021dad45d25f5074e16d81d329750ece45388a900410ea6192832313b50e6e2b1947087274c9c4f5437d81c62b221b8cf7313e10d862db805a84db09b42f089ad2362270a13bd21f1fc209da1afcd71051e0a441408d5886bb1744287948c85fb2294023895a85eb0c540c291d70fe50b064b98047138909c651a9217146109b64d489bd162e11ac59240fda96e0ea407e8103190d093e19489c880e701cca17423d80de12ca10ac69f24bd06260c4895e83af070c53c4189a42e25ca061c0c3146105fe27384fb02fd061e2a190930bda44ba0acc5532999055e2a984e0827f265c4cc921712ed043e23c94cc81db27f44fc9217139503ae1448e6c81ab0aa439740d19d0631a40818d08818b31ec63784c11845030e51389d9035625c2060c46108f225aa03fc2a31f66134a02dc1a701c60f92023c0030e8638e41ab85030aaa15fc02d9399008e1fe479087f71e8a41348819145150d016e00187431c724e6402383570a0615542bf87f91e42017482680ec808f0d5c281855501d615fc3fb8f4500061d0c9cc941900b60c54635805d008e0c2452b40478aaa15fc3fc87a90fee3e24023405b85ae40ba023c0f500ba41fc38f86e5014a3e1405c8a4d19e211bc118884680074e6400183570a0615542bf87f70ff23c84826805b01aa03ac1ab85030aaa15fc3fc805b030a3c848269399000601fc0608a9f0d86011c55140c186ae140c2aa857f23ea016a03fc0eb08f20d5c28185550afe1fe43bf805b030a028c3fe881f10061ddc3fd87e9095e15a42b3807f0dea0294130911f04da043c06380c50bf21804031875f0736056c3e0407f80b60d5c281855501d615fc3fc8f21209a1fdc9cc8003220624f4543405b86ae140c2aa80eb0afe1fe4790904d2732000c02e8a4700b6017451e8a450aaa011c3e98a3e80b7159c02d86f500060d5c281855501d615fc3fc8f21209a017452284790ffa207c40187770ff61fa4052826104da043c2fb8a3b00b20b6c1098ffb217240b202dc00306ae140c2aa857f0ff23c84826805d273203b2023c5550afe1ff440f87f90f5203d42bc82610cbe447a001c0c3065e03ac07a83570a0601742aa857f0ff61fa40018047215e056c4ae90e1165e1bd4195874f104e055c1bd8d2c808f03ac23c83570a0615542bf87f90efe000c0c280a30af203d4061832f0ffa207c40187770ff61ea43fb8f45095e15a40528261077e0db408780c5018204ec09e8059008e02e4857815b0f820d7c16b8ce7095a12a41d58f2700c6016c3af89430e95011e1ab850301d602942aa83bf018a031c2bf88030eee11e4130810f030a1fe43bf80a30ffa207c3fd87e90dea12bc2b4856702b61f0413685d9076a011c3ad876480b71a2ca48864907ba4722001c0eb00ba000c2aa83570a06030c197857f0ff23c8453e87f71f121bd43bf813f01a214b438f8183062a0be405282f704e208643fd93e105ae232446188c5098a0d743f4827f05ea01fc6968a6706f6016c53840d18aaa02940cf400381d60d5c09f88130aaa140c2bf87f91e42131435d80c3065e1ff440f88030eee1ea43cb877f065611e437a805d0aaa029413083bf033e043c0c1852b0312061c02182f929220854001862f1e1a159c53688b701a1000e012826106ba200411e8e4b03ae000a068c47906ba1554068413f8aaa01741ab850301d6030c2bf87fb0fd21bd409d824f06561d3c09f88c914d60b5c053815882af0b5c17a413f8af20d5c28180eb01ea15542bf87fb05ae11e4127813f02761ff440f88030eee12bc2b480a504c20efc05c810f0086016467384ad09520eac793842f00c6055c3af87c1073617e42ee868c849f030c37a832b0e9e0d5c09d855500ba140c075857f0ff61fa412788c905ae02940acc2c11a5e0562160c0c3065e155402e83570a0603ac2bf82d714fa231c46488c30dea0cac3a788270ff61fa413f8a6705ea016c696837b14e1093e16b80eb014a0d5c28185550afe200c3bb847904c2043c02c83bf017e01743fd87e906561bd43a7856702761ff440f915b04da17dc300824f1a5e403c9b9837c84db1b7482d8800849f0cac3a788b5128a056617a88ee818703ac1ab850301860564052836c82b3030c2aa83570a0615fc3fb81592732093c8818ad8849f4e640ac8357027a03ac28185550afe1fe43bf80c3030a028c3fe881f10061ddc3fb8f450ff612bc2b4824f11ee23d40ad90e10cd21f0406280c10ea21d2c40a875f08f215540528261021e011c5c686330765093e17e80c282b3030c2aa83570a0647b2061d39901d60d5c28185550afe1fe43bf826d08f2200c3bb8f2100ba0b0407583570a0615542bf87f702b209b423c88030eee0b5c07a805d027e04f418488af1156295c0528261077e043c1b08a4b0186293c1278cf082b303ac1ab85030aaa15fc3fc877f04da11e440187771e42017439d8159058313141ae83091156295c068c0a504c20efc087819f00860342136c05d061229520acc357027a04fc09d80eb0a0615542bf87f70ffa207c39d88030eee0b5c07a805d08f20c2445788ab14ae029413083bf021e01648ad80c3149e056405c8a4d15d22114a2386db2885030e0218f890fae4424061839282b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34285918910623e2483f82cf10ea272c37a805b0a3e154c38e89d10c9240441c189d9222e274c074875480b721d4a66801f13b24c247b9847913a2273c38c895e803f404483b89d108de257a00dc00d0a1646244188f8920fe3f5c00ac87d02cd00360d3857300b6159405b83c1001a005443b8513125d005600680b71fea226c02d85650782217a006c05b0aca02dc1e08363021e142c7f694710d7600348f181430ff6462c46e400d80b615941b194710d763fb4087855500ba02d4006801f0036005446483b3059e3dcca6688b508a21cfa0a1c10f0a164bfa087c05b1fda02dc7fa8732816f016c2b28363016e043c18788b3112601744728dc317c20544468410f80b6159405b8877112621fc4438fed086d02de0d080b5034e0d8c05b8215061e248c08782bd007624043cb8a73120e156c23480b512460af4480860100b6069c7888fed1b8637ec90d410f816a0c3c491836700b6069c2b986ef1e52060c2b283630eca3fb4a3886bb1bf6050c5eb8dc30aaa043a10ac0b7016a221c10a872106ce016c0d385730dde3ca40c1825185a23dc210ac361016f02d405b821504a21c8449882fc84a3085444380b700b615941b18fed28e221ec35d8f3e842b02dc0d08185042a1d940a1825105fb485c6e14251816a0c3c491805b034e16a42d088f923962ef448386131202029c3008ca4828702d4187892300b615940d3836303aa51c45f088f902d61aec09d9497028624048c18780842b02d4187892300b615941b182bd126224046e194710aaa32e205bc92b061e229205ac365034e0dbc006801b127202d402d81a706ce007c1b285a1002a02dc9b6912d0c9a07a41fd81cb8d3e32fa05bc00d003624e405a80b7042a2d5205bc00d003624e405a8b8880cf1b6c750405b816e0c3c03381cb00b620b405b80670396016c1ab82fd008e230489b81812072440c46c864911e21dcc22386f708a202fc16b84df10de2214195902f12b102de03381cb00b6229443b92171135019e0d38363001a007c00d85a90b420054196825108fa120c30980b700ce2244447931f06d60eb205bc3e5034e094423e832d12621d9405b886687cb0cb4065830f034e094423e91cb09060d8c1f28941124624d4053836b0e8a34421f2c30f034e0944241847d065a0f94480892d016f1d1405b43e5861e16842d4832d034e0944241861308fa472c1b18601075a2fc43a280a51a410eb66e6858f1d9d094649881cb159e111c12484b71baa016c1968931034e0d9c1b2825107ca0c3c1d688a4896f003400d874501662d521f2c32d126216a42d08ff50e7e1d9449186131202180423b872d1d190eb61a0830f06421d94390889f1cf211dc39f888e865b069c24487248397016c0068367096e006c1d6835703960bf419680b307ca01744378597273e1d2a2cbc05d127e16bc2d086fd12b2191ca2343e5801a006c05983670b5e12dc2d0889b10b20f948f287f71f1241fc43f939f0dfa191c3a843e586c60d9c228846f0df22242196c1a7001a16bc00f83650036168400a863120ee0cb4983864726da2e220e5c3ad034e00342d7801f0036168400a85610e8a072c92892190b2e4db423e864711450eb602d81a70ae60eb46e18517125d0eb602d800d003e006c00a805d114a019c2a8805d110e069c86f8a2310fd016e02d85b30b6e16843cc800d003e16dc8b586f680b71cbc1d6889b003e0054006801b00ce4e6444385b710ee3bac40187b107ca016c82e872120090f9643b887f031e069c2db866f07ca111c05f8451173e46ca397c5a1034e162c39c880122861aec1d6800d0b66007c2db83650036005444f8067111e46b4448879914810eb69cc830f034e00341b28913075a241c2b387f10e5e11f479887390fa646723f8c30f0a0e16dc3f843ad861e244c28385b7075a1ce43f8cdc300ba22cc0ad90e1017e0f921d6c30f12260eb449185590a0e069c3f888011b8611b402e857d11661fdc7a28805228a2392402c7c5034d20062b094a28fe3248c1b185a90b42184c8378900875b0c3c0d3836306ce0d9439b8939075a201448391c70eca483448047d38f2e165a05bc1a70ac20fdc00685af0036168492a8647016e1c549ae8ea917111e5e08f8113159d1e3e62c83bb1d111dde1db8c668ecb216418788628eb708dc6fc475190b2227ca2388908e970c24478473386222362397c1a706c60d9ca0e472d9632098412f88628d0b1a1471e82271d451c9633184468e43221c42c8263113d1b8620d915c8d7b152429c848f084d1abe3368a408d1b3fb4023468b90061ec4802455d842e15722ecc5d90bc11a1611082311cc11a068ef86370ca5197e32f8e1b044e379a32fc223046e398232bcbb71b05194e575830f143919461878a188c67247c187889c8c2b233c18788788bff2a245498a9507862a322fdc311060a0c2c4f745f9815e0fb45e045eda45e3a9476f86871db517962f28e8d1d2e19dc74c45e58bca1a0433d8e9e8bcb2efc74745e19da619fc3428edc8bb319f43438ed881f3176407c810119f917666a68107190517461138d388b8f171c11b8235194d171e64c823b1b1516fe6568d411b963fba2bfc22119121304668457b845e08946b084c11c6114b669982211b49133e7438d6b09823a6a259c4b3045208dc6db44b39b0208c46c544b18476) (ReplayFast.packedGroup 6 0x8bc1188d0f1a4a130464947ed8dea21ac92e457b8af6336a2bfd2a9047625522bdc57b0afe25523e9c067044e1e9671d8e2d0db638d23d0ca530d1a0ea407640d38162034a13ac13705de4f2c13a479794860ca4555455d8c4e01d2006c00d0ab91e1e0068880830f00340c343c5801a0f120b3c00d02cd01ae006806a82bb00340ae4781801a37fa03cc00d00f11da600690808ecb00347c54759801a4b423aac00d24511d4600692368e9700347bd473f801a1da2399c00d22a11cbe00690428e5b003449d4725801a2afa390c00d170d199e006866686f300341bc46fd801a2ee2150c00d05411bde0068b728d6300348de4665801a243232bc00d0f0d110e00684428c9b00345344623801a45b224ac00d0929185e006908a894f00342534615801a3dfa302c00d1f9517fe00694b08b73003486a40c9801a03222dbc00d0f4116d600688ee8b67003448d45af801a4ba22d4c00d0c09168e006947c8997003426545a1801a53ba2cbc00d228d156e006947e880b00342024531801a188a289c00d2235143e0069332898b003441440d3801a034a21ac00d239d0e4e00690ac86b3003433241cd801a424a0d6c00d2031054e006815282ff00348064151801a3cb205ac00d1e0101d600685b880430034010401ba0ee000e00682db039a05445908351062a0d64040817f20c604ec9438ff5016a1cec03a8fed028e0d5c90e837d29de04ac4a280a114d2114400183930aa2140c8f287f91e4213140d6801b13f506b68f287f90f5215440d689f313fa18dc5e38400835b47943fc87a90fee3e247a285030aa215a4257907f2336276c510944f02b606b431b8401145210d43f34393946228cc4fc89d7143a43dc0c78557097a18dc4258a250f52437476a8a128007003404081cd02a202d403a9063028e4a1ca7782db02fe0df44a2802101263fb40958a6910aa028459083590e763fd41a8831500060e4c1d8c30915a90e4e095845102fe0c2456b8ac70c6e206c1c984a315820ec42274393a6e2513c2fb8ff91595054616d808120c609fc02d813b039a3fd41a8832b047e05446a08ed707263f6a26fc2211c85019e74b80671ce512de25b8229046e3a5a25bce17046237c2245c221186511661138e34888f3a5c11d8ce8886f089c7184433844e08c4719424f849e27b21f2c4fb09d642c2147c28f0526384a1e0ca5b061e27421d9c43315c22bcc22e8afe875b3c1499c43a79e2e35dc4d14395946a0ca44ec43939b7a0d5a1b8cbd1214e2dda1b7cd2b1a22130464b41b5a4f2185c0da8ef886cb4bc411b836486cf363c1118da886cb08d46934363895a328a1b0c241024508ae701822d045639f2196c361065a0d8c22c846316490d8e3ac8361a7a60d84230846513650d869e989b108f22c6a196cb2b0a6211bc58e42bd9c6a08bc66a401da18245aa005c01d057a002c28588cf03ba078c44187f30ff61fa47958656864707840f1801885fb07840f18c60803b0af41858614803306547f9400b85fa0af42da81e103ba168c0f186151132350400e82870e0e1b4c18c800b003242d405d401d863207740f08d410b62007400585a302da34dc77e8f490e82106c32342fd86460c640ee81e11a8215c40f1856105fa0a643838705065a3bf4287876b22190cb60ee81e306bd0c8e15e8898863307840ee8caa85fb185415ec319057a07840ee8d411bba07740f1834b05f90c660f081e305e60af418c831110f90c6618282bc85fb1c1c14c42bd904e2334184887883bf077c10a8ff51551092e006861b0bd6424c2dc86b10e2508560ef8215148a485c9cc8aac842b01744f541df95260c3c4f541a98a6e49fa0d3c00d03c2480206ec3a501ba4f720a1c9dd13be0c644f340b582860b6c05a41438286054600681cd05b6418c04081a906b251347d1912703be016c38587030e0e2e6c65581f10d7200cc64283c5185d050e9cc80b720ee073416d9063010206a499d805b047e092c6a08b8902563b5c6fb8493008e279c4f6855101d1043e0e68a91061e27a205bc0b713d202dc1878a9106122c8454240b78ac23fd428b81cf17ae3f3ca83859320d2114424585ff061e27b44f089e513c646044f540b5a0c6020402d823f2675016e10890d10411007e18487451509006e7fa8a31002a276400d83231fda23ac1ab401b82b627ac3d29399146900560e1816105b64f3c00d8fd7003e00341828014803f003400f83570ece006c43c8166803f016c7eb8551016e02d400f80e8816f003400d889d02cd006e02d8fd70342177c05b83570aa203a4362801a81d327744f086eb064a0e4a05bc00d0012002c003814f194102d628585510d8a0dc41678c7c80b7058402d924f146a285c2ef89ed059e0e542a785510fd9016e927800d1142059a00fc00d05b6070c2ef801f1bae059a00fc00d02760b6c0e185df0342007c35d8dc902cd007e7f683570aa20b5c8ca826b0fc23c842fb8f890ff241fc8f2845100b63f5c00f83a7234d016e7f683570aa2272c0b093d713e20dc423a89fb20ee258a00dc01b0a1646244188f8920fe20ec7d283570aa2479402d8fd7243a258c23c846313f627d4785846f13e5016e285918910623e2483f82cf1396007c4ec93091ee611e423089d1139e3f544af401b8a1646244198f2106d22fac1ab856500b60584910801a80b7)) (q (ReplayFast.packedGroup 6 0x159c06c80c500463bfa062d0370033034c00c8a07018a0c4454840c58032034c06c856702ce0b5c011c6f5032a3fcc1528712803304f4031816701a603641fb805d14160064073851f0a521b9437589ef032a18647fd8a0308c2042c0c3944d244a0024017824b25a605c41cc9397018a0eac24980231a35092e0ca93391fe5061e031805d0ace10b438784930d763dcc4ff410b9aba4a2c82240e78032034c06c813d03ba3fec07380b1209d039e02e8a7304950066069805d1416059c2b380d901ce1b94375871313de0a9400c40e781a601740b3856701b204f40ee81e503ce092c24080e10f060fa4318927309ce13e403f80e7021501fe31884e707d23ed4240927303ba02bc0c3864d00fe1dea125c50b1416018c8da8a030e3a118442788510fb63e948f2857d140a147438c93a313fd061e2b381dd090203843c183e90c6249cc3a6824b09ce042e0c3810a82cf059c2a58b0c82cf03642b380df02ce15dc38a87130c7a0a941d68fc327920ec65b5822f17d10eb60ca833724b9059e827800710361bd40ca83370e260eb417b40d383ba034a06cc1dd01b2034e0e3833102ce034c77b439982e2281c50189ff236a4cb48f2437986f2289422e8a1286f311cc2308a0e85a71a3c98e858281b304f42b380d924d21d2206cc2d3027a03643a442d7a296281a0b8ca0502e22be206cc5670392125c2c984eb1f1e036438182d70f5e042a16bc4eb0a924eba06cc1c9092e159c2c984eb03ba10b421281a9108e15246ae9233054a06dc86080d90c990b4e09e877b28ca1d22138c5e50bb21a0c2f042158b4a0fac289413d81be1264321813d024e1e748f78ffb2066085209ec1dd027a175413886f1039a181c6b2910484e304f47fd84990c86037c144840f03ba17e42dc8567021640cc8b2877a827b126432182710236159c21281a907d61c5c0ee8d5d055617fc303813d220909c606f81dd04e1027e0578193013d09c624c8129015e09c2144c035005e049a138c1651acd0856042877a82a717d403a413d8c0e17ba086cffb0849042e2bb926303ba0084326803d084d01fe0ee815300fe4302045c5bd076e175c407407d9ef22faa031c07d00c60b5c2bc808b04e22762045c06305ae005403ec0630622077c34682d680c701f40458a931412444403e8a090762042c37a807d01162a4c50483b10c66000c2698063059e1fc40c291d3220621a43f4877d05120a2c8c490310a1a2bb41bc8ae2811701f450483b10116042e0b8850b25fe298a045c07d1fda018a03ec30f076201f4269831f0116042c4fd93ad10a23e947f692ac82170c3c03e84d3031a27648ea91f2811701f426982150af20ec43a4830f05a6142c17f85fd1eea27ec36f8a2d0dea0f8203ec2d107620c7c03e8f6d04ba0d2203ec4c70005018e16b807d161e000c26983b114121564490891d095e1fc42838185220606048db894f02b622f43b9877d0c921e141c785290146290457a80c722ae10c41cc80a5033e0434085813d0442018c045884280fb0b5c00184d30762131c43187f100fa40e455c407d961e2bb49f086f514121fc40c28507014e1564257863301ea440c0c0894f02b60ca445e88310f961f84324838f227214a409d807d15da25b489883fc80fb145c283855900fa18bc42386bb0dbe1b7426182cb0bee20ba03ec529014e1004429840308a201f457a47f18fe2298a431c4d305ae000c2638a0915da2c3c0ef81412972488a263c3b1098e03d442fc15b05a22c4431a485d86fa095a269c2d709a647ca3f8c85b20e5134e00181cf00060b5c01d84c70076298c50494bd22cd131e18789d910ba41ca1d8cb03061e28d21bdc4c710a6031c3b9823120950b5e7fa80028467338c6588231264a341a0ebc2a5054615ea001d1df09a60b5c00183530fe228c2001ca310762477c39d8b371462217c0eb818509a63fb459885590006270c0528233033e440c3be42338dea477c39d8b3710be0d340eb84d305ae000c4ab813b046608b401a936706524c12119c13b09a64f8437a91df0e76217c1a681d70006270c51880a51fda0b5c119929d196207942da806f1a5e0dec60684ab193d217e2698a3123be2f3c3f8c30906562b52269c1df062228c21cac4d30fe108ce0d083950652011c59b422da41e02cc262809105f108ae11682330455216e42d885d10be218c5318a79008e21947f6821490cb0c4442e486380ba477c7eb83b090bf216c42f88630e8a4a4a431c85b0e8a298a42fc30910bb216c50489d9002a1d14518485b861e216c51a89d9061e1ce4518830b042a21741878a31068203d418089fb024a02fc07a830f113a1cbc50f8b1124cd217648a897090b7216c187885d13b108f60b082d9112e05ec11e814722d626e4010485d861e0c047e089fa90b71c6c187834113b207143a44859860227ea42ac21f0442088c5ce484ba2e202446a048478ac21c5a02ac22f04623472028c0550ce2014494c405580aa1e1c129484197563b8a419c9b7230e0b02416c22f047636dc734834d057239f2414cc9d0462329a413c82719be08846654827845e08947154815902a08bc1108c06904b30546888cc71292348240dd43b1fb9205640a8c08827f4dd4184813e902b0894622480584c22552400c2271c5d116640084591d2d200611082311cb11fc61ab857f8afe) (q (ReplayFast.packedGroup 6 0xd7454580a706661224331883f23f22a3c544914908d63b32199c49b00622a341ae8a8b13be2a24199907314710cce1c8822b02b6236a128c6071e1108ae018825104560ccc548422b8682541c11543418456043c12880310667277c02e8a390fe61fdc7a28333228a059a199c25100620ccc82e8a948667094401889df00ba485c51c4321a42e2a52161c9c9215e27b2128d077045700c44c3822b12ea09444b0925106122612128c22b12ea263402e8960845700c44c393990062261c1f38ff5131906de9ae8fef1959063e6ee91d116a905c6389880f0e21050e1fa92a11a8103a6310864680630c3c01889c902e225841a080e903be098c0a18167031e09420a1c30f02e2258407481df04c6059419c830f006227240b286ef05a20c740ad90051ee21eac0c182c281d30c3c0b280311392002c1a080e913d2185482e814281d305941a0949901d105c61878031139205c40c689e882e30c3c018855d139105961878165016e05c40ef830f12c2098c18789ed061e00c488389c882e30c3c01889c913da0c840b889e906ba0c9c4f190f11fc627920b8c30f02cb27b41878031242e2722018c03123aa0d04074c30102cd00c6187896102ca27a40b889e30062077c84686430ace27b4074831f13ba0cdc1d68f0d26723d646ec822a82e3097401881df061e450440187b1210e27b418f858882cb0c3c4b0825d0062077c1ae89e3017202a43a08cf081d30c3c83f88511f4a00c40ef800b228244cc77589e313c21cb44f340e18b96199a018c161061e0d040708167062e05944f686eb20fe213c4288775103e3e9407489e501e200c44b0817113d2071428b878d09062784168908282e30c3c23c9141226648544f1833313c100c60b0830f03821f7c6df89e900622782074c0e1061e05944f681b712c202dc327834102ce0c3c83f88511f4a1bac339800b08c224dc8f289e313ce1c6407489e10a3a05c20dbc30f02ca27b41a080e102ce41fc4288fa508ca06dc8d989e8836f098c07a834101c2059c187816513da41fc42787db02c2071485089e120d64f5404389e30fb202fc7708d5a82cb0384187891512c205941fc89e882cb0d040b3831711750386187800b032a503c8ea833714463efc37f80bf12c227944f4826308f627b43778d5112a6353c124894b24ce100c35a93bd13c60f142e9864500120fea018d1bb00160c3c899909912c2278c070848107d206dc0b2927300620082417cf8f02ca06b2292c15b0a4908562ce8214801b078400641bb81b606ea00ac05d0029043e0e7810e8abb006ca2c40dd83c21572034c06901b91f9616c91288fa300d488c46059b92002a2cbc1e30d6601d217ec2fd0b2d15ae3a786048aaf12ec71b45278fca1f443f087d706d6155ca4e80f71de90c9ea6e83270e820d048399288864f5374187852712c61bac0c7832705fe25841ae830f12d23fb4878802d0ad625aa293c30f0a4e0c2c4b04527861e0d744b483210e820d041ae85710ac2126c7f690f128ae49ec01680b906d63ae45fd8526901f1bc430b48018c2e073438a4527a1c62d52292c8010a4e149445e48018ada1f048e9415d82c605723f8c03701651fbe56e830f141d1ebe80e8c348f2b087c110822717bd1e4e12381be8f132e249018d408e1f1c3c6294785842e00823b9cb89289a32aa02bc05700411d8e151944c8e473b9490141d99f863d3c2ce8b80827b04f45ce8231174904f6114823717bd03e607c8ce11a8603ec7384101827a0afc0ec8101183117be09e8f69020217bc60c45938e463a3a09ec13d0b251d363a68231046e30d23a6cc59045230f2391c2371bdd1c761148e088e1f08a461b46df8452381a217c6df045e10ba36fc42f046a360235bc137056519ae68a823119cd022e012808a85f7131417d45db8c0e43120ecc5ef1aaa0afa030c1d90f2a1fbc3c987630bb601142de83bb1292180ca2380608c632ce459d854c8c332f4c82345fd97b22f6c2a645f984be098406745ef9aaa2ffa2aec5e30ab9179628586db274a4b522f0c5fb02ce0c2418089de819f268c02e89648093012406744d79e8a1fdc3c487db285a135c86345d99b360aec6ce45d783de0082080c10101f6302209ec0ff0279164e6a2810924ad0a766fc8d6f053a3a9a28fc30f15062be220bc417109113ae7638e05053a35ea218c4e708620e9a273c4e7134611c400144e788de11b44d244318862131c3f1906715d9131e1f59001134910c60018aeb0fc60faa201c17f22490f86339846d08c219441f043eb87d62bcc23289a287d711e4230899e86f30ecc187837887c3415c2308ae68733000c82b8aec861b052401042d78c9220da0c3c05d13bd05c6391864f109e1f6c9d1416793ba0c3c53f413d9aaa351407b8ce68217189c10e40e790b2282206ccab7061e27e2069c0d31cfa088472340d384622002062c5b9061a008204fc0190dde159c33581dd013e1c5c2e985a30f3207a46ae86b3172a2e244a98f4e813f00642b3833d01be3c140ee85cf016a199c25c87071f72027c912828908121ada04fc0190dde159c19e80df1e0a07742bb81e50e5e4f2404f81bb004101fe77f82d680330364a6c80d90032059c011d04f006a2d5200cc13d00c6006412f80c5061e059c2b380d900461a142e78b55016201fc20d8301166627d2062c01902ce) (ReplayFast.packedGroup 6 0x2f62441c5430a6640aa3c6c3d30c5e00f425a915503ba12ec27187950fa22d4c20a8091004201cc0fd8bae8c971f445b1823116a50f4e27784e30c96224415483d309da0f441eb878d1102087c151888703ce07e444187d111262d3a3e8c22f04762f7a1e9c64b0f1a220410f8891055a221c2a184ed0a66138c10283d3111e1c5a3c6c8910072221c0ee84ed09c61f443ca901501221e3408a811d00ae07ec1eb47d19122221c27684e30fa20f5c1e8816b023a40540a247d1910e077427684e3040a2e5c30881fb07a64c943e88256912726bc2fa488f8d3a4c921b8c371111e08bc5b348918c9613c448c488f86e208bc5a084c116b9192e04384e309da0f5c2e483d30c96223c27881e911ce3c9a447d28b09da138c44883d70b9212d425c888e9123221c27684e3040a26d41e8488f8da63252443c54109da14cc271888708563bcc440821f111318245a748878f1a106c24991fd0f292216440821e91072d645ab82bb16992206112822116a52196503896f04c6000a3c6c4ed09c60f4c10283d08ee72d141178b828d0f1a1c8fe821f04422e0a343cb7b04522e0a26bc22f201112960e693c887df0fbc25242bd844a0af2240c46d08f225a212ac01b04aa135c24087af0ee60b6c343878d045e089443f82911ac11e3672f89608d0f095400d84d7014a02ac18889888cf708bc66e42df954e2874054896e84ab1ebc24084d710ca0b54440825516aa0d3438382f30f1a006c4c982df104d09563d78481195619ec43281fb16aa0d3412a443f8d0e10fa440ccab054642fc1ab915503af075c655487f845e0894716467b8f5e120465585cf227a1a4c5aa44d78f5e1204432867b09ad20ce4198cc090f733741108cd089af0b6c81784d688f711ec66a48338442330a26bc48110ca1ebc26b867b869a2d5226bd2fd00c619ec89e84810f5e20cc26b88798442336433e8cd489af1ebc2408b5109ae19ec89e864703ba21945a98b55069e1c2c383861d10ce489412a825903de06bc28748758d0e338a419c67b227a135c0fd848104a919ee2e784d789021ebc655448190ca18843d7867b11da120426b84b12649120643a934509023b5c97b822b000e489404b831505b64e643d7832b047e20cc6818cc7027e03f410282bb25ba0a9467b4833932620cc43c90f726ea214405480fd1f4a28740439133258d21e60238aa690eb1ebc7e8887490ef2d4c1148b4890eb219431087af0cf74c9432385c30b9621d2240c621090219ea43accbd196e1b6c65f834f10d321a411a822f1bd121a66708229195d19ee83b8646890321943d785cf0b864e6483b806310d20d3c65b820b0426090c0908481045e21bc33d82351be921be11a8dee8903120433e867b19cd21a62e7886e90cb219443493250f5e10ba439c229196521a643286211f8e405c003863f10d21d0c437c7af197d21b634f8b5490d70a7c13c486985aa07a2433ccab259200f401c857b06ad1ade09b81310565143e26280950a1e1adc0cd4865803605123c6c78d044239ec74086db1cdd218e22b8a9c8f5f006c05c448b8f5e08a42454859975208a45f44853856a0a1c053448b891630d2427c21f04422f52086d2250219210e73c822f1a091a1e1178221199d0cce343867b1085061e42a8cab1736350400d8743030e0ccc2df8cab0172106c210802b0066456c3bc8f3b290617a45944333830e3504655801b10aa2e6c19985be90931c2c30e8647108f1c0c77148439bca088c6fa418785aa061a41bc2b712fa029a407c2e905ce3b8a0c3c34f030d08b637a822c8fb726b402389668fb3021c1c547ab877a0ee4686408b8cf6022a3a3c13704f903063a380c108ca28923c6ce491c8239121d2cd1d0db63492077c3a501de11223bac77508ba11cc55047759532118454b4747818225ba396cda10446361a361cea90a99015e27884ed0976015a334d06b0171174669d82370ba1199e3338227046e377a333ce5504463842331cc33044e30f22e8c5d11a7516fe05c80b3084614763818ee489b3172c89e44d789ae074c05c44d78e8a32fa258c74709130744a2f4481997608a4676447f999a0884670447b844233a221ec03113bd0f9e1ab8a8e845718849a841878a5a061c1178229044235fc9458c9a830f36641128223193a4a2c6c0402380463772053c1870456029c3a18ddc830f08ac0c380228457029c16d822a872b106c05c4333805600cc0bb422b845603d419991fd014e0ccc7fd8743205e3b5c8f3904f000e00e4a1d935124de15fc8b183948667029c11580f507ce0ccc65643e7814e18841f38fa71fa10f9e81780a68683024482843338e86479c048943b0b7d0c862588cf0830f1d0c05341678dea4f6492e40a78062029c545835d1522277c02e8a39064200c4053908d1515029e053803102ce1d0454841678062059c0c38a3882cf00c44ef8031045645043fb8f45236e451454a905d02cd029e115803113be0ccc548805d147206140538a8d018e0d0454586c309ae136433443418062277c1998a9100ba08ac0538a8d08c603d40ea8341151212446e943418062277c1998a9100ba28e411580a7151a15540ad843c814f08ac07a83330062277c548805d03aa029c545847f11123f1454440a78062277c11583331522017405380f503aa0fdc07a80b919510cce01889df0456)))) (q (q (ReplayFast.packedGroup 6 0x13dc5d3825a80a30d2c08882550e0e22145a8863d0e061d0c39d870b0e8a219c91281d7082610741f6813703c609f42d3843f03260144010443f8f420a9a202c1f904a50fb6442870316a2095408887070e16219c91281d7083a104c2068763069650dc1a781e3098a34bc81d916e869704443b18405022209543858763069a0d2c381868304560b941f68be3279213945c744058e16044412a870710ce489420281d7829a075c1ab440582221c1c385834d10ce489481d93c70ef50b0e64d822119390a9e21f887484eb09f400b943a829b158c26a4111829a21ec0a68707096605341a7811104aa02e47b5811b054e350435981e30426181c306827500e90a9e08882551a8202e408d8f6b069e0534359840504eb086413e4111869e0d340a686b303c60b0c6a08b7d027a09d41778215054e171406e85970bd2096c0888208854f350404882a70ceb41443bc42a782361de213ac2c31a8204f45be834f029a078c7e182a704ea0852161c70702990a3e7b082f11dc505e63ba81de829b19d438586750e0619d412a876702f232ac5a584e30e8a105c20e93c9120a0e6c1728fd7085e0d3c14793e1056e05ac0a691cd0b690a3e1a7886900360d5c65e87a30aa2011c281873b0e860b0c9ba806308f20a3a3d1c7a30d8a077c4f48aa104c202942328ce68f471b144c641798cea1d9c12a84110f463d8404882f109ca200c77184f702f1200e2788179803641448878179069e05f23d1c2550ece2e6c42a88468ecf061c341c54b0a7e151429c82ef279119e604890f28ceb32b442585670f5d0ebe4e083af0d0619e476043af875e3afa263c02f2449040e0818c21020e3002081c109020632420a9c4ed0972054a1f5c4c707d6000a2c4c05d1409148633a8cec8a3733146878c1300c3009403043af8cfa3b0a186ced71b9d0b363d1903e81cb27ec07689ef01ca272c168852081cb27ec23c80ed13de098c8d987fb10061fa43d882cd062a3c7c18680f513f603b44f7887d0ed203944ee430d81da27bc1d789f0859b03b42c489ee81db4e64076427f8c860952076cff513f2142c18682cd04aa27cc41f896301da02e423792d90ff61fa40e1851b06ae1d9c4ee8d310d7609fa28dc51b014e1d0c1b291c30e2120fe83b830d9fea27e400a80ec859b3fd44fc89fd242e272c3a1864326fa251a13fc7430e21052624b883e81cb11e4131857904fe002c166830f0a1646cc3fd8fd91eea0d1c3f48a8113ee021c69890750a32159435d85f72a2a134407293b70292064c7d6414f829e0c32460c0350b9207a245fcbf5111122e6961846d0781136e25594c509590a164ff8a0509b62802141c2830509219648a886483bf029c0ef4623845e08c469341ab864e25ca061c00323e6030c1878af50356298a006c195066e1d3c00682f88b73030418783ea852b2a342328986851b16e43114283851a33d41418d00851b0a541468cf2916f0f5c25548b59aba2e22459c9491c4922c604d8f36915f095c7aa8252915b0914124888c9157187432348a784c2097c24148a383ba07846a0486fa93e1532307c4fd09d24144887817c84170ce49d5820b117e3aca221ccad07f644ac05c420b84160ce49d5844287b3000c0c6885a8417079c19c93ab0e5e4494330913b07b23d8c1058d5103aa0b645d1420b84862eb40b9820a87b332b46a080b9023e090c1ec860f160a164e2c98231045238422b6c86f19cd120e13589a3134e228490b8978889b1c5c38986170e9109ae13588a7005909ae25788a112f225944d385070302253c324838f04d6266c1c8899f21e229044d288a3133909ae4b29137130e269c450897902b6060428b85590ada126c4d2864f089a267c35d848305b209aa226c9a710c2060481c86490c9e26444cf93e109061f9422648a986122642453c9651fda22961888986914711a44b288a112f206141b58561117a440c29486e50f961f8447948a192ca218406788a11322494c11ec1c50a2e08f2450cfbf019d09ae283808721fe17dc13594a902760da4876487b8e0e32b233dc67b10f5227e0178ad091272ecc449489d86be0abc053489b8e2a198e37a8ea8846f198c11b82231899225e48b8652912b152c9e4489392ca02a450048919f86197a444c1e10432100a1b3c1d506cd220e2ff86ec8b8f07542e34877a21e20da3e8c2b1014d1e3694f8b928f1335cc23a8f5c8f0b3b943c445339902088463f44e390ee08bc11a8b9c87b332b46a0920904190e5e313861b1a8103961cb833d0dde15d438b862f257a192444691dd09de1b5436b80e50a9a0f1495043d380de0082156c533055a0f4c4418ffb0f0a0a943e8878d17bd0ab615684ed09c60f62156c53307a60f2c44184f111120ab47934889896a0f4c2ea8eee910f067421e4883896a12e4988488186fa049a299c3d30a660b647fd478587a622243c2453387a612d429984b922aa07742a1860907891e1625a821f0f2a0e344404533910607741e984b522aa00f425d84b904fa150c29984e30e2e0e34209888100e61e1410f48839106221c3e8c2310fa1221e1e984b522aa13b4271838d0826220410f8b4f0c120f6604383d88fa30f4c01e84b522aa077425d84e317e62fb43ca87d116c61054048802100e607ec15d8bb091070f4c44184b517ca2f245ef838d1102087c5a786090db6) (ReplayFast.packedGroup 6 0x4c8425943238b22047c2ca42fd8df6158439c8f9b2846172c2db40c388ca3d1a038c4a7061e1bec2ba905d00e202e498c8567018e075434389a125e6480c828917f224a44ec397864907d6157c061826103aa1d9c1ca8db2818f02e498c8dd9024a254c4a5872f277901c682e84a7061e01c40d088a100ba04946a887bd0646216c05282490bf210c41a38ce709520c443978a9080e3417425381d5076a031c1b1837b27c2177c16c93d7010e01c427e84c505f90dee25381d5061e031c449831120ba0d8c5458a911472261c237837b030a2a3489d808722fe04ec90940c7894e07541da872f094e0c3c2af80a50622077c5488a3908f209842aa93f9017e031c5918a8c8abf0c3c4524363861e0e9c4498362876b07740f083b4894f1bec2b087391f36508c2e583c386724eac2db4327861e25cc1e1830f1f7e4a3c0e283270a2e215c2b094d7094e134e17f843c878707141878973064e15e426985170abe262c83594d712d649ec22883c28ceb30d411a8c088b5748cc2d58707197d15b62b68229045e32d22d7c1d5085d16ae91985cb006616ac382870d0b5e2f0c32384190c422e6c36645af8e0a48cc2d785d1221d199e5cd885525e51746048808f1736215477145af8c7a1c3438287070b5648cc2e58ddd03c23f0c2db801b1bba0784057841b084216bc25d8131108116be0318033014200841be876b0b5e06b4848812b06f2408496045ab8b5648cc3838ddc8b5700cc321909e883312e442a81e10c4201d20fac5ab0066443c0fa885c85d3159479484e509ea26fc5cd415389de054a11bc643006a02ec047827f251613d405c81dd0c7e0ab4308923b010a127c98d86551e9a0e7c0e642239c2a088c72b41bf83aa378a07fc5c50e7e165c17b40cf995a02e41ae86750832401c0b085770ee237643ba8037083e02cc8ce808f1dca06fc067885305d21d1a067ccad0eea00dc059808f01720d7433a8419200e05848ce81bf0ba2107c2bb87711dca199c0b6816b0d8608dc17480ff251e0c040674775995a1dd405c4419995a02e404880b3006e10643bac1a9207d1d9e0ea84b2883332b405c841910951d1e70f88528dc7386c1148ea28ceb19d465646c385321f4233acd4101221c4443b834f869e022a13ec27d0b5a0872338c5751e9e1d1c2a6451b8a3634721c9c3931e3511c6238846f0005189620e8c2a82ab0e6c0aa45eb8bd65122306c1610f251766001805d1411161e7a78ffb172a10ac04893f0884f30246728ce900c2330a1b2ca010dc628120e8c4e9232d06de20a80372855063e0e88745036e063c0e882db03d2001c0e9822b06a5074e2b0889a836f1d1465f81b70e8a37745c892f6836f1d140e98cad1a8202e42af81b683a30d940e8808a86cb0d942e985cf0e210d961b282550b861734962855f03a6022c2c78111069a061c33c83f10cea109a1b2c1d306ca022c2c781110b0e0d346a083f108850d961b2859d03a602e42af935d1121054610881f10426079c0a8856a8b7f032c4ea85b3945606345024541a45a0c3c3ea43218c460c82299c22f1a411486745822f1a21140639b871089bf282c19489cc87ff0ffc26f8c6489ef0ffc15f84df9d6a0eec75d43ff87fe318c1de8eb687ff0ee43bb43df87fe10041ef8af106d62b7223dcf4f0d8510fe17686c2880b08ec29043f19df63d3a1f6c22f18250dc6118823b18110d4635084aa8697089c71942c38442313215ec7d30462137a146c533044a34fa144ce33044a339a126c22f10f1078e15e847a82f700d42df408b82f6022c0f1817b01160244259801b2405078e5c89436811714b412a83f702f6106c21080511bc640941a881e3044236846cf8289184e17646c881fb1b46022c1268da6851307e42ec8d9083c714b40bd90251b5a078c0fc8d930a5a014415d8daa83c705ec2968255083636cc8128dad00a210846d88dab06a20fdc0f181fb0576364a0f1cc291b6a0844045824d1b7105ee0bd81d7858608bc1128d9882f71dcc5a3814d02f6095402891690e160bb4a1b417b829a09540289169168e006c217943b000e025c04d9225179e091c3a287430e06305c38581678136001c2a684d5055a12ac33c414d829a36dc1178ca6829b08ec4144137854604ca035d15520d61dea028c14d026e0444028803503c6023c010854b04aa1c1c3b1928b204a483c0b3806b0335059e2d98018829b0144088801b23fa00d48ce82550ec6108c208902503c61c0c27280c902f605f41a6840480a304443b182550e0e1d14385873b0e860d2c028868303ae05347fd922525a6001c004802f05b60d5ca1b83ed02ce1be42a083e904f2169c3128289113e07ec12d801b0386013c793428985b600bc79c8241051217bc8c683f109ed059e2048166829b075c3a1873b0e1604443b180510d06018c1a582550e061d1438381e3053e0794137843f09aa05341ab828d06e2105a146c3570df219e41f48021051a01ac697816300de05f428084f704c2255405280c11d0a31dc2608d6889ef4dd416087db008e26ec4bf83910a4913562068413083a3ca4156916e887f1d8c27b90fd06ae0fb448c877a87db0fb41178b4316d213045af43ed96f22f9c2608bd283af1c2c08880510d060d2c12a863d0e061d0c39d82db1e9e50ec2728007002e025c912827d17c6169c48293c90ce2)) (q (ReplayFast.packedGroup 6 0x294c860821b0bae096a24cc3af03f6096a1ebc3670e761d0c03182b1031e022c05e8abd07ae0ea61d48fc287af0d9c38087090e76063c04580bd0f2a034c52981c70aee1e121d4d1fd0c4e047c12d81fb04e10ac61b380bd031e4c14158837b81164e641a6c1c306990ac61b380bd1a8232b47e1862901223d3c0888b7d027a022c1a7813f2732055415882af0e12443c6e2854c86cf02f445183210d0a3f0c2ce85a50b5a06f4198d321060b1b8c14cc2310eb5061e1af85ab053104fe182831101d902f612a856706621c0c09f81311ec250ec7a784e3169602f209fc08b038604fc381870700a2063c1a7836704aa159c322827f054e47440c382b306f62f2c00d92f286f708845e643678e0e1cec12a8a53069a011c1b3946f24490d9e39d87a0869b0ea4076413fa876001c91282550e06026c0c78f61011609fc39d8063069a006c0e187a1027e2d6c1308bcd082d0d36a1d8007244a026c0c78f610e761c0c12a85670cf213542bb87a116b50cc612a85670eae0cc48278023000e50ea198c2550c8a159c3ab81dd04960794a2f82db0c7a09fc9cc81f100c60cc47b0842108360d342f18abd04ad0d3616b81f10b4e17b4108835d0cda046c06083090d1a0f5c560433184fe095432285670eae077412582db06a62d54a1d82470fba006c2b3875705b60d4c5aa82451e9e0cc49cc81e51fda0d340438bfc869b03f409f431f8ace1c5c1e280510d71092e2b381cd037a1b2c38941bd839a02d4820418f869a022a0c3c21f0262079c16d856701a60d4c97e82a717760144383870310920acc77292f300324afa098c187001501b61a7805126c9002e6a0824b00da32ac20d84210016020c1ea400b8016063c6a086451bba1c1c3818cab02620c7c125841b0ace0d9c0de872d06f61934848837907660c3c01d89d882632dfc25d813110910dee3198899007611cc94041bd8e92106c6a8872d06f606f435143d9897606444244367815e02c420d8b7f022621546f98849026207041b3437b8d7e0c041d9436783360d9c39987831eaa4eaa1b3c37907b20eca18fcfcf04950b9e570805d13fd07d6a0f885a83e70c3c02e8af280db35046ee87030e0e092c0c7800b16fe32ac42a85d101623b8c18f81310c9a01b4a4181ad03e6178c2f380c5033607d417382b480db1c1c18f870302621934210806d07ca46aa098cb7f0262155c15a431f85b21812024c0890091092e1258ddc856f065419b82f884f70714a6b424b849632aa135c31f063a276a125c85500162dfc6a087030e0e159c979822385b20ada0b2c3e923fd002e005816500c6063e3218d4082cb05947e78ddd0ce6063a0b2c00b04d609ec7c2806306f609ac13d85670e2605940c3800b261a088c6ec824b06cd0dee135827b20824c3414bc5170dc109ee13581650dea1bc432f930d0e0a36346ec827a84470c2c1828483156e11e4111865f08364c32135c165030e002c2b38d410c861c1c381826b052e229c0314297852e355a143d38d0e9109ae3338caa831f061c0c741bf87464a5a0b2c18702ca029c6ee818f80161d220b2cfcf0ae237740ef81870016159c6558d4110aa106c21087031dca37cc0b2905104d60a54a4b914e830f061c6ee4155831e0c245438a8500ba142c97f8a368017002c39d8ddc80171bbc6558d410ba2215420d8df3093206fc6ee87070016378c089837a801702c421085751dc6002c275819b0c9a055414382e785ce06ea275c55702620a1a0dfc4991a8232ac20d90b3037d12666a885e087af1464043839f086a0f5a1bdc1df016e00c423984610f9e2a22171c6ef0e720dec17144238c5a01d214ec43d00620174548415382a6153213cccbf1bba3d8431081e10122108c13c829d03e218fc17843458452383461f8e191c3a204469e42f180ea3d9c7de429d9d8a0c0a13ccddd197e108c14e869d04f2083408e901284f30a742118cbf1bba024431080a70c2a3d9c7b082e503e209e42cb82f109d509e62cf8f6b04f10bc605391e904aa02e484e93f706220c2c26f429d884632fc6ee80910c42029c30a8f6725720a7412186a903fa126441b429da572029c30a8ddd0c4232fc211863b0b2e32fc6ee8f61014e185421180911ece0bc417282550ce60a747cd8dc101723b14a1091bf041a1a441a2463b9d8a2eb2211c63b0c8232fc6ee8bab10b2104420d842303c23d8414792b90996065c35386990c2a029a353c1e10122090c0f786a9004207f4019889c8d330c0c65f8ddd17563d840f080910846106c20886410c761a62147c683051d1a6695c84cb032e06b48284345845230fc7028e1d1c2a376c1a2878904c91a1e8108e948c2b36342d58d5e8bf30b5c258c35b0772313c1108c5a86bb0b5c1ad83b71d3a088472e435b9d16088472842d79d2a088472b40138cc2004c3a541ab86ba12c40d5858b0e7a126c2af927b05ae0c3c2fc869506b50b5e317896910ae25ac30a874b05ae00b22fcc4b104d621843a5855e8be74f841e945df8cc21a9a2afc561284513662e48530835709ac18781aa894f0c3c51344998b8a165a218c0450be50fae1878a0c872b12640ee80b1015e0e541dacfed0ef50e5658f86110d321edc48c814718e10e4e28b86ef0ac21ce4a11906d072a0c641c98071061e22a4187826122cd0dee92385611f36541c26c942286c7) (q (ReplayFast.packedGroup 6 0xec49e48319042e17ca0a7c01516aa0c8427a831907624f24006821703e208442f38d9703aa4f841be8945004103be077856322bd03be9198ffb01de48c401780070ba60fdc18c8567029e206c2db8063244e1acc0bc8151048607dc0b28cf11a4219f46944179802a48cc7fd80ef0ace48c4003814f103600bc91386b3075a169c781820302ca32a40ea83e518bd059600a822f176a221c6b741518a4220941178c5b11663a720a7cffb01de159c2e987070856161c3698111802a1acc3a483391df503be01180ed8e0e2e22061c87f08fd002e00a81dd03c2002a036cd25046233ba028c24304e1006e13c8304802b006c00a401da52a1b3200ac01d01860d3c0c7811100a21d1439d801527560bcc77d86f524ba49f404d80ed04aa18840c3870700da05440b2818909a20e6c1bf814f082603bc0bc856c82cb0544061818f003a32c411780c3031e054400e8cb1046a37aa0a8c0c301da1c1c0c7801d02221d1400a82f324ba026c12a86f527560d3c828860f17420c7a076c0c30e8a005400e8111031e4974179809b0dea49f439d834f195a4c141fd80b9221e0e0c157835f0311030e16d80c3003a0c12061c0c3003a32fa061c0c3003a3772061cb9106a5030614c944080a3227436185ab195a00cc1fd404d8c4633c2023c7050a99007600e832b002a063c244401d803a4bda00fc4fb09fa17d200ec01d0e8a005200ec01d006a0774116401d8e8a005400e832f05aa05940c78743003e0bcc92e86f50e9e014402381e503ba1314031902724fa08640f786fd04b64dd402687871fda09840a880c106ae17dc061868f0c5e03b438b83510c1217fa061c81910463d147c48fa51dd6275c8058a3280a307940ee80510989011e00e81e503ba005400f8165031e497426282f30e860b54023805184920f6a023c01d03ca077400a801f02ca063c92e84c503de0cbc3a186f500c61d3c16a927d0dfa096c3c38fed008e0144061864f038609844dd40c394f62714596815b0185070e32789bb14de02941948ce280a301447358e75057239fa028c04704c225fc0c082c0803f007400a81e503ce0a8c37a82a5003e01440e1416582ca00720e1c29f23cd04fe254813e830708ec1178e9e82cb26ac00a41339fe20594149828124663ab200ecffb003a5134912800702664b4c38382db030503ae0758d6e826700749128009000e09542b3863d002a04cc3f68051288904ce16d801d244a001c099818386a608ac0114133802a065416d801d289a09fc1978ffb031e0144383813303060624737822f19f1060e141822f176904ce00a82db065e018c0b28015032a060c1ab801b031204cc4e4927513d104ce023898d014a201200ec015065e1bd45c482db1fe204cc29c82ef05d64df40ca90b91dae0594416801d0313093c02387968267005437a8ffb03120bdc7ac8f0d0aca0d5c099857e8313063c190416585220a045da822f191903e636d80f882af055c1618c5882af089c1188c4482ab0dc462c413f865a02f209ac135045e08c428d4135884e08ec95e40bd817a03b611d866a817b3a3c1178d14811708ec1178e7c803b338c1188d06802b0ac41b3818f011602f439d874300c600544048f4b1da2079c0f2801d0752007c77680170cc5007e819871706ae4c6c2bf401d86ce022c15880151e96079405e8b89157a063c0f388090e76228c129825903e217ac0e6831f0f5d00561b38015003a1cec045813f02aa007c0e18a52803f1a3400e4015803a0ac400a8ed7008d00561b380bd031e034c00e82b1002a48cc3a188a3003e087475485a50b5a0f14990823301560c24563401f803a0d9c39d80bd031e034c3a1806301220c2400d92e1132e0984671401d802a0d9c39d874300c6022c0c780bd01da0074519832501a6007c048801b038605ac4b789d704c2201c67180f718a1007e1b380bd031e0ac40768015003a1cec519832501a648cc3a188a3043a3aa42d285ad078a4c84119801b05bd0076158803906ce063c05e801d01a6007c18693f0803f0d9c05e818f003a034c07682b1246600e439d874300c6022c45181e7026a055c0e3850b20fe3e44428854f1f4a1c5c00f8583039a025c228848102ca03020abc01b1fda06241ab84790aa2253209ac50b0386276c49e801b031100761bd8366802b0d9c39d808b069e04fc00e8015026a0d3200ac01d06ce1cec158834f027e02f400a8135808e055436882b2802b1d0c39d834f01da04d44f682b30da20d5c77587f71e8a451400a89da826b03b40c780d31e9e1cec3a180630116086c0ab813507532af41d4415783ca2e540ab89e28437153c2704135831e2d6c07680d31e9e0d3c09a87010c96153404d801e826b0acc7fd858725a64ac4405401f81a63aa49f8903306ae1544270401d86ce1cec3a180630562063c1a7813f017a007407689e914660acc0f286eb0d761c24368870107ae0d5c5c4864b0a0e3d3c1928b5b0e3e1534426809b0fd2042c36e85f7075d007615883670e76063c1a7813f017a007c15981e50e121c041eb8b890c963d3c00e821d013615342bb8a5316b500761b380bd069e04fc39d801f05660ac40f283d717123d3c3258ff10e021c24365874300c6228c0c785a50c4e086c04b86d9003a294c1d78b5b1b5e15340cd8135078e2f04416823284372e2431388a30932) (ReplayFast.packedGroup 6 0x2df206cc0150436036400942558a06436211ec25504670f54009420f868608ca069c01514920cfc06941f3802a27d41878ab2838b14d42a38714833f021c0094181a58236ea070c5ff02e1031e9d581ad0ad500ee00a803a8147005407083f9068e062c84382830026245445081810c92028c14e82cf1fd620c441c87d70f92207c60140a381c20fe400983470316421c14180c7030219240b08727122a0e440c8833d0c021bbc05182dd05b2067c81a8059041e168c3f281c504e61ac48b583da838b1e640f3930a833f00544508283211e20747644181802a038448a88a1067a0fe4009850d210e0a0c30086ef0e6a1b5436b8181211e1f2440e88391fd61b7416586bb0c0a0f14422821a83031bbc19e873509d2421c1a383f901c2004c0c5839103220a0c051903500b2067c0c082d902bd060600a81810539067e00a80590506004c0c0829d0eb20b641074181802a0b3c7ec8307140d038684383f90146004c0708015000618042869075107a1ec41688317061e21941a440e18026067c06390870342216a063c015210e0fe437780a305ba004c07085652006031c14e827705fe0a0c13486011d5503860518301002a421c06383f901460b7400982830c02038400586650bc1038600a801328ae086c76780d9a3720dac2c440c78dde3abc7bb40a381b2060406c833b27560bf407080d901460c3c009800302ea25bc23b80c6833f0b447ec40e181b205d407040e5861600c2070c0a30af20364009830f030203844b88473018d038606c8579002611d4063c01506761fd49d58d51032a421c1a386ff049212ac063856d0806173c05e40d9802a028c1878915251e038406c908701c90386187887d01c1028e00a80a3114205d44f7805d29820362051c015002603d405186fb032a0cec6a8891123d6060414183a70c021cc48cc84ef09b622240638261017a170c746418b802a07cc501418186764122051c01513de01741fc80d8809742742594013802a012c0518013210e4a02025c181249a012a009c18100960c3c50a804b0316028c39e84a10146162c0d080130abd028e05182c30095060600a80a300960c3c50b81c52502067c15c818124f6098c445823d062e27c409280bf24ce0c2c506872f087908f600a804b030249ec0cf88bb0571071600a819f030249ec15c84790096098c34591b2833f0054025818124f6098c0cf80a300960c3c50b888b22860bf435d89f105a21eb20cfc0152502028c025830f142e222c070d1430ac21ce407094228303005402581812502028c1878a171116067c4f882fd0315067e180804a8317063415c41818146012c1878915142d028e00a804b01460c3c4f893ad10a20bfc3c5843d233e060415c804b061e222c11e4181809615e416040a383163f0400a818b00960c3c94080a30a2e421401d8a15030249ea0c5c0a3038a005494080a3039e005493d911d00950606168815b04c618d2051c2c1009700544ff82cd002a27fc0c5899b05264a040c28fed15be0b1c57291030efa028c3f087cb1062060428385250bba22f437486e70a52156447f88fb014a067c09d82d900961b7426185bd0b321eec40694910c05012e28385250d761b0415987eb04ce1e4402582c88527005414988fd047a005416689fe831700544ff829305b62964a5e8aaf031607247ce8ae50fbe0ac47fb8ae305aa158447e8fcf05422b6c87c84bc85b7157414942d5802a2a2414989ff297a0c1c55742c7802a0a4c4ff88fd05fa0c245574293802a27fc47e82b905264a0428582c702b6485c57286610e6e41243a583150bbe11443a942c7802a27fc16382cd86222a22163c015057227fc1499281242e2b9457185550fe61fdc7a29145155e056c93680bf0ff21ea4285856911fa3fb43978adf15b6070c257863701562c4c3f383df07ba0e3c8ac42c1802a0c3c15c82db13e20b041668a1505aa0b1a16dc30f0636138417f855100623fb450842cd802a49ec15c850b061e0b0450a8f810fee0b1c51182cd281d0b564458781273a21c450880bf272e0ac2166c0bf158a0ac2160c2c10342417416a42c1802a0ae418782c112ce4a0428583370fea02fc07882b108c646cc37a87fb04ba4a8c3f482cd14190b5600a82b905860b1e90b92808583475416042c3861e285a160c0150572063494042b9802a544457042b1802a1fba038c01500e10a66015802f19590a4e00a82e6850700542ec427f8a7206549e44259802a280c2328a0884ab37cc6f083bd0915093e6568fc31a8108e671483bb1c4d08ce00a889708de08e2116c3a30d5d08ae1e7815f1a5e008210dc0151402017432941c782c620aa0afc15f028e05f20e1c0151b8e11b423983ea80ff005403f4191802a0ecc1bc830f142a289c22d8002831f005438d8191031e03620c8c015140e226439284d2831f0054503818923aa4b0a0c4c18d206e0c3c0c6808114660b647f68a2b0a0e0b4488182c7106207aca019074829f0c044fe40ed81da03be43d8cbe81db053c07780ec830f00540ea81d682f305941188d230cfa34720b2c447080a33aa077c14f0e1200540a780ef0da2079415584f50ba60c6438387010e92192c3978f4f0a9a10ac214809b07160f247d083cb042207bc010819103aa05320a7c01501de079415282ab09ea0c645aa83210c42159c38285ff029e))))) (q (q (q (ReplayFast.packedGroup 6 0x1804016847707ae4284073822d08fa520c6e8415b80c63ccc00986011786520c65b40718776004a018c3cb058e4c12016c031005a0bac184834c806300b4241807105d500b60168301078d00b6018802d064e0c3c0188973076600b40d5885e80630c3c42b82fd005b00c40ad8483061e25bc01686f5031a0ecc006940f1f520ada018c15b01ca120a016c15b090600b401882ff078d00b61e3815b09060c3c4b78fed005a154486f897282b7068c1a482eb02b61fcc3fb8f4507664514038834c83470c3c4b7815b031a0eca0adc499061e028c4b7815b078e0cec0d1802d1fda03920d1c49905a20c3c42b8f750ed200c20adc0a309320c3c42b82ff00620cf43b44125929604920a0c405069e0d1c23c835081cf0c7c18789d281070cf4824801d8562000c031801d031a24540a0401d8562000c16f8283028206143f987f71e8a4adc158800305be1fcc3fb8f45050605040c290bb00c60ac400182df050605040d1801d010614643f987f90f52142c07a84c900fa041c2a9901f01ce1e6c1ed815b1fda082c58784fd01560db478c813b09821dbc0be415b80060b7c3f987fb0fd21fdc3cf850b0506050403186ef0aea107c0ef87bf06f22c3c0ad8d31096a1594a8a8f2921c20a2c40b8197098a02fc1628c7103d64f720d1c1f505990076158800300fa041c009846705be018c3f987f90f52154c377801d227619bc07184f9089e0f74055831107fa10040ef84e70c5e40ca00ec0130562000c16f80630fe61fdc3eb850b05060504377807d020e15d407384a322ea0e448638649017e068c44684e909de49242578081161e049c2b2801c859b018c158800305be0a0c0a0818500fa041c3f987f71e8a1f5c16690b71fbe192485d837b07861f14757931701ce2fdc8ba8012859b0ac400182df05060bd40a042b1866a018a03ecfcf00f905d639c806282834acc16640e7894e0caa03ec3f701ce0b7c28d84c30006039c16f806302ea13d420f856700fa3c3418886450c7a077c0bf8ee880fb1aec03e881306d204ec0a0808303be0f9448c417581ce0b7c18482b081cf0c3c073830f0a3e27640ba80628a3f0634001451b89ea107c38c44f58a36018c27a90950006018c051830f13b2004c2848a270322160c3fb8f450fae3bc429593a28a3713d400180130a12018c051856905be0b348f187f70ff61f5c28d815b0cde0cac1c893a30a461f0228dc2df0006004c28480630146146c16644f58006004c2848063014613d4166864905be000c28dd1e30fee3d143fd87e90006107c03191450562353c89286fb0daa1cbc1e281df0d7634c227ac00300c6028c187818d13b10ea61d4846b020f287c187835081f741f427a80fb020e352a27ac8d31aa50c96514830f06490f4628a83d086cb1a941248b88802b00541b244eb802a1e321c9c01507250c9e00a8326850f005414341f5802a07d2273c0152481138600a876689bf00542d742e9802a0ba226dc0150a81135e00a88b8850b005414244d3802a5412268c015191d132600a92b48987005428f44bd802a137a14ac015052912ae00a88ae80cb0054032420b802a082a226c0150899128600a8892893300544504483802a120a245c0150b71122600a85c6887b005421e445b802a17821e0c0150781109e00a92c2883f005431940e7802a039a1ccc0150731101600a84e687c300541f043f9802a194a1f5c0150bf50f7e00a868087b7005482b43d7802a29921e7c01523690f2e00a8a488793005468c43c7802a4a3a1d9c01525110ea600a91f2874f00548dc43a3802a46121cdc01522910e5600a8bb2824b0054092438f802a3d521c5c01517150e0e00a8b0a86ff00543fa437b802a507a1bcc01529710dae00a84f486cf00549ad4357802a1ca20eac01503a90d4e00a8ae686a30054576434f802a2baa1a6c01513210d2600a89a2868f00544ce433f802a280a197c01515190cae00a8af4864b005457b431f802a297218dc01515e50c5e00a8af8861b00544874307802a281a177c01514010bae00a896485cf005450542df802a282216ec01515210b6e00a874885ab005453042cd802a298a164c01514710b1e00a833e8587005454a42c1802a2bea158c01515710a4e3a0871484c707ec12b42099d720ee475e40d7902a0eec33d40c98c86098c2a580c922f232b424882b11ff5032600a82630a920b0c0ae8d41211a14fc2a28539058e070406b80c905da0cfa06bc11b011e042c12182ef0412083416c816d0d2e0a4a064c15d05860b1c131908d0a92044c16085390a9600dc06484150a7e1514352844b163e212c06b86c9099217c412d42c782ba12ca161c263011e1fc20aec263011e00dc0598ffb04c6023c20a80370582152c2a48539058619641638fc3032e1314064815d23561dea163cffb0a5a046c1ca868485871a9458f903301ad0b0645184210631098e321826284d300547fd826909ea107215cc4d725b90a7680d8c7284c70a74131849105671dec150cfed1ff5098e13191ef053a3fec1508611056340cc3bd42a184c647bc352829d1ff640fc36580ac853b098c65642939abe029a13bc69b04f1098e131827703ba17540e6865d0c0e105421086a484ef098c21082679a820244331426384c6099c134c4b5055a1dea133c4210279098e210840f083e153400a84f51ff6) (ReplayFast.packedGroup 6 0x1c2421e8cad19d633bc8aa8ce5017e1a8467486db19c200a614f82a919be00a464540bf8ace020c05c8561005a0974678870b19d62e242a785390a6a04fc1ef93f9193a02fc0ea860d281501c66858c0f1a260f5403840838106059400e825f061a0c3c1578165003a097c2b3932103120d2c9c941658ace095400d816526421c343424255861e159c385825526420abe01882ae84ab06240c6c4332725062608f852c82cb15942b3801b0e224554990823700260b5c08f92db01831a74111408382ca0c640418737031a1c3419040838ac2153c2b2830f02ca1004041857d0fee3e240608ca300760c3c2b28567093e1234009818904aa063c51793ad27ee27da12ac30f14424eb49fb89f2831f45cc499813b0d760c0a0c4c9d50782435c4e940c18ac2153c2b2830f02ca1004041857d0fee159c0c281a5038204ec12a83692476466c88191ae8107059418c8561061e020c4eb803b018206240c6c7370a02346c34a874a81071584339818f010628ca0b2c5610ace007412f816507be0c5c960870b19d5059600e825f0aca159c0c681650cb6069431b8317994e0c363858180831b00740e0818c82cb140c0b2418d84be32720b2c56702ca06341e041a5838215842b2818502760c340d289d4861b0c3c18b805d250a27520c2c1c1030905962a785810ffa207c31b825f294a059416941858aca0ccc4ea8185034905960c086490bee1c2c0b241a58aca15842d941858aca27542b0854f061e061418b85810fee3d1418883e70196159418689d50ac2069495b849486670304181c5650ace0c0c3858cad22aa15fa181ccbf22aa0dba060c5670e1a1c2496080c1067a188a15ac11317110abe185843c84fb223416d85ec846b08bc11a8dec849f077c2368a9a841308246344223921630c210ac2151a82187c1cb85ad0b621694111824f003a37cc874833304fa15846f09069290509f66a08df3016a0d62127c6391a81088e10a8cab023e378a0fac1f51bb908566a08cab03fb16b42d287548217007401d84d6806332b46a080310e9a024421b905080a33504028820c8097065427040319a8232b40488663206600c4085804b002607f420e83bb077212dc2c982150d9e1b2c06e8889055e074c2c784b2842b350465680910cc640f47b3822283fb082c8bb903c8097042c0188d41195a0244451804b006e02ec3978d41195a024405d83fb0ace41a4157404b80623504656809100b2228c0fe8f671f7a012c1ea82190869012e0258cac83fb350465680910cc604f41b5903d0d9e1b2c0ed840b091e124c9cf84e083b7159c20e813d11461ffc2298720821700c46a08cad0122198c02c88a3021603247c3903f083a1b3c36581b7002612440ed86f6836f0eec1dc84b70d42164a085ccad009601646568d41012202ec01b841d00623d9c7de88a30b260ee400983d5043216a2018c0591a8232b4048810b006206dc05d8037083a07f42c986a50772184400941fd80b232b46a08091036e02ec01b841d017200c424f8013077612dc3508304836f01646a08031049e16942ce8f4f027a228c1b580c9049608543ff841d0f9a1a8400983bb096d00ce2b08292806300cc01882af049e018c0fe8d411e9e32b413e81b701710abe16d8304836f350465680910ac2074c0db8f3284fb093c03181fd0b4a16746a08f4f1146159c12582db036e41aa0fec0131b5e180425b41b78b1e07242214033995a35040488663006640f47b38f6b04fa0ad2019c55f060a093c2d68cad1a8202443319033027a0dac35d870908f606dc33884b3049e36bc182807f0b3a32b46a088a30122042c0fe8033035e044c27041fd878e0c0a019c5f70a1613f41ab91650dba096c41d81fd1f4a0abc77587f300663ff20dbccad1a823d3c048810b041a090411f873509d213e422784b3036e110c233c271003906de08f81b7116d114e2c9874d0772004c30483d4886f046c259441da7be08c420e441f89da0ab49ca441da7be08a470541eb877607ac11082311c9d0d461d584db08a60d42113c3bd076e31b41138c4687ff0f540098c1d077a0edc60d423387fe08ca202c4f7046510062858507145501ee03d85f287fb142416983bb19b90f8659f822f0c610f6e022804316d90f1e11f876487871e3c74b42398472310a1d9ce8507763a321cdccab195a1c0c9e44393836648f21c8c58f05b50dee334800b06f30de430481cc86f3163463981cc818b31c406242e9978607341744361882202c43108f6103c2170c1478ee305da1ccc45f90530df90d661f083f908ae0d4618d830f14490d3602b9234869300b412e826105be0e4c03143478a62095a086c53b06d6043219ed3210d09082e01b8f5704150cee18c841d041a00f426243358b9e188410e93c9000e0dac0f4415b8b1e125c2c293250e72056a195c12704921aa2193c6210b860c640bf8889115a0efc09382ff8b861a7424986468583097413082c085eb159c331871685d707540a642c5a3220b6a14ec12706ca17343498707058a049c1b280972876188418c81d1053a01d437691be859b2d2c2a642c59eae083206ac2ab01a90ade1cd83e685070d64227412382460a0a158c36104820a0e3e1802c845b163486540e98d36170c074420ba13e35020fad09f01761c2c5cd88550a3907ae21b8e888357181c03a41a38026)) (q (ReplayFast.packedGroup 6 0x2fe05f81070616077c1278862820f0e642308457069d02fe05f830b07320d4c236831a817f093c55040aba8962f0c921839d00063cbc224913d1ec619bc2a385cd0b960f4422640a985de11bc1834067805a0504238830f07f21204083402983ba45547fd85d506f240ca001c0670aca159c0149155000602fc05480ab002601541db805a80ab015422340a980ce159c00180290aca455405f80fb01524c8408d852c81f711441ea801301ee4c841138458817f02a403385650ace00a48aa80030ac208140558013004e007405f80f780b60ee4067c15506e20fb202dc05b045e08ec74440bf840a114401a932101b202ec34b905529e902ae01480a900ce15942b39155000611442b08535247600741ac918f21ea3ed412482b5021502a603385650ace00a48aa800308a2158429b802d0172022c0098321171202a4102810123b205340ea839309a502a6016808b002611448aa808707a9019e2b38029000615843858067005a02e40458013005a11445aa932525062d5412480fa811711d423583f880cf00a4386870b0aca159c8aa80030ac214d4033808b0106004c2e78b55264a114409382490ea2508406f824506a208241e083290705022e2b380290e16019c5aa93250aca455491d40678052173c38585650ace455400185610a6a00d499090eb009a08dc0098451096208141ae404d88a2007489e844b06b100a600185610ace14d4014804d0e16019c65f811304f200741ac90f5004d019e05c8cbe809b0c14014800308a215842b38709009a00b405c8489019e050423881a110b60c3c24083f8809b00a400185610ace14d465688a31a823dac811811302360244010874d006e10741dc801321ea0d6491d801c805312cc00184510ac2159c3858279197e377405c8ec5003a439c1ac40278026070c23483f88007000c050804d195a15942b391550006013401480a10642009c3848061024202840a640278006028402683210e1215942b3915500ce009c0a64067845e08ec7508e8901422e242bf8d6d033a0a6c097843d140a39a4180829f13ee3fc417283430115009e03385370a72159c2b28561000600a402680a106421c24054801d01ea455411d822f1d12055401380ab07f2196c281837305a5009e00180a10ac201341908709045e08ec7508565026e39a414580290a6e14e42b380a902323524044815500ce4554744843d05523fc401382d11409009e00e80f50b82000c11d822f0ac2159c25f802705a21794183402787f2009c1dd82d281530284117815504764554016839509421ab405480f706160c042bf89e313e636dc6a4838b16e1019e00180a1009a0c8438485650ace455401486a1017e08bc11d80670786004c24f83950d5a15fc0b68db6817f028419086a1047608bc100806680c302841ca86ad0afe05ac0a6404d80060284385870d00c2013465f8083840a080415c40618e16000c05085650ace455465f404d80061c2c0508cbf000608bc38580290142159c745804d111e2d52026c003045e1c343858029014215942b38b551d4e316c74e93250776004c24f924b072a1ab426087b31b7500a600180290e1608bc74a40298006028405e40038ace000c014804d008a000c014804d0ace1c2c030404d8ace02e429c811f022a4ec2014c567000602e40418029009a018408f811d017e03661988684817f159c2b2917d002602fc99086210036191c7578222817f159c2b2917d01720d6c01d83a280c30b5c9908686809b159c00180b90e16013408e8044809b1c2c2b380030052020c022870b0ace02e42b2811f0a5a02e48be801326421d34018841d036e0adc00e8311050900a62b38003017200a43858045023e0d8c29640458b264c840c640298006159c05c80450052047476282d6808b15942b3929a8053000c2b380b9010615842b28029006a4c8405d868505ae182c317811f00760b544ea83c11f9a0c7a014c0b90d0e0c146ee81150c420bfc1068243068a0602001c0830ac215942b3800300520134656870922aa01b402d8045003a018467583df0c6e086c1e082ef0cb613049424061800600a42b28567017a020c2b0854f0462018450282ef060e063c8f280130ff2121c3d484cd067d0186014800300c206940a640618052159c2b28561010632b48aa805b008a000c00e8311009a1c240368b890632153c18184bf098204dc03082dd00fe079c45f82da80c301748f2836d10421fe41e0852b0f522c4a02dcce50462343a022c5610aca000c01480bd093e463400980830ace153c06c83a7074615f401d87f9030a06943bf813b031e4d341774029800615942b3870b0e1a346c5aa8cbf111e45549928d211a22127c00992dd0776080460a40038aca159c0018cf11a360c845aa8cbf0e1a223c8aa93251a56348468886950b7634a496e820103ee305466383bb008a4d3c9a49356800700b404185610aca159c3858cad017a455401484ad000608c428c8087227e080c0fd8ce109a2016c66182a30576337a001c5650ace1c2c65691550e1201b42b08ceb1a1e098416082df10b6000c28184c106d900a62b285670e1632b48aa870900da19cc35080291a1e34741d28cff040207dc6098061198900a6656823119ca33a436d8ce10052077c36283111409020e2b28567061e020c01680b904ba339c678830b0e16) (q (ReplayFast.packedGroup 6 0x16c022801300a201542e48205039a049c303839080a30edc1dd80bd0242033a022c0030e2e1bc43798f0d114610d422d8009003e2e2400187170cc6001c28c88a3195a009c01483e3073e079c0e640298de21bcc00185d522aa0e247fd81cd01aa10d404290c4804f007c5c48cad0006009c38b8f0d0a8e448c2c38fa10769009e5c48cad1146009c31581c500521e7452f80ec80530024203815501923fec07686cb0bfe02142c6843518e5009e656800308563e840aa401f8012046c00f80291a82011402888b50556084434287011a8248cc0588185116a228c0f881ef0bfe1934013862d2182168c0694051803e00a46a080030e2e3c34377801901a501160148d410012044c45180030b9207ec02287170de20d1a022c0450052350446081fb0012044c4518a750bfd011601480091a8207ec2e4801f0226228c2d285ad0de618b40de86970012073c2554029803e02bc004811f1146000c17a80291aba1b2c0228051019200ec315842480a3007c004811f015e0bd40148d5d0d96174c02280dd0cc6000c38a8051084a3d3c041c889039e0b6a028c01f0012047c08980af05ea00a46ae86cb0ba6011406e811b114602c40fd80570cc60aac001810d02aa4b3c1e684350432096c0d8815f0335011600f80af05ea00a46ae82ab0012047c08d8211048644142334029803e002408d811f005208340288243220a0072014c03108b62df409e8003003e02bc33182f50162228c014840f01924b3c17684c528723d0c37e40298006007c05786630e2a0bd42e28009023600c422d874d023e164c5be8425083a0ee4009802903b641a4088402981ca000c00f88a305263e4c0538311059e0c1c7ba8a04803f002408d8113023e000c022801f0122198c99080bb1ece1c5438b80310e9a00dc072841d0772004c1c080290526029c2428311060e0cfc22a82ee8053002408f811b07aa1714369845b0226000c83484d3022243ec05f401f8012047c02290230236044c45180031a821e5401a802708b60dac36686f30de2007c041801d0d0a028401484d901f500a6014820a8143350413182708107228c3a0803b0d55007e0018d41006a1e54004811b2046009c22d836b0d9a1bc437980bb023e011445180d9003e1c0400e803b01f60af406a9154807717240d540098076002429640279a82228c00186f51e1a061417d401f804e182c1ac4009807600241b1803b001202bc0418031003e028417a82ab246605da050c03b0a59007e01d80830062002405880af1146047410281ad010a07e429684bb0062079c1b588a30006198c17a9033030a1b2c919815503b21ffc3a787210272091c00f4083801202c401d80af0142020c17a40a18076000c6a088b5011b3c3422d4083a46212ca03cc36b0976065c21f874e80ef12ec38386b7109100ee040800901260284001808300260234048943b27ee03ac7b3932100f2541c03b801b00761c1c21380e7078237f486b89d480f30024049808d01d64c84310808303da004c32385c300f103ae0048093011a0244331943b0836190c03e80b102560df412284bb032e1d3c7719225018304ec5c2409380162fe2046c08d02620024058841b02564a2c049814706f9024e9e6928a811b023400480bb006a378a046c009000e02bc0fa8009015e03045e194f5011e023404980830026000c94585cf06d64c8c4d781cd0c3a139410f841f04420c8c0c08daf0bf90306a7a8009010607b4009869f0181020e004808308420e3401b85cd17f202ec84f8093011e53d424f82e88107000c79980090106170c07581e101221884a1d866305fe04ac8ec824901b622240948091287618840f085c3247618242698647167a2eac32b8ee282534a2c3048883086903ae04180eb0de61bc43818ddd03ba10d2075c0830012000c6f180eb04060f94792408380120f5420d849f17864b2c04181290e0646840e641298012106c0018de301d70ab40c7408387aa106c93b8091213e3d9c2974079a4b601e41148c250776361203ccd89045236d2035ce0f04523a32004c14d0c5e10bc00182230012541c79982e300c6004c300803b07ae005ca70849700d650a437c80e707ba1174327875c802f173c99286471b5e078a004cb470ee6075c00b842f0b9e000c37a8083024609244448245056204b418c80f50252002401e81e5007203948b08203044e111499291010ce601e434f80a7002608e463c80eb04ca0d52113c42f06321bd4094803d07ee190c16d8150825348943a785a08107085c18c802f098e4a440d684c504de1d3c8a68129082e4c9403b90e2802f10bc18c8003279250ec3818705000e005c04185a0844710bc2e78319000615dc06f93f70252048c0fc8205005e1104417801909e213ec27e89af0bea129412b4209997e0b6c6a7820884370ac41064209995a004ca418601196d070e2098c2a836f10547af41a58c0200720c7c03525160dac366418d8aee0dfc8f5889509e22a920c4c0e5079e0c4416483290585060639c8180830b0a9491841818c02018a0b5c0030e2e3c340e681e708b50596016845f08d611dc1d490f10ca20d4a0aac77b0da23fea0a0d4c507d2428a09dc5710ae60dac09bc0e5026e0c44197846105b904de19f8461060d045603f846103e60c24180833e821709641888294820f10d430484b90a25) (ReplayFast.packedGroup 6 0x1a4c02c8073010a0ee403593211ca5021670493211c9901ce08d8229044230ec9908c4a80b3046c1148221023e0f54009811307fe01641db83bd186e4c8462340598236047c63a8c49187220449908e0680a30f54009805100b20ecc62a4059876e0ef4629405187aa014400940438066007c004811f0236010c11e928b0e0e1c0c1ea80130226000c02c8221043e063c1fb808500e6095c108872b05520a7c16d80891c7e393472d87b91ac501ce00f928b06d6173c0ee81f703de01ca02cc033003e002408f811b008608f4945836b006a1c0c1ea80130226000c02c861b0c7a095c36681f717b243bc5e840598066007c004811f0236010c11e81dd02264c8c02c8085016e19340f7943d013e02d205bd28b06d6173c1ec807703ee02d68fb82c6810b007c945836b0b9e0774004811304a606ec0fb807380ee193202cc033003e002408f811b008608f4945932306d600d40ee870307aa004c089807303764a2c0f7821105521c1c0ee943d26461cbc1438059071e032c04484ce80e719342ab82fa80b34a2c99180af06d600d40ee870703de50f402b8211071e203c15480891cce3a6c743812f1ad5010e00f8703001200cc08d811f000607840488f61007e4a2c992841100f219340f782d9042100fe1ea8013007e01ac02183b918ae08a461d40438e3a3a1a01fc3d5002600fc38783bd0dbe0eca01fc3b707763da2019c01f001200cc6558cb70c4200fc0098cbf0086048434f804900b20eec03986748093173420986468087007c0198cab1696000c2718043197e1c0c9e4803f002632dc2b683b700b20124093824101c6036c19d829d160901ce114822f1809016611a887319c90126019801f197e1c1c65e8cb700921b6c434404982e60022021c03f002600cc65b8089197d00fe024849d00660214271801f19562d2c0018cbf0e064f240248493042e121c0a18213041a15340cb862100861734871849f00124c5428c81c70b6a05b401f4049810a00cc65592cd024d010e249849f0c8d00ce01980850066007c0218b550092124c24f9324809301240218b5500660cac0e8812704920074122827c808700cc156801f0632002400187030e0e010c321849f113e0f540e88127244a45541b58059029614442a680991f59010e00f87070066173c00480730232124c4d79325102a02d433d802503c60eac07a801d049a0a3402180b7007215ec9a18374816f336c91286db05b2030a05ac01f007a0a840e14073803e1c1c3818033055a173c18c80090006227c1ea81d1024e48941b5805904d222aa02cc36b035e146416c8f9f0a1d012601982ad003e0c6400480030ae2072424e849b0a2a4bd444f87030e0e4894042807307aa07440938c730092135405a809504e6195c0cd4049a44a173c8aa864701aa143c30e40458c020112019c04900263b5c040877b008a14841dd80328093004c00f804900b21a7c0d2409d80263d5c99280d681131d040c04059809201640098ed701021dec06b40598176007c02c86430e6e3d5c0408127048a084406f8089080901660248013003e4c940c080b68093007c38387030026002400181e3013a15c48a1858f0e82018c99280bb00921034134803d070e3fec3bd809b27920bb403c8f530552031a024c50d003e078c3a093250012163c38183190c5e03d400186f90cf23d3c0668059022e131c0d6874f048e01241178d1f0cfe344a024cce90f8e38846a380491d310336066822f00a33a340288c56819b01c43d58c1081770904922409d803e078c2e78081013a190c05b82410486049c20481f70176116c44482da8177078c00f87070e06000c1b587e5017608bc5b093c9047e15aa05fc889079d02ee00f800317b217f49e4823f0df902de004801f0c863b5c3bd8a73010218842e7821105b2489422d836705b600149728d4f169e05a204ec01f03c602047ab93250d3e1cdc0938241048a037c119821101130b6407280a7062212f2028c3b91d0d01162998e9c8067316c1178c148053173c3109325013a1a4c0a94027800619ec04e85210e0618642a6822f16b9007e00f8045004e00a424f836528f500a6019801f004e01140148009003a0eac6569233171203d404280cf00a2046424380b702f208bc0c1823b17ba35b46a4819d00860224908875f0ec23d6c3b687a726aa388c11f81f7075e3fc41a18291060e0cfc18980cd0a1610e42b740b7803a01442288b89195a19241218211055603947fd8135021e0c44183405197122c1c1384033804e00a400f804506421c045c48033093a0074138824928f5009e00481cf0052007c0228321195a17dc2e99233004e228c028923108b603947fd8203070248ec2698ff124de3cf400e8403203e19241e480bf0c6e04cc344832f087602da028c01f195a081401480452466009c15586d122aa014428c90ec80a3007c5c48cad00520aac1b58003008a0c843809233004e192c451848707ea153404d820503ca08aa022c01f195a00a42e98027171200240098f5700b6014402a820501ee02f408c80bb008a116a05dc0030dea1c542c786a105b63d0c4444045802632b47ab820501ee02f42e98b891146000c36580dd008a1c542c786a105b6128c8c98283014322247a740458e020c82014c027003e2e2465688a30012000c38b87110dde198c00380970052)))) (q (q (ReplayFast.packedGroup 6 0x2465688a30006004438a87110de2174c12888008023002406780110192016c783883500260eec02a40118e82000c00488a30ab62e246568001005a3b5c00a801b00fe142c95880110e2e3f4c3728663012e04043e1845103aa47ac02e83152416053c173401180122e2465687410002000c76b801500363d3c1b591550c9600b491987010d960aac2a680ad1fe2456c0bb84d1013600440ea8519043a06bc1f7401b8002000c7869233054a0aac1d681d502ed00563a08001005a000c053845b01ca0c4478680a9140a0c1c35d90db05222dd2008c0cf171232b405e810101ee042408282450026338c9e8820e8013000401686430012006c34d869f003232ac96685ee8013190c000802d00060024008928b014e48947fd83110616001c01284510d3e005401180fd0482198c10881510e260b2c18386bb02b10056053830b0622190c000849b21e23eac009802d067e0bbc00a84a1140a149c28240259ff6000400180270e82145c2c840118012190c00080110e821a7c01280271dae4552013c02d07aa014412e822f09d601c2012c6430033000405c40118c86000405c800903ba000c00880190c2d007e04b80fc803b000c331805880330004016800316aa03f40f880970cc623a2004c1dd000601ac00440118b4e1b2c0b840098d3a1a6c0ee86390c7e000401680032516029c7fd8203219a1844303801300ea05c43598bb5020608bc14880088003000c00f80330b86010c18c80010c8618e434d869d0c22181c035801300ea05c40538e630d6616ac8d280110032080c5da822f00120a041488c8c803300cc00f827700010046102820706bd002667e8cfb0772302a000c0430632007c01985c3009a081400c80010c424c9400481e90022003c10e872f01b60b6c0ad81268013007c0268001264a188400c80330086170c0048007007a00e40f2821d14e6009408c824901be091444480e5003a073c09b8843031212f468b819d1af90096310821d264a08140938497064e0b6a008c01f009a0004992862100321c0c019820503f6007402185c303d20044093849709260124204801300660814021801f0b8607a4008812708a20dac18c85f70c5e03d4001804128760cd403f809b004e0f845cb83db0a120b4c012805f045e1d7c5b28ecb1699010610b8079004100463108097034e09143a7821c8003007c0218319009a006438180010022010402b888516a21c1c00481c11dae01942bd85be80cb00f42628624808300e43b182fa8023000402b8043110a2d4400c8033009a080c00f8163002214641d08d2f09fe1d8c1ab82f2802300cc0268009008608140b18ed7003e170c02080190e0e336c40a888516a203d43bd867b0b82009402f87610f6a00441fb83770af605bca3340118bee005a000c019006601340fd845b03ca0004008800f00660814021888516a2007c38183190012000c0e08069033615349508417110100060268033040a116c0f2805700fe010c40a81fb040600742fb801f0c5e03d476b800100261dec239933107fa19ec3fe822f004a207c41984310d11000603f845b102a0c642fb80f507561464000815f0ebe142c0108f5b0c16045416991b3045e1ff4419881f26be1a2202bc1cf001100660218b55006601340fd80430632007c2e180030c424c9402b80ed0e26137437786f50a62006416391fa80af00cc102804300064bd40a484970ef6049c59386f9048a3cf41f8404d808632fc00f80330b86010c65586210c8e000c5a584e300121c0c9e48081009a049c1248082809b007424b84930411010e00f80330b860194945836b00060774035804d0e0e1c0c0fd80350086002408d8113077e184c5e180af00ae0d8412b404d8006007c019806503ba4a2c035836b006a010c0f680130012044c08d811f29062f0c05784110bf201347b0406b8c721a6c30380e080cb010c0048113023e00cc00f806b00ee01942b88b9b170a03a413c819080cb007c019806b00ca09dc5e140658126007c0198009023e044c03580770b86000c20c81cd00e63b9400e80650c721a6c0b885ff08b501de7b185c30896187c13b864680cb024c0358043003e00cc2e185f7000601cc00e86390d3605c430b8e6305e21aec07281df06220192039c01f0066010c339948280d7010c004811b0226047c00f80330006002c0578643082202c4098807d1ec20304a41804d8bd2178c1a6404380661824004811b023e007c01985c30006010c00580af0842190c208863d01624764026928b040607ec094810d020e092c03b80c50335013602180090236007c21083e50c8601f401985c300160734026811f02623d840608ee32356195a021c01f0066170c026806b00860dac9458b9b01d22eaa026c2ad0831010e0048113003e00cc7b19479023e170c0018ee500864a8401a804d01d21a6c10a8646809b4bd400d804d0d0d01ae00f80330b861bcc38181cd0c8e077400d404380061b32019c01f001200cc08f811b008607b421080370b9a19541c284f3073e2fe400181cd0d99010e00480330236047c00f83d500260144110804300e602140f0806a810b31241db83bd188d01ce028822107aa004c965806b1ca639341dc8c4a80d7000c04886210cc600fc389928b0bfe01660f888e880870024019811b023e0144114822107aa004c00f80430c86) (ReplayFast.packedGroup 6 0x39401b909b003a123c0858592803b000c00280071096003400b80310002350404880b3006e1c042b8813d25e62f84700800900263c0c0c084b6803700640034017800e0014001801704ce1c5200bc00d000e000414b80b8801b001c0028009000200b4001800d1bba3fbc182885903c21bd438985cb017216dc208939f03aa48fc031400d800e001400480010006003400b8707003602e400581310c8a104416d85751a9e22fc34184ca8037001c00081fc802f003437a80050002000c09e8d4116fa005c315804b0a99005e00380051a82024400680031e1a002400080171a8213841068195066e09048f540179a820b6c6a78339009603fa006c007000a00040068f61026202e2006c03108b5001e00280090002000c65684e3169632ac31080070c8e170c2e6803f001a35d42548cbf09d20b6c381913b279100360028cad1956188400480070c8e170c2e6803f001a163c10d4007800a32b46558b4b09c6000c00393c90e061d5a003c005195a001c20484e300024e7c26f800d002b163c217400d800a32fa003c005195a19146558009000200b42f7809704924b5c444800705b6005a003c005195a001c6558001005a17bc12285490c8a025c96b8249111215b40048349037200e2003c005195a19146558001005a17bc04b92d704922224122856d09c600249cf806304c200e2002c01b001a001c0048001005a018c130801f171220543818005002a008c0808033051200740d98465020a0be415381f305c23322011c007001a007c00d80090722075a00ac005000e003400f8b890e0600544428001005a006c004806304c2531400e847d05b5007608081af0065001600f800d000e2e243838cdb0e0600544428001005a006c00481dd0006061c002847d07d2434c08086f9007a3fec16c91a90a1d00160c3801d030e20545c4802d00c6098408080330b1a0014a2687630552209c144810508fe1b6c0f181fb020a20cc15d847e800b2e242e7888516a2008c1639061009e03cc0be800505b207a2011c88516a20a9c1e5906105f20bcc0278053032e1ad4435817c803f00540068007000200b4001801f004e008c38b8025020210a421682451e9e3bec1528ffa804f009c003801f0ae20004016801b0012018c1308015001a000c2e78703006a0404935809704920cd412280330b1a3b5c01c8ce7057e210c74880a50076004c3bd83b30df2519c1f4804e80771f8c13580be8073018c016847708ca004c3f1832501ce0ca492c40358b9e00b40318261091e11f42c78123012e0924a1d8db9048a068c6169271063a02fa013c01f002a00340038003004e1c0c01a84090b1e048c04b943b048a06d201ac01f000609ea019cc29178a041464e4027800e007c00a800d000200b400180230e2e00940a68101085245e421681b31e9e00f40c282f680470054006800723de198c2c780970245007e00f801b802a003400381dd0012000400186ef0e7203b438b85cf0c7a05fc00d818703aa22b4091401b83ba173c0bf80a3055a006c09283348037028c15681dd0b9e05fc2ba8d5108b6058428c84ff073e01d435c8763053e134200ac015003600242e786470c3e44f40008023004e12a40788f82804f006c0068009264a005400e80068047006c0068009264a001c0008187003b163c0eb401580360034004932516a2221400185cf0c8e187430f913d000e00040168101012a05140d781870b1a3b5c00a915523b2463c029401b801a0024000802d1712033c00d8249003a008c05e8105021233ac676867700c5008e0068007004600962c7814c8047007400fc00700120b6a00ec00d00360024000855f027e03c40a6800103a9006e006800700120004016800302021f0c2c7801b0ba60b1200dc00d00020024003802d02021f0c2c7813f003a15247c1866f003500760068001005a040400480070f86163c09f85730c962e24001801b0dde19bc050854c80370034000802d0202002400383910f85003600080b9006a001c0048001005a003400d836b003a1c0c20d80b3233a05ec0478141055a213c009819108ee05d200ec01b06d60034003800100061e5400e87010e4500760048001005a000c38b86ef003a0984031401d80061c5c3778007001200740098faf003e06a424782da803f1bbc01a8007001200042ea81b706f60b6a00ec3ab0566000c38b86ef001a001c00481a905b6163c699401b83ba4a2c8e88d5d0b3605aa008cd5d0e2d003600091fc800f000400891fd00220024000802d0006001c9928715003e198a003c011002e3c3c008801703ba00240018013001a3fec8278fab23e2001ca1d866305fa1c4c031923900890036008800d002f0024000802d000603b407e8713012e198a006c1dd03ce092c0f280110012000401680fd012e09240e9943b003a198c3a8800d040609141a480d119e239dc1a180a5097900460088b54802b027400b4011806a413c0ee800103ce1a1405c841b084218f412585f90b4e004c21a83d48013000c0048011002a1c5437986f51f861a1200ac0110002006c05c91fd0036004400488a30006055c00a87171aba174c36582ab015a176c211401b8e8200440048031014e0c2c188813d000200b405c83eb09c20c1c0648f0b273e062c53b84630b25005645186f10de600ec22c854702ba1f340f580128023)) (q (ReplayFast.packedGroup 5 0xcd2006c00716aa001c007800d000a000400a86430e8200b4045819e802b1c1c3818007001e003465580050402131c4428b510006005435b861d0a9a4c8c1f48017010e064200bc00719560014100800903c6000400b40158e0e001c6558005040200240f18001002a005e66d83490f4a1b6c112847e802b001c007800d1956001401783190002000c00a802100ce3b5c04390e4802b01bc002400f800e32ac0028201005e131c4428b510632000c0078015002e1c1c34f80190d6e0f4a00cc61d082e4c8a00bc00716a900560038014801f001c00780158e062d52007c0070012078c4428b510002003c00a8413082e064c0c386bd002606045aa4015801e001c65585cf000a07e44428b51000626bc991861d012a095a007c00710d9002e0038319000a000c37a800b098e00bc2e7836b002e00540078217110a0bec83083f3030a3c8c3234017801600142638007063201ec00b800700022d543838cdb000a00240f188850016131c1b582010dea00b400181990a9a026407c4017842e00560058005098e001c18c807a801b0a24117822119a5002e0038319002a0bf4005800d0ada0014000802d00c611dc0cf4015801a001c005856d1956188418c8001002a32fc00b864505b605fc0924017800209b419680f101550036003800b0ada32ac00182171696138c37a80010c86003400a827f066e335c437400d89360594009400b800e072c0038cab00060004005800d0952005419b80f103190056003800109bd003637a8003000e32ac310800b0c8e172c00a8712801700240038cb709c60c640008409273e137c17e848f00c618040094009800e0c6400280010006170c10284e3169632ac310800b0d3a191c2048009042e0bb49cf84df000a000423e82fd268e414c0ff400b800a081413b8007000a081407780090dea001c0028205195618842e186470ada000c5a584e300021c4c00584df034209fca62848b10b5002e00486f500061c4c0038005040a15b4000802d0e72018c23b8013010e0012004c007000a08145a584e300060e6c65f4007800a00041a080050056000401680030032190c098841b084210441028201021a001c059817b011e268402386ef00c609848044007840a0ab410f8013044215142a18bd117aa0edc2fe4005800e000405c801700361c1c381800d0e72001c0028009000204c42e8800b0026108420d8571005a443c1a4806308ee3a4c5ea8e851ad20a3c3638e648017006c003842108360014098800b002e1c1c381800d0ae20004334822d23b213b41cf828f0d720f1200dc00d002e1ce400380050012000401680311a82024400d80b300c6) (q (ReplayFast.packedGroup 3 0x4304175400f80c201b2006c007001632b42e981e7000e000c046400b80160244002800120a1002e0048005000e0a6400080031a821e54102800b01663b9438082010579002e00380030a7a0dac0084009800e000c38a86f500123fbc34240098642001e0028007001232fc100800e80130054006800b0c42087404d8f4f0012001c18c80050002000c3818019098e0cd41b5801709de2d3c32181bf02cd006627182cc802f026c26381f906d600a200ac00d0016001c0028001000615c400a87030e824f2425c84e3040207e413a8349175d005600180050a2e16540b9800f801a002c0048007000632fc1d882b90e0a) (ReplayFast.packedGroup 2 0x3800b195a00042ea800505323b5c3ec4001800e002c5c48cad000a0a6445180030002448c21591a30e2e3d3c03d9230800300140438007001632b4002800d04023fc414c81e906d6081402a864b1712002445180010006004c0448ed700de1b6c007870124660614458807b26da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35032 : (runProg 6 (evenMask 217) (s35032,get4 s35032 0) p35032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h60 h64 h76 h78 h84 h87 h88 h91 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s35032 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1029 84),(R Z5149 u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1967,Z6714,Z1967,Z1967⟩,⟨(R u60 Z2645 60),Z7451,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4149 u78 78),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u30 Z1308 30),Z5599,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2079,(R Z6889 u88 88),Z2079,Z2079⟩,⟨Z2852,(R Z7665 u88 88),Z2852,Z2852⟩⟩,⟨⟨Z363,Z4556,Z363,Z363⟩,⟨(R u30 (R u22 Z1521 22) 30),Z5782,(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨Z2242,Z6999,Z2242,Z2242⟩,(R u126 Z3185 126)⟩,⟨⟨(R u76 Z617 76),Z4780,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1772,(R Z6244 u16 16),Z1772,Z1772⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7295 u16 16) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 (R u22 Z1097 22) 30),(R Z5171 u78 78),(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨Z1988,Z6758,Z1988,Z1988⟩,⟨(R u113 Z2714 113),(R Z7507 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z247,(R Z4186 u78 78),Z247,Z247⟩,⟨Z1337,Z5633,Z1337,Z1337⟩,⟨Z2095,(R Z6925 u16 16),Z2095,Z2095⟩,⟨Z2883,(R Z7683 u88 88),Z2883,Z2883⟩⟩,⟨⟨Z397,Z4575,Z397,Z397⟩,⟨Z1582,Z5824,Z1582,Z1582⟩,⟨(R u45 Z2301 45),(R Z7030 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z724,Z4862,Z724,Z724⟩,⟨(R u107 Z1819 107),Z6320,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2509 113),(R Z7326 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3575⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R u87 Z1186 87),Z5241,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2021,Z6800,Z2021,Z2021⟩,⟨Z2772,Z7589,Z2772,Z2772⟩⟩,⟨⟨Z302,Z4236,Z302,Z302⟩,⟨(R u27 Z1366 27),Z5720,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2175,Z6946,Z2175,Z2175⟩,⟨(R u60 Z2960 60),Z7809,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z478,Z4636,Z478,Z478⟩,⟨Z1625,Z6034,Z1625,Z1625⟩,⟨(R u109 Z2322 109),Z7103,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u76 Z808 76),Z4893,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1859,Z6434,Z1859,Z1859⟩,⟨(R u49 Z2530 49),(R Z7354 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3651⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4010,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u22 Z1217 22),Z5272,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2057,Z6842,Z2057,Z2057⟩,⟨(R u87 Z2822 87),(R Z7629 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z335,Z4514,Z335,Z335⟩,⟨(R u30 Z1468 30),Z5756,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R (R u43 Z2225 43) u59 59),(R Z6972 u88 88),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z4755 u78 78),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6082,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7215 u88 88),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3352⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5118 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1898 45),(R Z6480 u88 88),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2591 49),Z7418,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3769,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z5153 u78 78),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1972,(R Z6719 u88 88),Z1972,Z1972⟩,⟨(R u84 Z2664 84),Z7469,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4153 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 Z1313 30),Z5608,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2083,Z6904,Z2083,Z2083⟩,⟨(R Z2861 u64 64),(R Z7669 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z372,Z4562,Z372,Z372⟩,⟨(R u30 (R u22 Z1527 22) 30),Z5791,(R u30 (R u22 Z1527 22) 30),(R u30 (R u22 Z1527 22) 30)⟩,⟨(R u43 Z2247 43),(R Z7015 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u126 Z3196 126)⟩,⟨⟨(R u45 Z627 45),Z4830,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1780,(R Z6253 u16 16),Z1780,Z1780⟩,⟨Z2478,(R Z7302 u16 16),Z2478,Z2478⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3843,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u30 (R u22 Z1106 22) 30),(R Z5177 u78 78),(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨Z1993,(R (R Z6767 u16 16) u88 88),Z1993,Z1993⟩,⟨(R u113 Z2725 113),(R Z7560 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u22 Z263 22),Z4204,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1347,Z5643,Z1347,Z1347⟩,⟨Z2099,(R (R Z6931 u16 16) u64 64),Z2099,Z2099⟩,⟨(R Z2891 u88 88),Z7695,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z403 u88 88),Z4587,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u27 Z1591 27),Z5842,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 Z2309 45),(R Z7035 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3244⟩,⟨⟨(R Z748 u16 16),Z4868,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1833,(R Z6346 u64 64),Z1833,Z1833⟩,⟨(R u113 Z2513 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1190 87),Z5258,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2044,Z6812,Z2044,Z2044⟩,⟨Z2787,Z7610,Z2787,Z2787⟩⟩,⟨⟨Z315,Z4240,Z315,Z315⟩,⟨(R (R u27 Z1386 27) u59 59),Z5732,(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,⟨Z2195,(R Z6959 u88 88),Z2195,Z2195⟩,⟨(R u126 Z2978 126),Z7818,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u76 Z489 76),Z4656,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6042,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2326 109),(R Z7114 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3315 u124 124)⟩,⟨⟨Z812,(R Z5060 u78 78),Z812,Z812⟩,⟨Z1875,(R Z6454 u88 88),Z1875,Z1875⟩,⟨(R u113 Z2552 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4024,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u27 Z1255 27),Z5286,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2061,(R Z6862 u64 64),Z2061,Z2061⟩,⟨Z2830,(R Z7639 u88 88),Z2830,Z2830⟩⟩,⟨⟨(R u87 Z342 87),Z4524,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1505,Z5762,Z1505,Z1505⟩,⟨(R u107 Z2229 107),(R Z6977 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u76 Z597 76),(R Z4760 u78 78),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1731,Z6096,Z1731,Z1731⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7232 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3373⟩,⟨⟨(R Z934 u86 86),(R Z5122 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u109 Z1918 109),(R (R Z6490 u64 64) u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2605 113),(R Z7424 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z5159 u78 78),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1979,Z6726,Z1979,Z1979⟩,⟨(R u84 Z2673 84),Z7475,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4160 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1319 30),Z5612,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2087,Z6911,Z2087,Z2087⟩,⟨Z2867,(R Z7675 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z380,Z4567,Z380,Z380⟩,⟨(R u30 (R u22 Z1536 22) 30),Z5798,(R u30 (R u22 Z1536 22) 30),(R u30 (R u22 Z1536 22) 30)⟩,⟨(R u107 Z2270 107),(R Z7021 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u126 (R Z3206 u94 94) 126)⟩,⟨⟨(R u109 Z657 109),Z4849,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u43 Z1789 43),(R Z6280 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2482,(R Z7307 u16 16),Z2482,Z2482⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 (R u22 Z1110 22) 30),(R Z5183 u78 78),(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨Z2002,(R (R Z6778 u16 16) u64 64),Z2002,Z2002⟩,⟨Z2737,(R Z7571 u88 88),Z2737,Z2737⟩⟩,⟨⟨Z286,Z4212,Z286,Z286⟩,⟨(R Z1355 u94 94),Z5709,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6938,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2921 113),Z7742,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4600,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u87 Z1606 87),Z5853,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2313 109),(R Z7060 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3261⟩,⟨⟨Z753,Z4876,Z753,Z753⟩,⟨Z1843,Z6386,Z1843,Z1843⟩,⟨(R u113 Z2517 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1194 87),Z5262,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2049,(R Z6821 u88 88),Z2049,Z2049⟩,⟨Z2801,(R Z7617 u64 64),Z2801,Z2801⟩⟩,⟨⟨(R Z326 u23 23),Z4432,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u60 (R u27 Z1420 27) 60),Z5739,(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨Z2204,Z6964,Z2204,Z2204⟩,⟨(R u126 Z2991 126),(R Z7831 u64 64),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u76 Z501 76),Z4676,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R Z1672 u88 88) u94 94),Z6052,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u45 Z2330 45),Z7158,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3321⟩,⟨⟨(R u76 Z822 76),(R Z5065 u78 78),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1884,(R Z6466 u88 88),Z1884,Z1884⟩,⟨(R u113 Z2556 113),(R Z7383 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4036,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1287,Z5294,Z1287,Z1287⟩,⟨Z2065,Z6869,Z2065,Z2065⟩,⟨Z2834,(R Z7646 u88 88),Z2834,Z2834⟩⟩,⟨⟨(R u87 Z346 87),Z4536,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1510,Z5768,Z1510,Z1510⟩,⟨(R u107 Z2234 107),(R (R Z6981 u64 64) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u76 Z605 76),(R Z4764 u78 78),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1749,Z6132,Z1749,Z1749⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7238,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3388⟩,⟨⟨(R u87 (R u84 Z969 84) 87),(R Z5139 u78 78),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨(R u109 Z1931 109),Z6548,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2616 113),(R Z7429 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z1083 87),(R Z5165 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1984,(R Z6736 u88 88),Z1984,Z1984⟩,⟨(R u49 Z2693 49),(R Z7482 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4170 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1325 30),Z5620,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2091,(R Z6917 u16 16),Z2091,Z2091⟩,⟨Z2874,(R Z7679 u88 88),Z2874,Z2874⟩⟩,⟨⟨Z388,Z4571,Z388,Z388⟩,⟨Z1575,Z5817,Z1575,Z1575⟩,⟨(R u107 (R u76 Z2277 76) 107),Z7025,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u109 Z664 109),Z4858,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u43 Z1802 43),Z6298,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2505 49),(R (R Z7320 u16 16) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1114 22),Z5237,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2015,Z6787,Z2015,Z2015⟩,⟨(R u126 Z2762 126),(R Z7575 u88 88),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4224,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u27 Z1361 27),Z5713,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6942,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2942,(R Z7802 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z455,Z4624,Z455,Z455⟩,⟨(R u87 Z1613 87),Z5954,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2317 109),Z7069,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u126 Z3293 126)⟩,⟨⟨Z773,Z4883,Z773,Z773⟩,⟨Z1850,Z6410,Z1850,Z1850⟩,⟨(R u113 Z2521 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3637⟩⟩,⟨⟨⟨Z141,(R Z3980 u78 78),Z141,Z141⟩,⟨(R (R u87 Z1198 87) u88 88),Z5268,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2053,(R Z6825 u88 88),Z2053,Z2053⟩,⟨(R u87 Z2817 87),Z7623,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z331,Z4452,Z331,Z331⟩,⟨(R u84 (R u76 Z1453 76) 84),Z5749,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u43 Z2214 43),Z6968,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3047 u91 91) u124 124),Z7837,(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4696,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R (R Z1677 u88 88) u94 94),Z6062,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u45 Z2336 45),Z7191,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3326⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5069 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1888,(R Z6474 u88 88),Z1888,Z1888⟩,⟨(R u49 Z2578 49),(R (R Z7396 u16 16) u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3683⟩⟩,⟨⟨⟨Z180,(R Z4138 u78 78),Z180,Z180⟩,⟨(R Z1304 u91 91),Z5303,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2069,(R Z6882 u64 64),Z2069,Z2069⟩,⟨Z2844,(R Z7661 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z356,Z4552,Z356,Z356⟩,⟨(R Z1516 u94 94),Z5774,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2238 107),Z6993,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u76 Z613 76),Z4774,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1768,(R Z6188 u88 88),Z1768,Z1768⟩,⟨Z2435,Z7266,Z2435,Z2435⟩,Z3417⟩,⟨⟨(R u84 Z1018 84),(R Z5143 u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1961,Z6616,Z1961,Z1961⟩,⟨(R u60 Z2633 60),(R (R Z7433 u64 64) u88 88),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1030 84),(R Z5150 u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1968,(R Z6715 u16 16),Z1968,Z1968⟩,⟨(R Z2651 u20 20),Z7464,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u76 Z185 76),(R Z4150 u78 78),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1310,Z5602,Z1310,Z1310⟩,⟨Z2080,Z6891,Z2080,Z2080⟩,⟨Z2853,(R (R Z7666 u64 64) u88 88),Z2853,Z2853⟩⟩,⟨⟨Z365,Z4557,Z365,Z365⟩,⟨(R u30 Z1522 30),Z5785,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u43 Z2243 43),(R Z7000 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u126 Z3186 126)⟩,⟨⟨Z618,Z4783,Z618,Z618⟩,⟨Z1775,(R (R Z6246 u16 16) u88 88),Z1775,Z1775⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7296 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u30 (R u22 Z1100 22) 30),(R Z5172 u78 78),(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z1989,(R Z6763 u64 64),Z1989,Z1989⟩,⟨(R u113 Z2718 113),(R Z7508 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z258,(R Z4187 u78 78),Z258,Z258⟩,⟨Z1341,Z5637,Z1341,Z1341⟩,⟨Z2096,(R Z6926 u16 16),Z2096,Z2096⟩,⟨(R Z2888 u88 88),(R (R Z7684 u64 64) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z400 u88 88),Z4576,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u27 Z1584 27),Z5827,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 Z2306 45),Z7031,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3237 u59 59)⟩,⟨⟨Z741,Z4863,Z741,Z741⟩,⟨(R u107 Z1827 107),Z6328,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2510 113),(R Z7327 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3869,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1187 87),Z5242,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2022,(R Z6805 u64 64),Z2022,Z2022⟩,⟨(R u126 Z2774 126),Z7593,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z304,Z4237,Z304,Z304⟩,⟨(R (R u27 Z1383 27) u59 59),Z5721,(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨Z2176,(R Z6947 u88 88),Z2176,Z2176⟩,⟨(R u60 Z2961 60),Z7812,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z483 u12 12),Z4645,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u30 Z1626 30),Z6036,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2323 109),(R Z7108 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u76 Z809 76),Z4894,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1862,Z6442,Z1862,Z1862⟩,⟨(R u113 Z2549 113),(R Z7355 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3652⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4012,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1221,Z5273,Z1221,Z1221⟩,⟨Z2058,Z6856,Z2058,Z2058⟩,⟨(R u87 Z2823 87),(R Z7633 u88 88),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u87 Z336 87),Z4515,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1484,Z5757,Z1484,Z1484⟩,⟨(R u107 Z2226 107),(R Z6974 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z4757 u78 78),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6086,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2360 109),Z7222,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3357⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5119 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1899 45),(R Z6484 u88 88),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2602 113),Z7419,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R Z5156 u78 78),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1973,Z6721,Z1973,Z1973⟩,⟨Z2666,Z7470,Z2666,Z2666⟩⟩,⟨⟨Z218,(R Z4154 u78 78),Z218,Z218⟩,⟨(R u30 Z1314 30),Z5609,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2084,(R Z6905 u88 88),Z2084,Z2084⟩,⟨(R Z2864 u64 64),(R (R Z7672 u64 64) u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z375 u16 16),Z4564,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u30 (R u22 Z1530 22) 30),Z5792,(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z7016,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u45 Z628 45),Z4832,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1781,(R Z6256 u16 16),Z1781,Z1781⟩,⟨Z2479,(R Z7303 u16 16),Z2479,Z2479⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3847,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1107 22),(R Z5178 u78 78),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1994,(R Z6769 u16 16),Z1994,Z1994⟩,⟨(R u113 Z2726 113),(R Z7567 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u22 Z267 22),Z4209,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1348,Z5646,Z1348,Z1348⟩,⟨Z2100,Z6933,Z2100,Z2100⟩,⟨(R Z2892 u88 88),(R Z7726 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z404 u88 88),Z4588,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u87 Z1600 87),Z5843,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2310 45),(R Z7036 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3246⟩,⟨⟨(R Z749 u16 16),Z4870,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1837,(R Z6348 u64 64),Z1837,Z1837⟩,⟨(R u113 Z2514 113),(R (R Z7332 u16 16) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1191 87),Z5259,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2046,Z6813,Z2046,Z2046⟩,⟨Z2790,Z7612,Z2790,Z2790⟩⟩,⟨⟨Z318,Z4252,Z318,Z318⟩,⟨Z1413,Z5733,Z1413,Z1413⟩,⟨Z2201,Z6960,Z2201,Z2201⟩,⟨(R u126 Z2979 126),Z7820,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z495,Z4660,Z495,Z495⟩,⟨Z1658,Z6044,Z1658,Z1658⟩,⟨(R u109 Z2327 109),(R (R Z7117 u64 64) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3317⟩,⟨⟨Z813,(R Z5062 u78 78),Z813,Z813⟩,⟨Z1876,(R Z6456 u88 88),Z1876,Z1876⟩,⟨(R u113 Z2553 113),(R Z7377 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4026,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u27 Z1258 27),Z5288,(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨Z2062,Z6863,Z2062,Z2062⟩,⟨(R u87 Z2831 87),(R Z7640 u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u87 Z343 87),Z4528,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1506,Z5763,Z1506,Z1506⟩,⟨(R u107 Z2230 107),(R Z6978 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u76 Z602 76),(R Z4761 u78 78),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1742,(R Z6098 u64 64),Z1742,Z1742⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7233 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3375⟩,⟨⟨Z936,(R Z5123 u78 78),Z936,Z936⟩,⟨(R u109 Z1924 109),(R (R Z6492 u64 64) u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2612 113),(R Z7426 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z5160 u78 78),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1981,Z6727,Z1981,Z1981⟩,⟨(R Z2675 u124 124),Z7477,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4164 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1320 30),Z5613,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2088,Z6913,Z2088,Z2088⟩,⟨Z2868,(R Z7676 u88 88),Z2868,Z2868⟩⟩,⟨⟨Z381,Z4568,Z381,Z381⟩,⟨(R (R u30 Z1542 30) u62 62),Z5802,(R (R u30 Z1542 30) u62 62),(R (R u30 Z1542 30) u62 62)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z7022,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R u126 (R Z3207 u94 94) 126)⟩,⟨⟨(R u109 Z659 109),Z4851,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u43 Z1792 43),(R Z6288 u16 16),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2483,(R (R Z7308 u16 16) u88 88),Z2483,Z2483⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1111 22),(R Z5186 u78 78),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2006,Z6780,Z2006,Z2006⟩,⟨(R u22 Z2738 22),(R Z7572 u88 88),(R u22 Z2738 22),(R u22 Z2738 22)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4216,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1356 u94 94),Z5710,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6939,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u113 Z2928 113),Z7748,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4604,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1607 87),Z5856,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2314 109),(R Z7062 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3262⟩,⟨⟨Z758,Z4878,Z758,Z758⟩,⟨Z1844,(R Z6402 u88 88),Z1844,Z1844⟩,⟨(R u113 Z2518 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5263,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2050,(R Z6822 u88 88),Z2050,Z2050⟩,⟨Z2804,Z7618,Z2804,Z2804⟩⟩,⟨⟨Z328,Z4436,Z328,Z328⟩,⟨(R u60 Z1426 60),Z5742,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2205,Z6965,Z2205,Z2205⟩,⟨(R Z2996 u124 124),Z7833,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z505,Z4680,Z505,Z505⟩,⟨(R (R Z1673 u88 88) u94 94),(R Z6054 u88 88),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u45 Z2331 45),(R Z7162 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3322⟩,⟨⟨Z823,(R Z5066 u78 78),Z823,Z823⟩,⟨Z1885,(R Z6468 u88 88),Z1885,Z1885⟩,⟨(R u113 Z2557 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4048,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1290,Z5298,Z1290,Z1290⟩,⟨Z2066,Z6870,Z2066,Z2066⟩,⟨Z2840,(R Z7648 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z348,Z4540,Z348,Z348⟩,⟨(R Z1513 u94 94),Z5769,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2235 107),Z6982,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u76 Z608 76),(R Z4767 u78 78),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1754,(R Z6172 u16 16),Z1754,Z1754⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7246,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3392⟩,⟨⟨(R u84 Z972 84),(R Z5140 u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u109 Z1936 109),Z6554,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2617 113),(R Z7430 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3827,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1084 87),(R Z5166 u78 78),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1985,Z6741,Z1985,Z1985⟩,⟨(R u113 Z2708 113),(R Z7485 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4172 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1326 30),Z5625,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2092,(R Z6919 u16 16),Z2092,Z2092⟩,⟨Z2877,(R Z7680 u88 88),Z2877,Z2877⟩⟩,⟨⟨Z390,Z4572,Z390,Z390⟩,⟨Z1576,Z5818,Z1576,Z1576⟩,⟨(R u45 Z2298 45),(R Z7026 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3211⟩,⟨⟨(R Z665 u78 78),Z4859,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1807,Z6300,Z1807,Z1807⟩,⟨(R u113 Z2506 113),(R Z7321 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 (R u22 Z1115 22) 30),Z5238,(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨Z2017,Z6788,Z2017,Z2017⟩,⟨Z2763,(R Z7576 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4228,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u27 Z1362 27),Z5716,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6943,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2946,Z7803,Z2946,Z2946⟩⟩,⟨⟨Z459,Z4626,Z459,Z459⟩,⟨Z1614,Z5956,Z1614,Z1614⟩,⟨(R u109 Z2319 109),Z7078,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u126 Z3294 126)⟩,⟨⟨Z774,Z4884,Z774,Z774⟩,⟨Z1853,Z6420,Z1853,Z1853⟩,⟨(R u49 Z2524 49),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3639⟩⟩,⟨⟨⟨Z148,Z3982,Z148,Z148⟩,⟨(R (R u87 Z1199 87) u88 88),Z5269,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2054,(R (R Z6828 u64 64) u88 88),Z2054,Z2054⟩,⟨Z2818,Z7625,Z2818,Z2818⟩⟩,⟨⟨(R u87 Z332 87),Z4456,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z5753,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u43 Z2216 43),Z6969,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u60 Z3067 60),(R Z7841 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4708,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1678,Z6072,Z1678,Z1678⟩,⟨(R u45 Z2338 45),Z7192,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3327⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5072 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1889,(R Z6476 u88 88),Z1889,Z1889⟩,⟨(R u49 Z2579 49),(R Z7410 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4140 u78 78),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1305,Z5306,Z1305,Z1305⟩,⟨Z2076,(R Z6883 u64 64),Z2076,Z2076⟩,⟨Z2846,(R Z7662 u88 88),Z2846,Z2846⟩⟩,⟨⟨Z357,Z4553,Z357,Z357⟩,⟨(R Z1517 u94 94),Z5775,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2239 107),Z6994,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u76 Z614 76),Z4777,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1769,(R Z6234 u16 16),Z1769,Z1769⟩,⟨(R Z2456 u64 64),(R Z7271 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3418⟩,⟨⟨(R u84 Z1019 84),(R Z5144 u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1964,(R Z6650 u64 64),Z1964,Z1964⟩,⟨(R u60 Z2636 60),Z7434,(R u60 Z2636 60),(R u60 Z2636 60)⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3765,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1031 84),(R Z5151 u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1969,Z6716,Z1969,Z1969⟩,⟨Z2660,(R Z7467 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u84 Z186 84),(R Z4151 u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1311,Z5603,Z1311,Z1311⟩,⟨Z2081,Z6895,Z2081,Z2081⟩,⟨Z2856,(R Z7667 u88 88),Z2856,Z2856⟩⟩,⟨⟨Z366,Z4558,Z366,Z366⟩,⟨(R u30 (R u22 Z1524 22) 30),Z5789,(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨(R u43 Z2244 43),Z7010,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u126 Z3189 126)⟩,⟨⟨(R u45 Z622 45),Z4827,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1778,(R (R Z6248 u16 16) u88 88),Z1778,Z1778⟩,⟨Z2475,(R Z7300 u16 16),Z2475,Z2475⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3835,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u30 (R u22 Z1103 22) 30),(R Z5173 u78 78),(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨Z1990,(R Z6764 u16 16),Z1990,Z1990⟩,⟨(R u113 Z2719 113),(R (R Z7511 u64 64) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4188 u78 78),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1342,Z5638,Z1342,Z1342⟩,⟨Z2097,(R Z6927 u16 16),Z2097,Z2097⟩,⟨(R Z2889 u88 88),(R (R Z7686 u64 64) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z401,Z4585,Z401,Z401⟩,⟨(R u27 Z1585 27),Z5828,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u45 Z2307 45),Z7032,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3238⟩,⟨⟨(R Z746 u16 16),Z4864,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1828 107),Z6334,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2511 113),(R Z7328 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1188 87),Z5243,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2026,(R Z6806 u88 88),Z2026,Z2026⟩,⟨(R u126 Z2777 126),Z7607,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z305,Z4238,Z305,Z305⟩,⟨(R (R u27 Z1384 27) u59 59),Z5726,(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨Z2177,Z6955,Z2177,Z2177⟩,⟨(R u60 Z2962 60),(R Z7816 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z484,Z4648,Z484,Z484⟩,⟨(R u30 Z1627 30),(R Z6038 u16 16),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2324 109),(R Z7112 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u76 Z810 76),Z4897,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1863,(R Z6446 u64 64),Z1863,Z1863⟩,⟨(R u113 Z2550 113),(R Z7357 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3653⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4016,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1226 u20 20) u23 23),Z5276,(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨Z2059,Z6857,Z2059,Z2059⟩,⟨Z2827,(R Z7637 u88 88),Z2827,Z2827⟩⟩,⟨⟨(R u87 Z340 87),Z4516,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1503,Z5760,Z1503,Z1503⟩,⟨(R u107 Z2227 107),(R Z6975 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3105⟩,⟨⟨(R u107 Z551 107),(R Z4758 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6090,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7227 u88 88),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3359⟩,⟨⟨(R u84 Z923 84),(R Z5120 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u45 Z1904 45),(R Z6486 u88 88),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2603 113),Z7420,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z5157 u78 78),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1975,Z6723,Z1975,Z1975⟩,⟨(R u84 Z2667 84),(R Z7473 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4155 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1317,Z5610,Z1317,Z1317⟩,⟨Z2085,Z6906,Z2085,Z2085⟩,⟨(R Z2865 u64 64),(R Z7673 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z377 u16 16),Z4565,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u30 Z1531 30),Z5796,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7017,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u45 Z631 45),Z4833,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1782,(R Z6261 u16 16),Z1782,Z1782⟩,⟨Z2480,(R Z7305 u16 16),Z2480,Z2480⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3848,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1108 22),(R Z5179 u78 78),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1995,(R Z6771 u16 16),Z1995,Z1995⟩,⟨Z2731,(R Z7568 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z269,Z4210,Z269,Z269⟩,⟨Z1353,Z5649,Z1353,Z1353⟩,⟨Z2101,(R Z6934 u88 88),Z2101,Z2101⟩,⟨(R u49 Z2902 49),Z7728,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z405 u88 88),Z4592,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1601,Z5846,Z1601,Z1601⟩,⟨(R u45 Z2311 45),(R (R Z7056 u16 16) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3258⟩,⟨⟨Z750,Z4871,Z750,Z750⟩,⟨Z1838,Z6350,Z1838,Z1838⟩,⟨(R u113 Z2515 113),(R (R Z7333 u16 16) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1192 87),Z5260,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2047,Z6814,Z2047,Z2047⟩,⟨Z2793,Z7613,Z2793,Z2793⟩⟩,⟨⟨(R Z321 u23 23),Z4426,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u27 Z1414 27),Z5734,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨Z2202,Z6961,Z2202,Z2202⟩,⟨(R u126 Z2989 126),(R Z7822 u64 64),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u76 Z499 76),Z4672,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1661,Z6046,Z1661,Z1661⟩,⟨(R u109 Z2328 109),Z7131,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3318⟩,⟨⟨(R u76 Z820 76),(R Z5063 u78 78),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1877,(R Z6462 u88 88),Z1877,Z1877⟩,⟨(R u113 Z2554 113),(R Z7378 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3672⟩⟩,⟨⟨⟨Z174,Z4028,Z174,Z174⟩,⟨Z1279,Z5291,Z1279,Z1279⟩,⟨Z2063,Z6865,Z2063,Z2063⟩,⟨(R u87 Z2832 87),(R (R Z7642 u64 64) u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z344,Z4530,Z344,Z344⟩,⟨Z1507,Z5764,Z1507,Z1507⟩,⟨(R u107 Z2232 107),(R Z6979 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3127 u62 62)⟩,⟨⟨(R u76 Z603 76),(R Z4762 u78 78),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1743,Z6114,Z1743,Z1743⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7234 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3382⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z5126 u78 78),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u109 Z1925 109),Z6518,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2613 113),(R Z7427 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3821,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1042,(R Z5161 u78 78),Z1042,Z1042⟩,⟨Z1982,(R Z6730 u64 64),Z1982,Z1982⟩,⟨(R u49 Z2682 49),(R Z7478 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4166 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1323,Z5616,Z1323,Z1323⟩,⟨Z2089,Z6915,Z2089,Z2089⟩,⟨Z2869,(R (R Z7677 u64 64) u88 88),Z2869,Z2869⟩⟩,⟨⟨Z383,Z4569,Z383,Z383⟩,⟨Z1572,Z5806,Z1572,Z1572⟩,⟨(R u107 Z2273 107),Z7023,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u126 (R Z3208 u94 94) 126)⟩,⟨⟨(R u109 Z660 109),Z4853,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u43 Z1793 43),(R (R Z6289 u16 16) u64 64),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2484,(R Z7312 u16 16),Z2484,Z2484⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 (R u22 Z1112 22) 30),(R Z5189 u78 78),(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨Z2009,(R Z6781 u88 88),Z2009,Z2009⟩,⟨Z2746,(R Z7573 u88 88),Z2746,Z2746⟩⟩,⟨⟨(R Z295 u78 78),Z4220,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1358 u94 94),Z5711,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6940,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2934 113),Z7797,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z443 65),Z4608,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1608,Z5859,Z1608,Z1608⟩,⟨(R u109 Z2315 109),(R Z7065 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3263⟩,⟨⟨Z761,Z4879,Z761,Z761⟩,⟨Z1847,(R Z6404 u88 88),Z1847,Z1847⟩,⟨(R u113 Z2519 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3934,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5264,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2051,(R Z6823 u88 88),Z2051,Z2051⟩,⟨(R Z2813 u23 23),Z7619,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u87 Z329 87),Z4444,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u84 Z1450 84),Z5743,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2206,Z6966,Z2206,Z2206⟩,⟨(R u107 Z3037 107),Z7834,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z510 u78 78),Z4692,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1675 u88 88) u94 94),(R Z6056 u88 88),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u45 Z2333 45),(R Z7166 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3323⟩,⟨⟨(R Z827 u78 78),(R Z5067 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1886,(R Z6470 u88 88),Z1886,Z1886⟩,⟨(R u113 Z2558 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4122 u78 78),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1301 u91 91),Z5299,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2067,Z6871,Z2067,Z2067⟩,⟨Z2841,(R Z7649 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z353,Z4549,Z353,Z353⟩,⟨(R Z1514 u94 94),Z5770,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2236 107),Z6990,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u76 Z610 76),Z4771,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1755,Z6182,Z1755,Z1755⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7247 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3395⟩,⟨⟨(R u87 Z981 87),(R Z5141 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1939,Z6560,Z1939,Z1939⟩,⟨Z2626,(R Z7431 u88 88),Z2626,Z2626⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1093 u86 86),(R Z5167 u78 78),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1986,Z6742,Z1986,Z1986⟩,⟨(R u113 Z2712 113),(R Z7487 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4174 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1327,Z5627,Z1327,Z1327⟩,⟨Z2093,(R (R Z6920 u16 16) u88 88),Z2093,Z2093⟩,⟨Z2878,(R (R Z7681 u64 64) u88 88),Z2878,Z2878⟩⟩,⟨⟨Z392,Z4573,Z392,Z392⟩,⟨(R u27 Z1578 27),Z5819,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 Z2299 45),Z7027,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u30 Z688 30),Z4860,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u107 Z1815 107),(R Z6302 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2507 113),(R Z7322 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1118 22),Z5239,(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨Z2018,Z6789,Z2018,Z2018⟩,⟨(R u126 Z2768 126),(R (R Z7577 u64 64) u88 88),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4230,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u27 Z1363 27),Z5718,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2155,Z6944,Z2155,Z2155⟩,⟨(R u60 Z2949 60),(R Z7807 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z466,Z4628,Z466,Z466⟩,⟨(R u87 Z1618 87),Z5978,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2320 109),(R Z7081 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3298⟩,⟨⟨Z775,Z4885,Z775,Z775⟩,⟨Z1856,Z6422,Z1856,Z1856⟩,⟨(R u49 Z2525 49),(R Z7351 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3641⟩⟩,⟨⟨⟨Z154,Z3984,Z154,Z154⟩,⟨(R u22 Z1215 22),Z5270,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2055,Z6833,Z2055,Z2055⟩,⟨(R u87 Z2820 87),(R Z7626 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z333,Z4468,Z333,Z333⟩,⟨Z1466,Z5754,Z1466,Z1466⟩,⟨(R u43 Z2221 43),(R Z6970 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),Z7843,(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4720,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6074,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2356 109),Z7200,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3337⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5116 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1890,(R Z6477 u88 88),Z1890,Z1890⟩,⟨(R u49 Z2587 49),(R Z7411 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4146 u78 78),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1306 u91 91),Z5309,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2077,(R Z6885 u16 16),Z2077,Z2077⟩,⟨Z2847,(R Z7663 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z359,Z4554,Z359,Z359⟩,⟨Z1518,Z5778,Z1518,Z1518⟩,⟨(R u107 Z2240 107),Z6995,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u76 Z615 76),Z4778,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1770,(R Z6236 u16 16),Z1770,Z1770⟩,⟨(R Z2457 u16 16),Z7280,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3451⟩,⟨⟨(R u84 Z1024 84),(R Z5147 u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1965,Z6677,Z1965,Z1965⟩,⟨(R u60 Z2639 60),Z7442,(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3767,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1035 84),(R Z5152 u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1970,Z6718,Z1970,Z1970⟩,⟨(R u84 Z2661 84),Z7468,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R Z4152 u78 78),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u30 Z1312 30),Z5607,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2082,(R Z6900 u64 64),Z2082,Z2082⟩,⟨Z2859,(R Z7668 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z369,Z4560,Z369,Z369⟩,⟨(R u30 Z1525 30),Z5790,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z7012,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u45 Z625 45),Z4828,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1779,(R Z6252 u16 16),Z1779,Z1779⟩,⟨Z2477,(R Z7301 u16 16),Z2477,Z2477⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3842,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u30 (R u22 Z1104 22) 30),(R Z5174 u78 78),(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨Z1991,(R Z6766 u16 16),Z1991,Z1991⟩,⟨(R u113 Z2720 113),(R Z7551 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z262,Z4202,Z262,Z262⟩,⟨Z1343,Z5642,Z1343,Z1343⟩,⟨Z2098,(R Z6928 u16 16),Z2098,Z2098⟩,⟨(R Z2890 u88 88),(R (R Z7687 u64 64) u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z402 u88 88),Z4586,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1588,Z5838,Z1588,Z1588⟩,⟨(R u45 Z2308 45),(R Z7033 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3242⟩,⟨⟨(R Z747 u16 16),Z4867,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1830 107),Z6336,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2512 113),(R Z7329 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1189 87),Z5246,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2043,Z6811,Z2043,Z2043⟩,⟨(R Z2783 u86 86),Z7608,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z309,Z4239,Z309,Z309⟩,⟨(R (R u27 Z1385 27) u59 59),Z5727,(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨Z2178,(R Z6958 u64 64),Z2178,Z2178⟩,⟨(R Z2971 u62 62),(R Z7817 u64 64),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u76 Z488 76),Z4652,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u30 Z1636 30),(R Z6040 u16 16),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u109 Z2325 109),(R Z7113 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3310⟩,⟨⟨Z811,Z4900,Z811,Z811⟩,⟨Z1869,(R Z6450 u88 88),Z1869,Z1869⟩,⟨(R u113 Z2551 113),(R Z7358 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3654⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4020,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1254,Z5281,Z1254,Z1254⟩,⟨Z2060,Z6858,Z2060,Z2060⟩,⟨(R u87 Z2828 87),(R Z7638 u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z341,Z4520,Z341,Z341⟩,⟨Z1504,Z5761,Z1504,Z1504⟩,⟨(R u107 Z2228 107),(R Z6976 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u107 Z556 107),(R Z4759 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6094,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7228 u88 88),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3363⟩,⟨⟨(R u84 Z924 84),(R Z5121 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u45 Z1905 45),(R Z6488 u88 88),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2604 113),(R Z7422 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1039 84),(R Z5158 u78 78),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1976,Z6725,Z1976,Z1976⟩,⟨(R u84 Z2670 84),Z7474,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4156 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1318 30),Z5611,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2086,Z6907,Z2086,Z2086⟩,⟨(R Z2866 u64 64),(R Z7674 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z379 u16 16),Z4566,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u30 (R u22 Z1533 22) 30),Z5797,(R u30 (R u22 Z1533 22) 30),(R u30 (R u22 Z1533 22) 30)⟩,⟨(R u107 Z2269 107),Z7018,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u45 Z634 45),Z4837,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1784,(R Z6268 u16 16),Z1784,Z1784⟩,⟨Z2481,(R (R Z7306 u16 16) u64 64),Z2481,Z2481⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u30 (R u22 Z1109 22) 30),(R Z5182 u78 78),(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨Z1996,(R Z6773 u16 16),Z1996,Z1996⟩,⟨Z2734,(R Z7570 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z277,Z4211,Z277,Z277⟩,⟨(R Z1354 u94 94),Z5708,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6936,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2916 u59 59),(R Z7732 u64 64),(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨(R u1 Z414 1),Z4596,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1602,Z5849,Z1602,Z1602⟩,⟨(R u45 Z2312 45),(R Z7058 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3260⟩,⟨⟨Z752,Z4872,Z752,Z752⟩,⟨Z1841,(R Z6354 u88 88),Z1841,Z1841⟩,⟨(R u113 Z2516 113),(R (R Z7335 u16 16) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3884,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1193 87),Z5261,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2048,(R Z6817 u64 64),Z2048,Z2048⟩,⟨Z2795,Z7614,Z2795,Z2795⟩⟩,⟨⟨(R Z323 u23 23),Z4430,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u60 (R u27 Z1417 27) 60),Z5738,(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨Z2203,Z6963,Z2203,Z2203⟩,⟨(R u126 Z2990 126),(R Z7826 u64 64),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u76 Z500 76),Z4674,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1670,Z6050,Z1670,Z1670⟩,⟨Z2329,Z7152,Z2329,Z2329⟩,Z3319⟩,⟨⟨(R u76 Z821 76),(R Z5064 u78 78),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1880,(R Z6464 u88 88),Z1880,Z1880⟩,⟨(R u113 Z2555 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z4032,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1286,Z5293,Z1286,Z1286⟩,⟨Z2064,(R Z6868 u64 64),Z2064,Z2064⟩,⟨(R u87 Z2833 87),(R Z7644 u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u87 Z345 87),Z4532,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1509,Z5767,Z1509,Z1509⟩,⟨(R u107 Z2233 107),(R Z6980 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u76 Z604 76),(R Z4763 u78 78),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1744,(R Z6124 u88 88),Z1744,Z1744⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7237 u64 64) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3384⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(R Z5138 u78 78),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R u109 Z1930 109),Z6540,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2614 113),(R Z7428 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1082 87),(R Z5164 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1983,(R Z6732 u16 16),Z1983,Z1983⟩,⟨(R u49 Z2686 49),Z7479,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4168 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1324 30),Z5618,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2090,(R Z6916 u64 64),Z2090,Z2090⟩,⟨Z2871,(R Z7678 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z384,Z4570,Z384,Z384⟩,⟨(R u27 Z1573 27),Z5807,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z7024,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,(R u126 (R Z3209 u94 94) 126)⟩,⟨⟨(R u109 Z663 109),Z4854,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u43 Z1801 43),(R (R Z6292 u16 16) u64 64),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2485,(R (R Z7319 u16 16) u64 64),Z2485,Z2485⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 (R u22 Z1113 22) 30),Z5236,(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨Z2012,Z6786,Z2012,Z2012⟩,⟨(R u22 Z2750 22),(R Z7574 u88 88),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R Z296 u86 86),Z4221,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1359 u94 94),Z5712,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6941,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2937 113),Z7798,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4620,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u87 Z1612 87),Z5865,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2316 109),(R (R Z7067 u16 16) u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u126 Z3292 126)⟩,⟨⟨Z772,Z4882,Z772,Z772⟩,⟨Z1849,Z6406,Z1849,Z1849⟩,⟨(R u113 Z2520 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3635⟩⟩,⟨⟨⟨Z139,(R Z3978 u78 78),Z139,Z139⟩,⟨(R (R u87 Z1197 87) u88 88),Z5267,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2052,(R Z6824 u88 88),Z2052,Z2052⟩,⟨Z2815,(R Z7622 u64 64),Z2815,Z2815⟩⟩,⟨⟨Z330,Z4450,Z330,Z330⟩,⟨(R u76 Z1451 76),Z5746,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u43 Z2212 43),Z6967,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3042 107),(R Z7836 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z512,Z4694,Z512,Z512⟩,⟨(R Z1676 u88 88),Z6058,(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u45 Z2334 45),(R Z7190 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5068 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1887,(R Z6472 u88 88),Z1887,Z1887⟩,⟨(R u49 Z2576 49),(R (R Z7394 u16 16) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4124 u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1302 u91 91),Z5302,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2068,Z6872,Z2068,Z2068⟩,⟨Z2843,(R (R Z7651 u64 64) u88 88),Z2843,Z2843⟩⟩,⟨⟨Z354,Z4551,Z354,Z354⟩,⟨(R Z1515 u94 94),Z5773,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2237 107),(R Z6991 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u76 Z612 76),Z4773,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1756,(R Z6186 u88 88),Z1756,Z1756⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7255,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3399⟩,⟨⟨(R u84 Z1017 84),(R Z5142 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1943,(R Z6568 u64 64),Z1943,Z1943⟩,⟨Z2628,(R Z7432 u88 88),Z2628,Z2628⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1096 22),(R Z5168 u78 78),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1987,(R Z6747 u64 64),Z1987,Z1987⟩,⟨(R u113 Z2713 113),(R Z7488 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z244,(R Z4176 u78 78),Z244,Z244⟩,⟨Z1335,Z5631,Z1335,Z1335⟩,⟨Z2094,(R Z6924 u16 16),Z2094,Z2094⟩,⟨Z2880,(R Z7682 u88 88),Z2880,Z2880⟩⟩,⟨⟨Z394,Z4574,Z394,Z394⟩,⟨(R u27 Z1579 27),Z5823,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 Z2300 45),Z7028,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z693 u16 16),Z4861,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1818 107),(R Z6304 u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2508 113),(R Z7325 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3572⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,⟨(R u87 Z1185 87),Z5240,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2020,(R Z6792 u64 64),Z2020,Z2020⟩,⟨(R u126 Z2771 126),Z7583,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z300,Z4232,Z300,Z300⟩,⟨(R u27 Z1365 27),Z5719,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2169,(R Z6945 u64 64),Z2169,Z2169⟩,⟨(R u60 Z2950 60),Z7808,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z477,Z4632,Z477,Z477⟩,⟨(R Z1621 u91 91),(R Z5982 u88 88),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u109 Z2321 109),(R Z7095 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3299⟩,⟨⟨Z776,Z4889,Z776,Z776⟩,⟨Z1858,Z6430,Z1858,Z1858⟩,⟨(R u49 Z2528 49),(R (R Z7352 u16 16) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4008,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u22 Z1216 22),Z5271,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2056,(R Z6838 u64 64),Z2056,Z2056⟩,⟨Z2821,Z7628,Z2821,Z2821⟩⟩,⟨⟨(R u87 Z334 87),Z4513,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u30 Z1467 30),Z5755,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u43 Z2223 43),(R Z6971 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R Z7847 u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4751 u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6076,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2357 109),(R Z7201 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3351⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5117 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1892 45),(R Z6478 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2588 49),Z7417,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4148 u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1307,Z5598,Z1307,Z1307⟩,⟨Z2078,Z6888,Z2078,Z2078⟩,⟨Z2850,(R Z7664 u88 88),Z2850,Z2850⟩⟩,⟨⟨Z360,Z4555,Z360,Z360⟩,⟨(R u30 Z1520 30),Z5779,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u107 Z2241 107),Z6997,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u76 Z616 76),Z4779,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1771,(R Z6240 u16 16),Z1771,Z1771⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7294 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3452⟩,⟨⟨(R u84 Z1025 84),(R Z5148 u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1966,Z6713,Z1966,Z1966⟩,⟨(R u60 Z2642 60),(R Z7443 u64 64),(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35032 ok35032)
