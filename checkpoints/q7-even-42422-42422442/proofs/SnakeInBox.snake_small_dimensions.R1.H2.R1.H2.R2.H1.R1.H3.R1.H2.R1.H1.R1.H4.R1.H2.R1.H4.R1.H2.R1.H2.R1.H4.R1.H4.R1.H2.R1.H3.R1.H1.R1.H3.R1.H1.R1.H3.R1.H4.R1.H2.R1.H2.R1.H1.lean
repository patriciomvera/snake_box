import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s40060 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 1134986279256293392) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 8265096207105371308084) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047274569) (lf 8707610878401625505806) (lf 7047274569) (lf 7047274569))) (node (node (lf 11476770955) (lf 3342703) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 1134993975837704220) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092016033906830) (lf 129757338238984) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718439) (lf 15973220462) (lf 17114718439) (lf 17114718439))) (node (node (lf 44531361882121) (lf 109962102112284) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098979476296319124) (lf 8264898036627138740254) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101272277) (lf 15839518828) (lf 15101272277) (lf 15101272277)) (node (lf 17114816747) (lf 11409162282) (lf 17114816747) (lf 17114816747))) (node (node (lf 2080595987) (lf 1008913530995081268) (lf 2080595987) (lf 2080595987)) (node (lf 106115691389089) (lf 9371810772940340330536) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345441441) (lf 140753058463752) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326223) (lf 16375513168) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3440975) (lf 1597587) (lf 1597587)) (node (lf 57728185999399) (lf 7822176171160722800656) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291179273090748661770) (lf 9371864829330008408128) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960491) (lf 1153025967741452302) (lf 7449960491) (lf 7449960491))) (node (node (lf 81000834017453136398098442) (lf 3391869) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040386703) (lf 927836086473162780) (lf 16040386703) (lf 16040386703)) (node (lf 696403) (lf 1062972117136277518) (lf 696403) (lf 696403)) (node (lf 16846332147) (lf 828752495148138532) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403094675) (lf 878296495940796446) (lf 10403094675) (lf 10403094675)) (node (lf 4362543157) (lf 7822230222052832739358) (lf 4362543157) (lf 4362543157)) (node (lf 1827037) (lf 140747017928712) (lf 1827037) (lf 1827037)) (node (lf 1153060609606975708) (lf 15838576688) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10551960982613777399822) (lf 1008911880586788928) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1613893) (lf 9371900844932887904296) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 90169349013516) (lf 1876131) (lf 1876131)) (lf 3473695))) (node (node (node (lf 13221666949) (lf 3490135) (lf 13221666949) (lf 13221666949)) (node (lf 101166412513444) (lf 9297969740255699828752) (lf 101166412513444) (lf 101166412513444)) (node (lf 100344827939109294114947140) (lf 9298167929425630068808) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788191944845393964) (lf 90170691289124) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 43431850270731) (lf 711647910458277904) (lf 43431850270731) (lf 43431850270731)) (node (lf 11215908654132547092496) (lf 954868679756480540) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 134704470204565) (lf 122606553006116) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664576181) (lf 130852890460196) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14295408787) (lf 1134993975837745182) (lf 14295408787) (lf 14295408787)) (node (lf 16845889707) (lf 8265060166213724373022) (lf 16845889707) (lf 16845889707)) (node (lf 6510321749) (lf 1071946878649925640) (lf 6510321749) (lf 6510321749)) (node (lf 17249067261) (lf 101167015591986) (lf 17249067261) (lf 17249067261))) (node (node (lf 12953329809) (lf 927853686511222860) (lf 12953329809) (lf 12953329809)) (node (lf 8412670172896167502018) (lf 9371810775139363586092) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 855760899175481356) (lf 7315693637) (lf 7315693637)) (lf 3309867))) (node (node (node (lf 891803995751956615) (lf 3260771) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1925291) (lf 7822347307946563190800) (lf 1925291) (lf 1925291)) (node (lf 1062970472097464460) (lf 9372081013107238862932) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826438324303) (lf 134151156957232) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10671480971) (lf 1008885487811190800) (lf 10671480971) (lf 10671480971)) (node (lf 64325255864341) (lf 1008919572671741980) (lf 64325255864341) (lf 64325255864341)) (node (lf 2023635) (lf 122607894986800) (lf 2023635) (lf 2023635)) (node (lf 206715971502168) (lf 1071947978161651750) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 10805764245) (lf 878307491996762156) (lf 10805764245) (lf 10805764245)) (node (lf 12953575583) (lf 7600833269868454576168) (lf 12953575583) (lf 12953575583)) (node (lf 1135030266232471756) (lf 17180262408) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3293443) (lf 882806687403638840) (lf 3293443) (lf 3293443))) (node (node (lf 88255274378863047984037892) (lf 1144037461594194016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893165191) (lf 9371954890327439704108) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 134149814779916) (lf 7449944167) (lf 7449944167)) (lf 3506487)))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 1106053) (lf 1106053)) (node (lf 127004935774343) (lf 6641539514444890226704) (lf 127004935774343) (lf 127004935774343)) (node (lf 1044953874296258756) (lf 9371954894725486215220) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13282128667113555558440) (lf 78070694674446) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624270987) (lf 3424627) (lf 13624270987) (lf 13624270987)) (node (lf 1062944631225090188) (lf 864783491727163420) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412361) (lf 1004396184787566604) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248936169) (lf 134151156957264) (lf 17248936169) (lf 17248936169))) (node (node (lf 10035389090457605750796) (lf 113262784528412) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3825623079) (lf 7084324430306089467934) (lf 3825623079) (lf 3825623079)) (node (lf 1843417) (lf 2097375) (lf 1843417) (lf 1843417)) (node (lf 2072701) (lf 134151828045866) (lf 2072701) (lf 2072701))) (node (node (lf 1302683) (lf 1144013272338382900) (lf 1302683) (lf 1302683)) (node (lf 106115624272032) (lf 8265042157312772997160) (lf 106115624272032) (lf 106115624272032)) (node (lf 1153045214564941984) (lf 9002650696090946486284) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522833) (lf 130857722298476) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409359877) (lf 3244369) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128485) (lf 6641602564839673528336) (lf 57727649128485) (lf 57727649128485)) (node (lf 15772278987) (lf 9371873836529263165504) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 10738630676) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835723) (lf 3506557) (lf 112711552835723) (lf 112711552835723)) (node (lf 130853293572238) (lf 1144008871808172060) (lf 130853293572238) (lf 130853293572238)) (node (lf 1728707) (lf 122606553661476) (lf 1728707) (lf 1728707)) (node (lf 9224480056519836713138) (lf 1044925280483147812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 878307491057238046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466985) (lf 7379562407478526738462) (lf 466985) (lf 466985)) (node (lf 1810587) (lf 10737811464) (lf 1810587) (lf 1810587)) (node (lf 2089087) (lf 1062953972912341040) (lf 2089087) (lf 2089087))) (node (node (lf 105014166282383) (lf 1135012670153392192) (lf 105014166282383) (lf 105014166282383)) (node (lf 46734412128261) (lf 7084360466799689891884) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892515) (lf 9002749775282748817420) (lf 1892515) (lf 1892515)) (lf 3195173))) (node (node (node (lf 1006706695) (lf 3490139) (lf 1006706695) (lf 1006706695)) (node (lf 127555698237604) (lf 7600923328666862616592) (lf 127555698237604) (lf 127555698237604)) (node (lf 100344827939107644646129676) (lf 9298113888429124780108) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127639725) (lf 140748495519780) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961376916589078724614) (lf 878300893047848976) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16308936883) (lf 918844280247222300) (lf 16308936883) (lf 16308936883)) (node (lf 9002984002601856041108) (lf 140752454975524) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664330421) (lf 1153025969217847332) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14295670933) (lf 1144001175226703902) (lf 14295670933) (lf 14295670933)) (node (lf 137451705614506) (lf 8265069173412979130398) (lf 137451705614506) (lf 137451705614506)) (node (lf 6241820749) (lf 11140382728) (lf 6241820749) (lf 6241820749)) (node (lf 17249067201) (lf 134152364916786) (lf 17249067201) (lf 17249067201))) (node (node (lf 1008911880453079184) (lf 1135019269370642508) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172895966150788) (lf 9298059827641410191404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 1062926485121531916) (lf 6778560549) (lf 6778560549)) (lf 3178801))) (node (node (node (lf 9740061023700435124228) (lf 3211625) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926672416811) (lf 9298167898639304491024) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028331806735) (lf 122605076070408) (lf 61028331806735) (lf 61028331806735)) (node (lf 1648386740300103758) (lf 855785095008075832) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 113810124955783) (lf 1144003925214478352) (lf 113810124955783) (lf 113810124955783)) (node (lf 101716973740197) (lf 1135023662652096540) (lf 101716973740197) (lf 101716973740197)) (node (lf 1826967) (lf 14160625712) (lf 1826967) (lf 1826967)) (node (lf 1693417238545760312) (lf 11140726822) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 14563942549) (lf 1008900885470511148) (lf 14563942549) (lf 14563942549)) (node (lf 140200686117023) (lf 9371720700947792756776) (lf 140200686117023) (lf 140200686117023)) (node (lf 1040479) (lf 12751192072) (lf 1040479) (lf 1040479)) (node (lf 3227913) (lf 129755123646526) (lf 3227913) (lf 3227913))) (node (node (lf 95119098552453) (lf 1144052852273938499) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259987013) (lf 7600923348458071916596) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 1153029266142167052) (lf 7449927719) (lf 7449927719)) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 8264852992934283558928) (lf 26940786663461) (lf 26940786663461)) (node (lf 127557845983430) (lf 7822320312737077985344) (lf 127557845983430) (lf 127557845983430)) (node (lf 15638241449) (lf 828740402130911246) (lf 15638241449) (lf 15638241449))) (node (node (lf 15944059559941) (lf 3424633) (lf 15944059559941) (lf 15944059559941)) (node (lf 12819194023) (lf 954855485616750620) (lf 12819194023) (lf 12819194023)) (node (lf 44535388905489) (lf 14966423564) (lf 44535388905489) (lf 44535388905489)) (node (lf 15973843176) (lf 747687701318516772) (lf 15973843176) (lf 15973843176))) (node (node (lf 87970662170764) (lf 123158389325852) (lf 87970662170764) (lf 87970662170764)) (node (lf 4228276263) (lf 7822194193255813709854) (lf 4228276263) (lf 4228276263)) (node (lf 761883) (lf 76969035268104) (lf 761883) (lf 761883)) (node (lf 1711436586065690716) (lf 12348489776) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10478164980977407000588) (lf 900825483422752832) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140750441873568) (lf 7822338313941447966760) (lf 140750441873568) (lf 140750441873568)) (node (lf 876647) (lf 765699906978791436) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 17181868148) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061833) (lf 8264916043329066860560) (lf 31339370061833) (lf 31339370061833)) (node (lf 1679437) (lf 9298167925027583557696) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 140747420860436) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552835717) (lf 3408255) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055115281) (lf 927840484519739420) (lf 26941055115281) (lf 26941055115281)) (node (lf 64327135043605) (lf 134151156957267) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415253) (lf 101166076067876) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 29139004465157) (lf 954849988058570782) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288703145) (lf 8265006123018195828766) (lf 106115288703145) (lf 106115288703145)) (node (lf 1728715) (lf 127554087092232) (lf 1728715) (lf 1728715)) (node (lf 141304358985975) (lf 127550328799280) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 8191210140627843072142) (lf 1144019866924638272) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747322053) (lf 9297969755648862617644) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 7231871351402665394188) (lf 1990819) (lf 1990819)) (lf 3162407))) (node (node (node (lf 2617368583) (lf 3440993) (lf 2617368583) (lf 2617368583)) (node (lf 10994736873683535806474) (lf 9371810759746200797200) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130305886871693) (lf 9372081008709192351820) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980484301) (lf 140748629737510) (lf 16980484301) (lf 16980484301))) (node (node (lf 87420906365067) (lf 878307490117713936) (lf 87420906365067) (lf 87420906365067)) (node (lf 1482805) (lf 1135017065582231580) (lf 1482805) (lf 1482805)) (node (lf 581655) (lf 1004403883113906214) (lf 581655) (lf 581655)) (node (lf 1135041812513849524) (lf 1153051257985663012) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 188435) (lf 864783498371137576) (lf 188435) (lf 188435)) (node (lf 1126004372394033306) (lf 9298113863140357341214) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 6241755165) (lf 11408850952) (lf 6241755165) (lf 6241755165)) (node (lf 141304224555201) (lf 12348686392) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 417827) (lf 1008919579315667022) (lf 417827) (lf 417827)) (node (lf 4899528711) (lf 9298077842039919706156) (lf 4899528711) (lf 4899528711)) (node (lf 15638241445) (lf 828739302619283468) (lf 15638241445) (lf 15638241445)) (lf 3195187))) (node (node (node (lf 9740205152083120300038) (lf 3195245) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 26941055082509) (lf 774706000279355420) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 122606955347976) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958123) (lf 1071957877122252856) (lf 1958123) (lf 1958123))) (node (node (lf 1187857) (lf 107212987154460) (lf 1187857) (lf 1187857)) (node (lf 134702322573477) (lf 1144052852273938460) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002143725928598) (lf 17181696048) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8389615723) (lf 17181229094) (lf 8389615723) (lf 8389615723))) (node (node (lf 972878685320429716) (lf 1144008874291871788) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 17114325151) (lf 9297969753449839362088) (lf 17114325151) (lf 17114325151)) (node (lf 2089183) (lf 15838576648) (lf 2089183) (lf 2089183)) (node (lf 3195149) (lf 13153992772) (lf 3195149) (lf 3195149))) (node (node (lf 99517413499013) (lf 774698303697944592) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 9371810779537410097204) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 140746884251660) (lf 15638257863) (lf 15638257863)) (lf 3522881)))) (node (node (node (node (lf 1204363) (lf 3490125) (lf 1204363) (lf 1204363)) (node (lf 31339370061863) (lf 6641584550441164013584) (lf 31339370061863) (lf 31339370061863)) (node (lf 7181279307) (lf 7600977398250670227520) (lf 7181279307) (lf 7181279307)) (node (lf 7449976939) (lf 129751902421006) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217805837) (lf 3539321) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583339) (lf 810742494416699420) (lf 16040583339) (lf 16040583339)) (node (lf 12396576851988690042896) (lf 14966439950) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1990771) (lf 8560036937906308562980) (lf 1990771) (lf 1990771))) (node (node (lf 10738606220) (lf 139651063988252) (lf 10738606220) (lf 10738606220)) (node (lf 1396146674166186006) (lf 7084360459103108497438) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 1007691) (lf 140746883694600) (lf 1007691) (lf 1007691)) (node (lf 141304224653533) (lf 12751192112) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1279072873654419468) (lf 927847087293972544) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 614467) (lf 9298086847040151207976) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 87970326118412) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 8781713136357328388164) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3539285) (lf 10000375941) (lf 10000375941)) (node (lf 101716168335525) (lf 7379508356586416799760) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535388872717) (lf 9371873840927309676616) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 129752305074196) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891648401546) (lf 3539327) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1369129474381414440) (lf 1144013269854748700) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 134704738771141) (lf 1004403882979688484) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852564565) (lf 107763145932836) (lf 7852564565) (lf 7852564565))) (node (node (lf 10182981046450943836164) (lf 1008893184392323102) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105565532881064) (lf 8265042151815214858270) (lf 105565532881064) (lf 105565532881064)) (node (lf 1663131) (lf 90163174998024) (lf 1663131) (lf 1663131)) (node (lf 9445881521099733975230) (lf 140753058463792) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15100813471) (lf 954873085252239432) (lf 15100813471) (lf 15100813471)) (node (lf 117111478853765) (lf 7600923344060025405484) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 8707628891700623392780) (lf 7315726437) (lf 7315726437)) (lf 3326247))) (node (node (node (lf 11208351879) (lf 3539297) (lf 11208351879) (lf 11208351879)) (node (lf 15772000427) (lf 9371846788543219826704) (lf 15772000427) (lf 15772000427)) (node (lf 130306960629901) (lf 9371954909019137376334) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307497500845) (lf 101165807632432) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113809185431687) (lf 954842291477176336) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987412517) (lf 1008918473160097820) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777863) (lf 122606955397162) (lf 1777863) (lf 1777863)) (node (lf 17114783987) (lf 882796790993518630) (lf 17114783987) (lf 17114783987))) (node (node (lf 1302679) (lf 878300894926897196) (lf 1302679) (lf 1302679)) (node (lf 69823350956063) (lf 9372080983420424912926) (lf 69823350956063) (lf 69823350956063)) (node (lf 16980386013) (lf 107756703318024) (lf 16980386013) (lf 16980386013)) (node (lf 3227907) (lf 134152767569976) (lf 3227907) (lf 3227907))) (node (node (lf 1466531) (lf 1008922877850550356) (lf 1466531) (lf 1466531)) (node (lf 13893181639) (lf 8265096202707324796972) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 9395896332) (lf 16443547845) (lf 16443547845)) (lf 3424565))) (node (node (node (lf 2885787659) (lf 3211631) (lf 2885787659) (lf 2885787659)) (node (lf 11068532859376786292748) (lf 918821190502694940) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1071978770998051014) (lf 1728520) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17114718415) (lf 13154648132) (lf 17114718415) (lf 17114718415))) (node (node (lf 26939175854089) (lf 98966985670684) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702591025301) (lf 7379454321087469649950) (lf 134702591025301) (lf 134702591025301)) (node (lf 729173) (lf 14966882372) (lf 729173) (lf 729173)) (node (lf 16980599027) (lf 11408900138) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269787) (lf 900827139937992756) (lf 1269787) (lf 1269787)) (node (lf 175926223028280) (lf 7600923341861002149928) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348696) (lf 140750239547400) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162383) (lf 17181474884) (lf 3162383) (lf 3162383))) (node (node (lf 8412526040113757855906) (lf 918813493921284112) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874249) (lf 9298077846437966217268) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 87970460336142) (lf 16577781927) (lf 16577781927)) (lf 3227973))))) (node (node (node (node (node (lf 90117) (lf 3342663) (lf 90117) (lf 90117)) (node (lf 10847144904496058220550) (lf 1143993478645252112) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135754527527676485861384) (lf 9298113875234985246772) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274537) (lf 1153012773601722382) (lf 7047274537) (lf 7047274537))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 1144001175226662940) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523156041) (lf 17181696008) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718415) (lf 16375873652) (lf 17114718415) (lf 17114718415))) (node (node (lf 44533509398541) (lf 109964249595932) (lf 44533509398541) (lf 44533509398541)) (node (lf 1098977826827436180) (lf 9297915704756752678942) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564368585) (lf 15973736558) (lf 14564368585) (lf 14564368585)) (node (lf 2089211) (lf 127554758180906) (lf 2089211) (lf 2089211))) (node (node (lf 2080595979) (lf 1135006070465789987) (lf 2080595979) (lf 2080595979)) (node (lf 141300197744825) (lf 7527172394363048755240) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942040) (lf 1071986461069115400) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375377) (lf 2097232) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 8264898028930557345808) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893214411) (lf 7822347334334842257472) (lf 13893214411) (lf 13893214411)) (node (lf 16040960235) (lf 8707745986390446866446) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017453136398098436) (lf 3416479) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16040583311) (lf 954857684640038940) (lf 16040583311) (lf 16040583311)) (node (lf 680003) (lf 140752454795278) (lf 680003) (lf 680003)) (node (lf 16443662515) (lf 11006246948) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 878300893987373086) (lf 12013707411) (lf 12013707411)) (node (lf 466997) (lf 8264952079822667284510) (lf 466997) (lf 466997)) (node (lf 1810643) (lf 9932275720) (lf 1810643) (lf 1810643)) (node (lf 1153060609606910172) (lf 15972810800) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10551960982613777367054) (lf 1008911876090257472) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 46734412161093) (lf 9298167911833444024360) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 7010501415318493364236) (lf 1925351) (lf 1925351)) (lf 3490079))) (node (node (node (lf 13221798021) (lf 3539287) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962468516) (lf 9371756716550672252944) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100344237589254090412032012) (lf 9371954905720602493000) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980484331) (lf 828752502127525924) (lf 16980484331) (lf 16980484331))) (node (node (lf 17043571204103) (lf 878288798419763216) (lf 17043571204103) (lf 17043571204103)) (node (lf 1466419) (lf 1008911876090232860) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 1044957720103157796) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 134706483601589) (lf 134151425392676) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136283283) (lf 1134996726899245086) (lf 117110136283283) (lf 117110136283283)) (node (lf 12013887643) (lf 9298077834343338311710) (lf 12013887643) (lf 12013887643)) (node (lf 6510321741) (lf 140748494503944) (lf 6510321741) (lf 6510321741)) (node (lf 141304359002337) (lf 104465550524466) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 15100813457) (lf 954875282128011340) (lf 15100813457) (lf 15100813457)) (node (lf 7822338331541218279556) (lf 7527172396562072010796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 882782497342357516) (lf 7315693605) (lf 7315693605)) (lf 3326251))) (node (node (node (lf 40133315338247) (lf 3309923) (lf 40133315338247) (lf 40133315338247)) (node (lf 1417261) (lf 8265096187314162008080) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 9372081019704308629600) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438291535) (lf 17181179952) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 113810124955787) (lf 1008913528579162128) (lf 113810124955787) (lf 113810124955787)) (node (lf 64324987297813) (lf 1135020364117164060) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728663) (lf 679984) (lf 1728663) (lf 1728663)) (node (lf 206715971502136) (lf 140748628820006) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 12416376981) (lf 918841537910636588) (lf 12416376981) (lf 12416376981)) (node (lf 17114341567) (lf 7822194198753371848744) (lf 17114341567) (lf 17114341567)) (node (lf 1826911) (lf 12348489736) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 1098979471933440056) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414891845003001860) (lf 1144037463741677664) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 9372080991117006307372) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274567) (lf 17181016076) (lf 7047274567) (lf 7047274567)) (lf 3244351)))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 1138821) (lf 1138821)) (node (lf 15503515783) (lf 7084261372214724771856) (lf 15503515783) (lf 15503515783)) (node (lf 118760746303684) (lf 9372080995515052818484) (lf 118760746303684) (lf 118760746303684)) (node (lf 15638257865) (lf 1062927584633159694) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624500363) (lf 3252619) (lf 13624500363) (lf 13624500363)) (node (lf 129753983303820) (lf 900812289282998300) (lf 129753983303820) (lf 129753983303820)) (node (lf 44535523123217) (lf 122604942131212) (lf 44535523123217) (lf 44535523123217)) (node (lf 17248919785) (lf 140753058922600) (lf 17248919785) (lf 17248919785))) (node (node (lf 10035389090457605750792) (lf 116559171977244) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3825623063) (lf 7379472335485979164702) (lf 3825623063) (lf 3825623063)) (node (lf 1777865) (lf 1099000917779185732) (lf 1777865) (lf 1777865)) (node (lf 14020088513050675347548) (lf 17181261866) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269907) (lf 1144021519816441908) (lf 1269907) (lf 1269907)) (node (lf 140750441922744) (lf 9298059825442386935848) (lf 140750441922744) (lf 140750441922744)) (node (lf 1153045214564909216) (lf 1152999579327774732) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3195157) (lf 134156257230956) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483101701) (lf 3293521) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 7084324422609508073488) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893197963) (lf 8265096213702441074752) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 90169885884436) (lf 16846282987) (lf 16846282987))) (node (node (lf 95117487743109) (lf 3539325) (lf 95117487743109) (lf 95117487743109)) (node (lf 130854635782286) (lf 864790088797028380) (lf 130854635782286) (lf 130854635782286)) (node (lf 1990867) (lf 14966587440) (lf 1990867) (lf 1990867)) (node (lf 2007157) (lf 1098968476816900132) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 900827138461597726) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 7527136360068471586846) (lf 4362543157) (lf 4362543157)) (node (lf 1827019) (lf 101165807632392) (lf 1827019) (lf 1827019)) (node (lf 1720444884832075870) (lf 107757508788272) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 8191075032088930599054) (lf 1135014321366990912) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681079912863791333380) (lf 7379508371979579588652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 1153011673955860492) (lf 1990891) (lf 1990891)) (lf 3227941))) (node (node (node (lf 2617319431) (lf 3318163) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 7822284257551779889168) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 9371900864724097204300) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16980484325) (lf 91270202916902) (lf 16980484325) (lf 16980484325))) (node (node (lf 9961593089371192508422) (lf 864770297587589136) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 133602810945683) (lf 927851479636181020) (lf 133602810945683) (lf 133602810945683)) (node (lf 9003002017000365523092) (lf 1004396186532397094) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134705544077493) (lf 1044925280483409956) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136283269) (lf 1144003926154002462) (lf 117110136283269) (lf 117110136283269)) (node (lf 137451705614490) (lf 9298086841542593069086) (lf 137451705614490) (lf 137451705614490)) (node (lf 8389369941) (lf 1044926379994693640) (lf 8389369941) (lf 8389369941)) (node (lf 141304358772929) (lf 17181327410) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 303139) (lf 1144026466477916236) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 9371846803936382615596) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 140746883989516) (lf 15906709733) (lf 15906709733)) (lf 3211569))) (node (node (node (lf 9740205138888510980100) (lf 3309929) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 9371954874934276915216) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197523471) (lf 14966587400) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648386740300070990) (lf 101165807829048) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 13892706439) (lf 1143993478645571600) (lf 13892706439) (lf 13892706439)) (node (lf 101716973740181) (lf 1144030862041055260) (lf 101716973740181) (lf 101716973740181)) (node (lf 2023623) (lf 14965932080) (lf 2023623) (lf 2023623)) (node (lf 2056315) (lf 127554489745446) (lf 2056315) (lf 2056315))) (node (node (lf 14564139169) (lf 1008913530458210348) (lf 14564139169) (lf 14564139169)) (node (lf 1564831) (lf 7084360464600666636328) (lf 1564831) (lf 1564831)) (node (lf 778271) (lf 13153894408) (lf 778271) (lf 778271)) (node (lf 3293449) (lf 130854635290686) (lf 3293449) (lf 3293449))) (node (node (lf 125905692598437) (lf 1144052856904466556) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874311) (lf 7822284277342989189172) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 1044912086343876620) (lf 6912794663) (lf 6912794663)) (lf 3440961)))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 9297870661063897497616) (lf 31338833174565) (lf 31338833174565)) (node (lf 127557845983428) (lf 8265042170506912530496) (lf 127557845983428) (lf 127557845983428)) (node (lf 128108474212521) (lf 107761669537806) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 24740957921293) (lf 3449251) (lf 24740957921293) (lf 24740957921293)) (node (lf 11476983951) (lf 1008898681950502940) (lf 11476983951) (lf 11476983951)) (node (lf 53331750395921) (lf 1071979316256817164) (lf 53331750395921) (lf 53331750395921)) (node (lf 17181819116) (lf 6789149506826970382372) (lf 17181819116) (lf 17181819116))) (node (node (lf 87970662170764) (lf 138549404860444) (lf 87970662170764) (lf 87970662170764)) (node (lf 4228177943) (lf 8264916051025648255006) (lf 4228177943) (lf 4228177943)) (node (lf 680011) (lf 9395339272) (lf 680011) (lf 680011)) (node (lf 1711436585663037532) (lf 101160438923312) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1279072873654468628) (lf 900827140743299136) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1597507) (lf 8265060171711282511912) (lf 1597507) (lf 1597507)) (node (lf 843843) (lf 87970325856268) (lf 843843) (lf 843843)) (node (lf 3440925) (lf 140750239694910) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 2483200005) (lf 2483200005)) (node (lf 57728186064937) (lf 9297933711458680799248) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928820162635) (lf 9371954901322555981888) (lf 59928820162635) (lf 59928820162635)) (node (lf 9224444023324234301610) (lf 97866467393556) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 774698310208405636) (lf 3441023) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416605713) (lf 954862082686615580) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400632900) (lf 1004393987374891044) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566565) (lf 8560118002699601379364) (lf 8389566565) (lf 8389566565))) (node (node (lf 46731190509573) (lf 954852741804097566) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953526453) (lf 9298023791147809767454) (lf 12953526453) (lf 12953526453)) (node (lf 2056403) (lf 134151156957192) (lf 2056403) (lf 2056403)) (node (lf 141304358953199) (lf 129749620490288) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8191210140077751713934) (lf 1144021520621748288) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907840344261) (lf 9371756731943835041836) (lf 125907840344261) (lf 125907840344261)) (node (lf 1597603) (lf 8560036924712169029644) (lf 1597603) (lf 1597603)) (lf 3211559))) (node (node (node (lf 4764852231) (lf 3473761) (lf 4764852231) (lf 4764852231)) (node (lf 10994736873683535806474) (lf 7527172381168909221904) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130306960629957) (lf 9298113889528636407886) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484269) (lf 93469226172458) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731956875) (lf 918813493921603600) (lf 9731956875) (lf 9731956875)) (node (lf 31339638579237) (lf 1144024264971190300) (lf 31339638579237) (lf 31339638579237)) (node (lf 12617996333166321254422) (lf 14966636582) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 1103514964915290292) (lf 1153055656032239652) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 253975) (lf 927848736896958504) (lf 253975) (lf 253975)) (node (lf 1564735) (lf 9371900839435329765406) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 101158828245000) (lf 8389369885) (lf 8389369885)) (node (lf 17248821441) (lf 127555697705016) (lf 17248821441) (lf 17248821441))) (node (node (lf 1351843) (lf 1135020368882270286) (lf 1351843) (lf 1351843)) (node (lf 6912860231) (lf 9371864818334892130348) (lf 6912860231) (lf 6912860231)) (node (lf 16443613413) (lf 1153022669072302092) (lf 16443613413) (lf 16443613413)) (lf 3227955))) (node (node (node (lf 9740205152083120300036) (lf 3244397) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 59926672416805) (lf 810734797835190300) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929432590) (lf 5570428936) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718439) (lf 1098979474886524984) (lf 17114718439) (lf 17114718439))) (node (node (lf 9346855575561) (lf 92369915805724) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573461) (lf 6346436652957855711262) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777753) (lf 14966784056) (lf 1777753) (lf 1777753)) (node (lf 8523833459) (lf 8707745999584586399782) (lf 8523833459) (lf 8523833459))) (node (node (lf 118759605059732) (lf 1144021519279570988) (lf 118759605059732) (lf 118759605059732)) (node (lf 1581121) (lf 9371756729744811786280) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 15972810760) (lf 1826975) (lf 1826975)) (node (lf 3244301) (lf 127556503011396) (lf 3244301) (lf 3244301))) (node (node (lf 125906229502117) (lf 810727101253779472) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 9298059832039456702516) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 1153051256375050252) (lf 15638257831) (lf 15638257831)) (lf 3547567)))) (node (node (node (node (lf 1335435) (lf 3539277) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 7084306408210998558736) (lf 26940786663433) (lf 26940786663433)) (node (lf 5167996939) (lf 7822338327135587500096) (lf 5167996939) (lf 5167996939)) (node (lf 7315742763) (lf 130851414065166) (lf 7315742763) (lf 7315742763))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040419471) (lf 864785690750451740) (lf 16040419471) (lf 16040419471)) (node (lf 12396644407632502292496) (lf 1004407180038225934) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7852679219) (lf 1153012775078117412) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 774706000279396382) (lf 3422724115) (lf 3422724115)) (node (lf 1396149973103722518) (lf 7379508364282998194206) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 614427) (lf 87970459795464) (lf 614427) (lf 614427)) (node (lf 139104664527069) (lf 13153894448) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1302559) (lf 927848738507571264) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 9371873823335123632168) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 140748226920460) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 1071986461069115472) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 7527082309176361648144) (lf 128104447402149) (lf 128104447402149)) (node (lf 59929625501773) (lf 8265096218100487585864) (lf 59929625501773) (lf 59929625501773)) (node (lf 13429788191944845590604) (lf 134150351650836) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 918828891447050372) (lf 139651063988259) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1369121227708629008) (lf 900825483422728220) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 134705007206597) (lf 14161313828) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852433461) (lf 11006509092) (lf 7852433461) (lf 7852433461))) (node (node (lf 10182981059645083369476) (lf 1008895937332641822) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12819259563) (lf 9298059819944828796958) (lf 12819259563) (lf 12819259563)) (node (lf 2056347) (lf 828752495148040200) (lf 2056347) (lf 2056347)) (node (lf 9445881521099197104318) (lf 1071986461069115440) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 106113677910161) (lf 1008916280780783688) (lf 106113677910161) (lf 106113677910161)) (node (lf 125908377247941) (lf 7822284272944942678060) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 801717702841729036) (lf 7852597349) (lf 7852597349)) (lf 3162411))) (node (node (node (lf 13355835527) (lf 3162467) (lf 13355835527) (lf 13355835527)) (node (lf 11611234443) (lf 7600977371862391160848) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472097464516) (lf 9372081009808703979598) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127393965) (lf 1310768) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671497359) (lf 954852740864573456) (lf 10671497359) (lf 10671497359)) (node (lf 64324987412501) (lf 1135019264605519900) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023641) (lf 14161362986) (lf 2023641) (lf 2023641)) (node (lf 17114783975) (lf 91264834207782) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237127) (lf 864785690750451747) (lf 1237127) (lf 1237127)) (node (lf 8523341855) (lf 6641602578033813061672) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 127550328537096) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 17181376568) (lf 3252619) (lf 3252619))) (node (node (lf 29140078370853) (lf 1135023667417153620) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503794375) (lf 9298113870836938735660) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 127552744914956) (lf 16443547813) (lf 16443547813)) (lf 3506485))) (node (node (node (lf 2885804043) (lf 3244399) (lf 2885804043) (lf 2885804043)) (node (lf 11068532859376786243596) (lf 927828389891653660) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 999912930287337614) (lf 1826824) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2089199) (lf 1310800) (lf 2089199) (lf 2089199))) (node (node (lf 44531361898505) (lf 107214463729692) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322458773) (lf 7527028273677414498334) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288969) (lf 1826896) (lf 6510288969) (lf 6510288969)) (node (lf 16980599019) (lf 101166478721066) (lf 16980599019) (lf 16980599019))) (node (node (lf 2080612379) (lf 918841538447507508) (lf 2080612379) (lf 2080612379)) (node (lf 175926223028272) (lf 7822284270745919422504) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348688) (lf 1098986069003108360) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211535) (lf 15570108496) (lf 3211535) (lf 3211535))) (node (node (lf 8412490009117514285188) (lf 927820693310242832) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485877828) (lf 9371864822732938641460) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 1098966279539032078) (lf 15503777959) (lf 15503777959)) (lf 3260741))))) (node (node (node (node (node (lf 90119) (lf 3375433) (lf 90119) (lf 90119)) (node (lf 11342766215) (lf 6198817656675055681552) (lf 11342766215) (lf 11342766215)) (node (lf 128106595147973) (lf 9371900851529957670964) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258185) (lf 93468018163726) (lf 7047258185) (lf 7047258185))) (node (node (lf 10403045515) (lf 3359091) (lf 10403045515) (lf 10403045515)) (node (lf 95119165653132) (lf 774711497837576220) (lf 95119165653132) (lf 95119165653132)) (node (lf 53331750412365) (lf 1004380791624548364) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040960233) (lf 2097312) (lf 16040960233) (lf 16040960233))) (node (node (lf 44533509398537) (lf 112161125400604) (lf 44533509398537) (lf 44533509398537)) (node (lf 1098979476296204436) (lf 9371702681051725103134) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1777877) (lf 16376389748) (lf 1777877) (lf 1777877)) (node (lf 2056435) (lf 129753781469226) (lf 2056435) (lf 2056435))) (node (node (lf 10671579283) (lf 1135006070465912884) (lf 10671579283) (lf 10671579283)) (node (lf 141300197744801) (lf 7600959370658021179432) (lf 141300197744801) (lf 141300197744801)) (node (lf 1013431976714764448) (lf 78074720927756) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440913) (lf 129757942218856) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1089541) (lf 3178833) (lf 1089541) (lf 1089541)) (node (lf 31339370061861) (lf 9297915697060171284496) (lf 31339370061861) (lf 31339370061861)) (node (lf 15772262603) (lf 8265069192104676802624) (lf 15772262603) (lf 15772262603)) (node (lf 16846266603) (lf 1098956382189256718) (lf 16846266603) (lf 16846266603))) (node (node (lf 95117487743115) (lf 3441021) (lf 95117487743115) (lf 95117487743115)) (node (lf 104465014505614) (lf 1008900880973791260) (lf 104465014505614) (lf 104465014505614)) (node (lf 942163) (lf 1004392886789505044) (lf 942163) (lf 942163)) (node (lf 16577880243) (lf 855774093315014692) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 864777994168983582) (lf 12013723795) (lf 12013723795)) (node (lf 4362543145) (lf 9297969747952281223198) (lf 4362543145) (lf 4362543145)) (node (lf 1810635) (lf 140747420631048) (lf 1810635) (lf 1810635)) (node (lf 1139548161054703836) (lf 16375513136) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 86441664369572064459407374) (lf 1008913531800387648) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 55531042054213) (lf 9371954888128416448552) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990887) (lf 738667310071709708) (lf 1990887) (lf 1990887)) (lf 3522847))) (node (node (node (lf 882795696851353733) (lf 3359067) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 127554691580068) (lf 7379562399781945344016) (lf 127554691580068) (lf 127554691580068)) (node (lf 100344827885064449117683724) (lf 9372081006510169096264) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726093) (lf 11007164452) (lf 15906726093) (lf 15906726093))) (node (node (lf 43431850270727) (lf 756694357259911184) (lf 43431850270727) (lf 43431850270727)) (node (lf 11289920812058490978322) (lf 1135012667535654940) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 8117540287063797563540) (lf 1071979317867429924) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664461525) (lf 17181212708) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12147925125) (lf 1134993975838007326) (lf 12147925125) (lf 12147925125)) (node (lf 16845791403) (lf 9371864810638310735902) (lf 16845791403) (lf 16845791403)) (node (lf 8389402717) (lf 91262686642184) (lf 8389402717) (lf 8389402717)) (node (lf 141304359002305) (lf 11946033202) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15101075617) (lf 954875284275494988) (lf 15101075617) (lf 15101075617)) (node (lf 8412634141899923931268) (lf 7822320301741961707564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 76971183046668) (lf 7852564549) (lf 7852564549)) (lf 3391789))) (node (node (node (lf 40133315338245) (lf 3342691) (lf 40133315338245) (lf 40133315338245)) (node (lf 26941055131685) (lf 9298113855443775946768) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097415308) (lf 122605076635662) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1648386740300103782) (lf 11946688562) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 13892706443) (lf 1134986279256612880) (lf 13892706443) (lf 13892706443)) (node (lf 11363716797751741530132) (lf 1144027563506122780) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1827015) (lf 1728560) (lf 1827015) (lf 1827015)) (node (lf 206715971371064) (lf 8560118003799113007142) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 12416458903) (lf 927848737165393964) (lf 12416458903) (lf 12416458903)) (node (lf 12953575583) (lf 8264916056523206393896) (lf 12953575583) (lf 12953575583)) (node (lf 794719) (lf 1044936275599491080) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 12751339582) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414894044026257412) (lf 1144052852273938467) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 7379562419573154644020) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 8707718963693170966540) (lf 7047274535) (lf 7047274535)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3539273) (lf 1204357) (lf 1204357)) (node (lf 1035920284480454790) (lf 7526983229984559317008) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127556839325892) (lf 7527172407557188288576) (lf 127556839325892) (lf 127556839325892)) (node (lf 15638257833) (lf 140747018207246) (lf 15638257833) (lf 15638257833))) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 918826688060915740) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412305) (lf 9395920908) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753462198504) (lf 140753461575790) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10035389090457605734408) (lf 116561319460892) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4228325415) (lf 7527046288075924013086) (lf 4228325415) (lf 4228325415)) (node (lf 761931) (lf 1099008066416705644) (lf 761931) (lf 761931)) (node (lf 1711436586065756268) (lf 1153055656434892842) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1269899) (lf 900825483422728227) (lf 1269899) (lf 1269899)) (node (lf 140750441922720) (lf 9371846801737359360040) (lf 140750441922720) (lf 140750441922720)) (node (lf 843877) (lf 81373255860236) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 17181802604) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3342673) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999397) (lf 7379472327789397770256) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772246155) (lf 9298113881832055013440) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 93468420816916) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787525) (lf 3359103) (lf 112709673787525) (lf 112709673787525)) (node (lf 130854635749518) (lf 900818886352863260) (lf 130854635749518) (lf 130854635749518)) (node (lf 1728659) (lf 1728672) (lf 1728659) (lf 1728659)) (node (lf 8389566579) (lf 140748494602276) (lf 8389566579) (lf 8389566579))) (node (node (lf 29139004465171) (lf 918841536971112478) (lf 29139004465171) (lf 29139004465171)) (node (lf 3825639465) (lf 7600923336363444011038) (lf 3825639465) (lf 3825639465)) (node (lf 2056415) (lf 1310728) (lf 2056415) (lf 2056415)) (node (lf 1720444884831944766) (lf 1044942872669356080) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 8191210140627843104918) (lf 1144019866924613667) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115941660810297348) (lf 7822230229749414133804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 747674507178983436) (lf 1925283) (lf 1925283)) (lf 3309861))) (node (node (node (lf 4764803079) (lf 3375457) (lf 4764803079) (lf 4764803079)) (node (lf 1342096881098178570) (lf 8265006115321614434320) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 130305886871749) (lf 9298167931624653324364) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676941) (lf 11141382182) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961593097067841052682) (lf 864780748316999696) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16308920467) (lf 954873077803057180) (lf 16308920467) (lf 16308920467)) (node (lf 729159) (lf 91265035534374) (lf 729159) (lf 729159)) (node (lf 1135041812513980628) (lf 1153049058962374692) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 954862087049461892) (lf 1144001175226966046) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 137451705548954) (lf 9371873817837565493278) (lf 137451705548954) (lf 137451705548954)) (node (lf 6241820701) (lf 1062940778772611080) (lf 6241820701) (lf 6241820701)) (node (lf 17249050849) (lf 104465953177656) (lf 17249050849) (lf 17249050849))) (node (node (lf 319523) (lf 1144026468625399884) (lf 319523) (lf 319523)) (node (lf 5302198343) (lf 7822338316140471222316) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 97865930522636) (lf 16443580645) (lf 16443580645)) (lf 3244337))) (node (node (node (lf 79791760605864921497911300) (lf 3342697) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403964965) (lf 9372080975723843518480) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465414) (lf 122606552645640) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718443) (lf 1044936279357980728) (lf 17114718443) (lf 17114718443))) (node (node (lf 13892837519) (lf 1144021517400522768) (lf 13892837519) (lf 13892837519)) (node (lf 134702591025331) (lf 1135030259721961500) (lf 134702591025331) (lf 134702591025331)) (node (lf 1630359) (lf 127558314950704) (lf 1630359) (lf 1630359)) (node (lf 8523849851) (lf 129753513033766) (lf 8523849851) (lf 8523849851))) (node (node (lf 101165808402580) (lf 1135001675037114412) (lf 101165808402580) (lf 101165808402580)) (node (lf 2089151) (lf 7822230227550390878248) (lf 2089151) (lf 2089151)) (node (lf 1843423) (lf 655368) (lf 1843423) (lf 1843423)) (node (lf 3326217) (lf 134153170223166) (lf 3326217) (lf 3326217))) (node (node (lf 99517145063557) (lf 711647907975233552) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120453641) (lf 8265006135112823734324) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 1062926485121794060) (lf 16040927463) (lf 16040927463)) (lf 3473729)))) (node (node (node (node (lf 1204359) (lf 3391821) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 9371657637358869921808) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 9298059838636526469184) (lf 1663051) (lf 1663051)) (node (lf 15638012073) (lf 9530114062) (lf 15638012073) (lf 15638012073))) (node (node (lf 42333143965709) (lf 3473785) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040419495) (lf 1134999473395925020) (lf 16040419495) (lf 16040419495)) (node (lf 53331750363153) (lf 1004392886386851854) (lf 53331750363153) (lf 53331750363153)) (node (lf 17181819112) (lf 91270471270436) (lf 17181819112) (lf 17181819112))) (node (node (lf 9731948684) (lf 138551552344092) (lf 9731948684) (lf 9731948684)) (node (lf 1396149973103820838) (lf 9297933719155262193694) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 1007699) (lf 76971182751752) (lf 1007699) (lf 1007699)) (node (lf 141304224768245) (lf 1044936275599491120) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 1279072873654468620) (lf 918839888039215168) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 565315) (lf 9371864816135868874792) (lf 565315) (lf 565315)) (node (lf 843811) (lf 10738565132) (lf 843811) (lf 843811)) (node (lf 3473693) (lf 1153049060707205182) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3473749) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128457) (lf 9371720687753653223440) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928551710789) (lf 9372081002112122585152) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 101165002326036) (lf 1941613) (lf 1941613))) (node (node (lf 918813498284261508) (lf 3473791) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737416572945) (lf 1008905279020367900) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762089264516544363790356) (lf 1004396186398179364) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389566549) (lf 1153022670682914852) (lf 8389566549) (lf 8389566549))) (node (node (lf 46732801187861) (lf 954849988058832926) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622761) (lf 9371810767442782191646) (lf 12416622761) (lf 12416622761)) (node (lf 1728667) (lf 17181179912) (lf 1728667) (lf 1728667)) (node (lf 140204310388927) (lf 17180524592) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10805829777) (lf 918844288233209928) (lf 10805829777) (lf 10805829777)) (node (lf 112713432342661) (lf 7379562415175108132908) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 765688905688498188) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227943))) (node (node (node (lf 4765048839) (lf 3490145) (lf 4765048839) (lf 4765048839)) (node (lf 1417387) (lf 7822320286348798918672) (lf 1417387) (lf 1417387)) (node (lf 121509793800333) (lf 9371900865823608832078) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 11409817642) (lf 15906480301) (lf 15906480301))) (node (node (lf 87420906365063) (lf 918841536031588368) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325255864371) (lf 927853678659469340) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777875) (lf 140752454991910) (lf 1777875) (lf 1777875)) (node (lf 9298262528114529304756) (lf 828753594659766310) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 188423) (lf 1008898686447255592) (lf 188423) (lf 188423)) (node (lf 4362592287) (lf 9298167906335885885470) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 393224) (lf 15101305045) (lf 15101305045)) (node (lf 1157564759124213952) (lf 129754720993336) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1368227) (lf 1144027568137027662) (lf 1368227) (lf 1368227)) (node (lf 5302181895) (lf 8265069181109560524844) (lf 5302181895) (lf 5302181895)) (node (lf 15906676933) (lf 104463000387596) (lf 15906676933) (lf 15906676933)) (lf 3277107))) (node (node (node (lf 1138699) (lf 3342701) (lf 1138699) (lf 1138699)) (node (lf 59926672416781) (lf 864777994168942620) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644899552838074382) (lf 14965669896) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911055) (lf 140749837697080) (lf 16040911055) (lf 16040911055))) (node (node (lf 26939175854093) (lf 94568939094044) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973625493) (lf 6641584558137745408030) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288981) (lf 1044957721445335096) (lf 6510288981) (lf 6510288981)) (node (lf 8523833451) (lf 1044926379995037734) (lf 8523833451) (lf 8523833451))) (node (node (lf 118759605141654) (lf 864790095440904244) (lf 118759605141654) (lf 118759605141654)) (node (lf 35738356228145) (lf 7379562412976084877352) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843297) (lf 16375513096) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 129755526299716) (lf 3293453) (lf 3293453))) (node (node (lf 125906229436549) (lf 864770297587531792) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166948361) (lf 7822338320538517733428) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 1153055654421626892) (lf 16577847527) (lf 16577847527)) (lf 3178821)))) (node (node (node (node (lf 1597579) (lf 3359055) (lf 1597579) (lf 1597579)) (node (lf 57727649128487) (lf 7379454313390888255504) (lf 57727649128487) (lf 57727649128487)) (node (lf 7181295691) (lf 8265060184905422045248) (lf 7181295691) (lf 7181295691)) (node (lf 8255299691) (lf 134149948997646) (lf 8255299691) (lf 8255299691))) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819161231) (lf 900814488306286620) (lf 12819161231) (lf 12819161231)) (node (lf 12396644407632502259728) (lf 1004410478573158414) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13651140117478999998514) (lf 93469494558756) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 1812127763) (lf 774708756708950046) (lf 1812127763) (lf 1812127763)) (node (lf 1396149972701069334) (lf 7527082316872943042590) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1007643) (lf 9529573384) (lf 1007643) (lf 1007643)) (node (lf 9445872513900345131228) (lf 655408) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10551960965571011592206) (lf 954868685058244672) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630403) (lf 8265096200508301541416) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 6272631652368769122316) (lf 1990885) (lf 1990885)) (lf 3408159))) (node (node (node (lf 13221601413) (lf 3408215) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160359) (lf 7822230214356251344912) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162573) (lf 9298113886230101524552) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429788191944845590572) (lf 17181081620) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 918828891648401540) (lf 79169333723152) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1369129474381414416) (lf 918839882200645660) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 121510330671253) (lf 14966620196) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329169461) (lf 127554355527716) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10182981059645553156100) (lf 1008893184392585246) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16845889715) (lf 9371846796239801221150) (lf 16845889715) (lf 16845889715)) (node (lf 9224371956932425629850) (lf 11006148616) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881518900173848766) (lf 140753326932016) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 123705863954577) (lf 1135017070347386952) (lf 123705863954577) (lf 123705863954577)) (node (lf 117111747289221) (lf 8265006130714777223212) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 828739301008605196) (lf 7047258181) (lf 7047258181)) (lf 3195179))) (node (node (node (lf 11208417415) (lf 3195235) (lf 11208417415) (lf 11208417415)) (node (lf 15772000427) (lf 8265060158517142978576) (lf 15772000427) (lf 15772000427)) (node (lf 990904631520952460) (lf 9298167936022699835476) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298226494919463764140) (lf 10738073648) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 113810124972175) (lf 954842291477438480) (lf 113810124972175) (lf 113810124972175)) (node (lf 31339638464533) (lf 1144026463994478620) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777815) (lf 14966669354) (lf 1777815) (lf 1777815)) (node (lf 139654554599654) (lf 1044926379994775590) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 10671546515) (lf 864785697394393132) (lf 10671546515) (lf 10671546515)) (node (lf 1432213955031851038) (lf 7084324435803647606824) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 16980353237) (lf 129749620228104) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 855785089639366712) (lf 3260675) (lf 3260675))) (node (node (lf 88253503491431971867082756) (lf 1144030866671910996) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490512007) (lf 9371900847131911159852) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 129751768203276) (lf 15369543845) (lf 15369543845)) (lf 3359031))) (node (node (node (lf 9597722763) (lf 3285391) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 954849988058529820) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978770998050958) (lf 122608700391432) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1958095) (lf 15570567272) (lf 1958095) (lf 1958095))) (node (node (lf 44533509398543) (lf 105564055535644) (lf 44533509398543) (lf 44533509398543)) (node (lf 828761849185206420) (lf 7600815249972386922526) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 794713) (lf 15571083368) (lf 794713) (lf 794713)) (node (lf 2072827) (lf 9002839863767970807850) (lf 2072827) (lf 2072827))) (node (node (lf 1946378259) (lf 927848737702264884) (lf 1946378259) (lf 1946378259)) (node (lf 1441187619047669808) (lf 8265006128515753967656) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457315920) (lf 140750642249736) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244303) (lf 15838576720) (lf 3244303) (lf 3244303))) (node (node (lf 8412526037914533249156) (lf 954842291477118992) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99135164195684672269221896) (lf 7822347327737772490804) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 90169483231246) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293509))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408201) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503532199) (lf 6346391609265000529936) (lf 15503532199) (lf 15503532199)) (node (lf 128107668906181) (lf 9298167918430513791028) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047028777) (lf 9529851918) (lf 7047028777) (lf 7047028777))) (node (node (lf 11476787339) (lf 3391859) (lf 11476787339) (lf 11476787339)) (node (lf 129753983303844) (lf 810740295393411100) (lf 129753983303844) (lf 129753983303844)) (node (lf 44535523155985) (lf 1004392886252634124) (lf 44535523155985) (lf 44535523155985)) (node (lf 17248936173) (lf 1098986071956291652) (lf 17248936173) (lf 17248936173))) (node (node (lf 10035389073414974177288) (lf 112163272884252) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4228325427) (lf 6641602572536254922782) (lf 4228325427) (lf 4228325427)) (node (lf 15101272265) (lf 2097363) (lf 15101272265) (lf 15101272265)) (node (lf 2056427) (lf 130853293113386) (lf 2056427) (lf 2056427))) (node (node (lf 10671579275) (lf 1135014320561684532) (lf 10671579275) (lf 10671579275)) (node (lf 141300197695649) (lf 7822320299542938452008) (lf 141300197695649) (lf 141300197695649)) (node (lf 9445746397716005191840) (lf 639588118269378572) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3457297) (lf 17181769832) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3211601) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 9371702673355143708688) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980235) (lf 9298086860234290741312) (lf 13758980235) (lf 13758980235)) (node (lf 15906726091) (lf 8781713106670514438158) (lf 15906726091) (lf 15906726091))) (node (node (lf 112709673787531) (lf 3473789) (lf 112709673787531) (lf 112709673787531)) (node (lf 130854635782310) (lf 1135001672419213340) (lf 130854635782310) (lf 130854635782310)) (node (lf 1745107) (lf 14966489108) (lf 1745107) (lf 1745107)) (node (lf 16846315699) (lf 90165322580004) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 864780749256523806) (lf 12013756563) (lf 12013756563)) (node (lf 532537) (lf 9371756724247253647390) (lf 532537) (lf 532537)) (node (lf 2056413) (lf 90170691190792) (lf 2056413) (lf 2056413)) (node (lf 1153060609204256988) (lf 2097200) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 105014166282395) (lf 1135012667535654947) (lf 105014166282395) (lf 105014166282395)) (node (lf 46734143692805) (lf 9372080988917983051816) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892547) (lf 8707601870102859120652) (lf 1892547) (lf 1892547)) (lf 3178789))) (node (node (node (lf 1105927) (lf 3391835) (lf 1105927) (lf 1105927)) (node (lf 127555698237606) (lf 7527136352371890192400) (lf 127555698237606) (lf 127555698237606)) (node (lf 100344827939109294114947084) (lf 8265096220299510841420) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726061) (lf 1044925284241702948) (lf 15906726061) (lf 15906726061))) (node (node (lf 43432789811215) (lf 878296495001272336) (lf 43432789811215) (lf 43432789811215)) (node (lf 12148170899) (lf 1144019866924613660) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 1099000915631702052) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461493) (lf 8707718976887310499876) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14295408773) (lf 1135014319085289502) (lf 14295408773) (lf 14295408773)) (node (lf 104465551409306) (lf 7822347315643144585246) (lf 104465551409306) (lf 104465551409306)) (node (lf 6510321693) (lf 828753594659684360) (lf 6510321693) (lf 6510321693)) (node (lf 17249067233) (lf 129754318340146) (lf 17249067233) (lf 17249067233))) (node (node (lf 123708011454609) (lf 1008918479804039244) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670170696942895236) (lf 8265042159511796252716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 1044912086343614476) (lf 7852564517) (lf 7852564517)) (lf 3457325))) (node (node (node (lf 40134926016521) (lf 3178857) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055131661) (lf 9371900831738748370960) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 122604941836296) (lf 1695823) (lf 1695823)) (node (lf 1648378493627318350) (lf 12349341752) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10671480967) (lf 1135014318145765392) (lf 10671480967) (lf 10671480967)) (node (lf 11363716797751741415444) (lf 1008922871206674460) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 2023647) (lf 1826864) (lf 2023647) (lf 2023647)) (node (lf 206715166064696) (lf 107763280150566) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 12416458901) (lf 954870334929666092) (lf 12416458901) (lf 12416458901)) (node (lf 17114341567) (lf 9297933724652820332584) (lf 17114341567) (lf 17114341567)) (node (lf 778319) (lf 140749836845064) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 127556100358206) (lf 3211529) (lf 3211529))) (node (node (lf 99517413531813) (lf 1144052854756982908) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453701) (lf 7527136372163099492404) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927751) (lf 882782498147827724) (lf 7449927751) (lf 7449927751)) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 7822131135164449013776) (lf 1384489) (lf 1384489)) (node (lf 1044953874296258756) (lf 7600959383852160712768) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638241481) (lf 101164599672846) (lf 15638241481) (lf 15638241481))) (node (node (lf 15944059559947) (lf 3408249) (lf 15944059559947) (lf 15944059559947)) (node (lf 129753983254668) (lf 927833887449874460) (lf 129753983254668) (lf 129753983254668)) (node (lf 53331750395977) (lf 14161117196) (lf 53331750395977) (lf 53331750395977)) (node (lf 140753462198504) (lf 140753864228980) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 88520417992845) (lf 123156241842204) (lf 88520417992845) (lf 88520417992845)) (node (lf 4228325399) (lf 7600833264370896437278) (lf 4228325399) (lf 4228325399)) (node (lf 1007709) (lf 747674506507681800) (lf 1007709) (lf 1007709)) (node (lf 1711436586065756252) (lf 11945787440) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1279038238836817932) (lf 900825489529700416) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1153027620231119008) (lf 7600977385056530694184) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 876645) (lf 738678309214519308) (lf 876645) (lf 876645)) (node (lf 3375389) (lf 17181818990) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 7600833256674315042832) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634004080183119200394) (lf 9371900858127027437632) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 9932505108) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416605737) (lf 918833285130780700) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 1826976) (lf 1744981) (lf 1744981)) (node (lf 7852679253) (lf 97867541135396) (lf 7852679253) (lf 7852679253))) (node (node (lf 46731190509587) (lf 927848736225869854) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362543145) (lf 7822284265248361283614) (lf 4362543145) (lf 4362543145)) (node (lf 1826971) (lf 10738073608) (lf 1826971) (lf 1826971)) (node (lf 1720444884026638398) (lf 1062957271447273520) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 8191210140627843104910) (lf 1144019869408149568) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 97926681115943859833552900) (lf 8264952087519248678956) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 91268860657676) (lf 1990851) (lf 1990851)) (lf 3326245))) (node (node (node (lf 1543626759) (lf 3408225) (lf 1543626759) (lf 1543626759)) (node (lf 1342130966025822242) (lf 9298023783451228373008) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 112713566560397) (lf 9371954907919625748556) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 1071947981517602854) (lf 15906676909) (lf 15906676909))) (node (node (lf 9961593097067841052678) (lf 864770297789153296) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1089970077883973778) (lf 1008916274136809500) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 729111) (lf 122606686961702) (lf 729111) (lf 729111)) (node (lf 1135041812513980596) (lf 9003074047650059616292) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 1144021518340046878) (lf 1237015) (lf 1237015)) (node (lf 137450900242586) (lf 8265096195010743402526) (lf 137450900242586) (lf 137450900242586)) (node (lf 8389369933) (lf 140748628738056) (lf 8389369933) (lf 8389369933)) (node (lf 17249050817) (lf 107764488110136) (lf 17249050817) (lf 17249050817))) (node (node (lf 352291) (lf 954876383787122766) (lf 352291) (lf 352291)) (node (lf 6912811079) (lf 8265060173910305767468) (lf 6912811079) (lf 6912811079)) (node (lf 15638241477) (lf 101164465455116) (lf 15638241477) (lf 15638241477)) (lf 3309873))) (node (node (node (lf 9740205152082650513412) (lf 3178861) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59926403964941) (lf 756691601501437980) (lf 59926403964941) (lf 59926403964941)) (node (lf 100948774286038799349235726) (lf 122606686879752) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943823) (lf 1062950677867495480) (lf 16040943823) (lf 16040943823))) (node (node (lf 7600770206283894702214) (lf 89620801110044) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 99517816152213) (lf 1144037459110920220) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023575) (lf 130856849883184) (lf 2023575) (lf 2023575)) (node (lf 8389615731) (lf 130853024677926) (lf 8389615731) (lf 8389615731))) (node (node (lf 118757994446996) (lf 1135014320024813612) (lf 118757994446996) (lf 118757994446996)) (node (lf 17114325151) (lf 8264952085320225423400) (lf 17114325151) (lf 17114325151)) (node (lf 1827023) (lf 15570108424) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 17181425726) (lf 3178765) (lf 3178765))) (node (node (lf 125906229469349) (lf 756683904920027152) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259986953) (lf 9298023803242437673012) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 1098955282677628940) (lf 16577798375) (lf 16577798375)) (lf 3506497)))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 6346436645261274316816) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302231115) (lf 9371846814931498893376) (lf 5302231115) (lf 5302231115)) (node (lf 1049465172316979368) (lf 127552879132686) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42334217707533) (lf 3506553) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819193999) (lf 1144006672784883740) (lf 12819193999) (lf 12819193999)) (node (lf 12396644407632502292552) (lf 122605076348942) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 17181802728) (lf 747687703466000420) (lf 17181802728) (lf 17181802728))) (node (node (lf 10738606222) (lf 139648916504604) (lf 10738606222) (lf 10738606222)) (node (lf 1396149973103820822) (lf 9371720695450234617886) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 679963) (lf 1044912086343319560) (lf 679963) (lf 679963)) (node (lf 141304224719085) (lf 140749836845104) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10478164980977407000588) (lf 918841539252813888) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 581699) (lf 8265069178910537269288) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 882793497290637324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 140750642348100) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999369) (lf 7084360451406527102992) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162629) (lf 7822347338732888768584) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478765) (lf 9932767252) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7527046280383705464964) (lf 3506559) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132547092496) (lf 1135006070465789980) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 102762974726248130400632852) (lf 122606552743972) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566517) (lf 104464611000356) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182836931262867980292) (lf 954870333990141982) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953526441) (lf 7822320294045380313118) (lf 12953526441) (lf 12953526441)) (node (lf 2056395) (lf 747687700647411720) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106334) (lf 1071984262045827120) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12953329823) (lf 927851487487967304) (lf 12953329823) (lf 12953329823)) (node (lf 125908377215173) (lf 7527136367765052981292) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 93467883945996) (lf 1876069) (lf 1876069)) (lf 3309863))) (node (node (node (lf 10134610055) (lf 3514795) (lf 10134610055) (lf 10134610055)) (node (lf 11611234443) (lf 8265042144118633463824) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 9298167932724164952142) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 140748898172970) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731956871) (lf 927848735286345744) (lf 9731956871) (lf 9731956871)) (node (lf 29140480991253) (lf 954875276826345500) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827033) (lf 93464058789930) (lf 1827033) (lf 1827033)) (node (lf 1135041811574325428) (lf 11140464678) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1237139) (lf 1134999476013858856) (lf 1237139) (lf 1237139)) (node (lf 8523358271) (lf 9371954882630858309662) (lf 8523358271) (lf 8523358271)) (node (lf 15101305037) (lf 104457765781512) (lf 15101305037) (lf 15101305037)) (node (lf 3187075) (lf 130854232637496) (lf 3187075) (lf 3187075))) (node (node (lf 1400995) (lf 1008922875703066708) (lf 1400995) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 9298086849239174463532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 107761535320076) (lf 15906676901) (lf 15906676901)) (lf 3326259))) (node (node (node (lf 1006739467) (lf 3162479) (lf 1006739467) (lf 1006739467)) (node (lf 59926403915789) (lf 900806791724777500) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532717199) (lf 122607894986760) (lf 131405532717199) (lf 131405532717199)) (node (lf 1958119) (lf 12751994942) (lf 1958119) (lf 1958119))) (node (node (lf 44531361898509) (lf 107213926793244) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702591025317) (lf 7084306415907579953182) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973385289) (lf 14966833214) (lf 5973385289) (lf 5973385289)) (node (lf 17114833147) (lf 1062940778772955174) (lf 17114833147) (lf 17114833147))) (node (node (lf 118759605141652) (lf 878307492533633076) (lf 118759605141652) (lf 118759605141652)) (node (lf 1441187619047669808) (lf 7527136365566029725736) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 2097160) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326221) (lf 130855037943876) (lf 3326221) (lf 3326221))) (node (node (lf 6641602578041397330052) (lf 900799095143366672) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259970569) (lf 8265060178308352278580) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 87970460073998) (lf 16040911015) (lf 16040911015)) (lf 3195205)))) (node (node (node (node (lf 1335443) (lf 3408207) (lf 1335443) (lf 1335443)) (node (lf 31338833174537) (lf 7527028265980833103888) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302214667) (lf 9298077853035035983936) (lf 5302214667) (lf 5302214667)) (node (lf 7449960523) (lf 17181032462) (lf 7449960523) (lf 7449960523))) (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583335) (lf 918828887084204060) (lf 16040583335) (lf 16040583335)) (node (lf 12396644407632368042000) (lf 122605076611086) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16577896691) (lf 8707628904894762926116) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422740499) (lf 774706001822973982) (lf 3422740499) (lf 3422740499)) (node (lf 1515577) (lf 7600869293167915466782) (lf 1515577) (lf 1515577)) (node (lf 104576584825608356753915930) (lf 1062927584632881160) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1153060609606975724) (lf 15570108464) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10551960982613777399830) (lf 954870336271843392) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663171) (lf 9298113868637915480104) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 738667307924226060) (lf 1876163) (lf 1876163)) (lf 3440927))) (node (node (node (lf 11074183301) (lf 3424599) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160357) (lf 8264952072126085890064) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551661581) (lf 9371900862525073948744) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 765702107344224292) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1171471) (lf 107212047613968) (lf 1171471) (lf 1171471)) (node (lf 1369129474381381648) (lf 927847081589604380) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 134705007206549) (lf 1004410480049553444) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664576213) (lf 129753378816036) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12147925139) (lf 1008913529518686238) (lf 12147925139) (lf 12147925139)) (node (lf 12819194011) (lf 7822338308443889827870) (lf 12819194011) (lf 12819194011)) (node (lf 1810525) (lf 1044925280483049480) (lf 1810525) (lf 1810525)) (node (lf 9408965512754617893054) (lf 140753863868464) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123708011454623) (lf 1144024269602144328) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907840311429) (lf 9298023798844391161900) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258149) (lf 9395634188) (lf 7047258149) (lf 7047258149)) (lf 3244331))) (node (node (node (lf 13356032135) (lf 3228003) (lf 13356032135) (lf 13356032135)) (node (lf 1400971) (lf 9371864802941729341456) (lf 1400971) (lf 1400971)) (node (lf 1062962225558880396) (lf 9371954912317672259668) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 127554087092272) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 954870333050617872) (lf 13892722831) (lf 13892722831)) (node (lf 64325255864357) (lf 954876376337989660) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728711) (lf 1071979318270083114) (lf 1728711) (lf 1728711)) (node (lf 7852597305) (lf 1062940778772693030) (lf 7852597305) (lf 7852597305))) (node (node (lf 10671546503) (lf 864785690951942188) (lf 10671546503) (lf 10671546503)) (node (lf 1581247) (lf 7527046293573482151976) (lf 1581247) (lf 1581247)) (node (lf 16980353229) (lf 130849266073608) (lf 16980353229) (lf 16980353229)) (node (lf 3285391) (lf 1153025970560024632) (lf 3285391) (lf 3285391))) (node (node (lf 88255274414894044227608610) (lf 1135030264486920288) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15503843527) (lf 9298167914032467279916) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 130851279847436) (lf 1892455) (lf 1892455)) (lf 3424567))) (node (node (node (lf 10403029131) (lf 3309935) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125925) (lf 1008893184392282140) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978770998018190) (lf 127558314950664) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17114718443) (lf 15839002732) (lf 17114718443) (lf 17114718443))) (node (node (lf 26939175837705) (lf 107215269134364) (lf 26939175837705) (lf 26939175837705)) (node (lf 1098979476296319140) (lf 7822176178857304195102) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 729161) (lf 15839420524) (lf 729161) (lf 729161)) (node (lf 17114816755) (lf 107763548586026) (lf 17114816755) (lf 17114816755))) (node (node (lf 1946378251) (lf 954870335466537012) (lf 1946378251) (lf 1946378251)) (node (lf 175926222979120) (lf 9298023796645367906344) (lf 175926222979120) (lf 175926222979120)) (node (lf 141302345474209) (lf 17180524552) (lf 141302345474209) (lf 141302345474209)) (node (lf 3293455) (lf 15972810832) (lf 3293455) (lf 3293455))) (node (node (lf 8412526040113556504708) (lf 1008885487810871312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527523827993837576) (lf 9371873829932193398836) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1908841) (lf 91268994875406) (lf 1908841) (lf 1908841)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p40060 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x162a8a5c50916c945268a284ef0cf6441a8a3c753071943ce19383570ad213f42a390f2823f0c5418d811f0589450e2b9818906c2036c0d747518ea2450a8a2c57306de3eba8a1c5590b0d45060a484c6a27f12ac29e513d9f46008a89dc6ed218944e62ab8582a26f17440fc51338ae644ca891c6ed22463e9a89ac4fb092a15da899c3611f5d44c645788ad218d439e3f387ef115e215c3cd885521ce067a897d09115e544b609f8022a0db129c83647a58fe61e92895c5570b0944a63cf9127862e1f7e44987dea24b1f9c86ec8af21b9448e0bb90c4a243228c4508710a23f1bb488b511d8ab2446e37e8720a2331f9c3f788af10ae1e6c42a819f0a2215e2847d08f033d445e1ab90bfa17e431a845d08b115944562b9836b1f5d444e2b9911186d6421a887c67908f14386870879aa21b1c0437f85b4a21712ac37f86a8a21322bc3cd8656a20f15c4381836f0e7d4416253855b098d440e25384c6a2030ec426150ff811a065287ec0bf21f7065487cc08d022143de25384c2a1eb215c42a50f3a1aa15e2878c35306f543be2b883710cf61cf2876c3dd09e143ae2ac8720a1d31e6c45787e706f5439e2678578a1cb3d2c7628e3d05a6059c7ad50a189424282339c66d0ce616d2871c56921bd4386457884ca1bb15a486e50df8af2213445790dd915a1cb286dc8570f2e064a86cc18701a206aa86bcfa921ab0de4869c85510ae1fba854d0a91061434642690cf915e22b2866c6fd2197157c3288722a1931bb4863c56906ae1cb2857c135215d43162b4835b0e59430e13085b4a1830d6485350bf915a22bc85ec7e706f142ee1ac8545214d42e61ab90a6a16f0f6420850b591462282859c8a5106612da858c831100f228c4034833912620ca857c54d215b128427a84b71fbe3ea2855c8a12153228c45850a78ad21bb484488a1114622c439650a586da1ce2851c79b115e21342bc50a1896e20cc44987930325427e2f68736a13b1c3c2bc8fd59faa228284dc51d0e1d4266355870e8f47215c3d1509791461e4284ac6e52127215442b8896a1230d5432b908f86f242363cd908b915e1f9a734c355064e39a2844c6ed0e1d421e0ac8fae885b10b429e500b8ada402a0f0c03703c142162ad83b10989420e03687b18f62226c3b245fb8bf617e4278505583aa17ec82a5081807202ea83fc2590b6941f604080b2a0f713b420547bd8f7a22743e582bca0f3176426086d6a0ef173c7f58616a0eb1ea444e87cb057541ce43d866490eb0adc05ec8750f5102e605c800b017941c62ec86ce84a31884128506980a2072c83882030b1a16440ef906904a141c60e587b10f66226c44e87a70f7a077c2c78250a0df015c278458189b2136c2c0425180f60942836c555098d41ae29e8fa3089e02ea834c7d10f4d419e0ec82ed0d460b3a3fec84b0ff9419622884590a79418e1ed8410a0c3113c29e505f88aa14f282ec3dd0045416e3d4887505713e860ec8fa0a0b3140c27850578c8e16d282ac05f04193f960208fe4a0a706340c58022a0a30d7c1a34771913a1dc2827c0f5056d41360c5834aa0971ec444d87c9056d412601d84570175411e4458872a08b40a415f43c98736115c1e45043872a171425883aea083140c263503f88a6113429e503d8a6e118231ec6190bc218f42cb886f1136216a38fc71f0a4e1c9a81dc05b09e140e61cd83c8a06f017c278503590ea21c2819c77110eb22743e547638ec621d2818c89b0f6140be0e980430bba07f23dac86f0c7d1d6e3ad87b48f771eec30d87c3205b165c3b188648f77186c12747578f761d5c3e482b88c4f1894313853ca0570ae4814c7b111361f22813c7c90575409635186cea04701e4133824ca043074c35185db03fe003416747d5913a1ef23afc75f0fa9407e3e8876ea03b0e6c02185dd0789406e1cd80430bba0f1a3e8c89b0f7511963d9889d0fa1117e232852508bd40662138460a02f142c208477590961dd280ac7732027222c3fc501183a6010c2ee81faa01f21cc3d5c88b0f55403614d869090bf1d6c42f8596a01715542808584a01322bc3cd50078baa1c72802c4d30f3e224c41f50038d460bc4369500185c6348a7ffc04b0bca080a7fec6a30b9a1b327fdc0890a793fe63738ff786fa3fd644888930fd516062b685810e6e14dc23c480b9106202a7f9c56d0a0e16127f8c56d094e14042784fef843a084469f4fc98ada3f227f6c56f1f813fae203840509e13fa61a78fe78e0e1c142da4fb39f6606cc209c1870045103620984d908193f961cd84c10bb20f22316c62d0c5614f27f1c50b02e53f8628581749fbf213c7eec8a310613f6e41988930f253f662a381910aee3f5e3c88fd59146213a7e9c41708853f4621584809f9f071453a4fcd866a05240b94fcb8ade0f647e4c42308f53f1e12a82aa9f8b1bf47e1c25506993f061ec847e9f7f1c0c39d4fbd8dfa1c927ddc42308b53ee614d834c9f6f35146a982211ab53ed639681778f46215c45b416d82ee13740b6449f87e60eac24f83498fee22744134347869214ec1a34fb382ba06140d94fb186560de232bc56b02f63eaa324c6490cae16d27d7c18903593eb627584db081d3eae1aa8fa69f53159427a85410af13e9e0a9819e9f4b150c24984429f4701fc041853c9f43048c1674f9f839607827cec0390169) (ReplayFast.packedGroup 6 0x1e6c457888d0dcd42862a690a0a3b3074c17f50a38a8e05ec2b590a31f5547562af855d176e0e8c5dd51c985fe472418051c1826a4282418c603142e20c419790908ec3001c4258760a37f1bf48df491f8d92247a5b4c4a70aba2da2884c56b229e442442651bf86da4572418cbbd1062180c27e85470ad615e442688af0f3605ec3a091b5978246ae2b5835b1f4d20c627e85470c0605ec2b58a17236a15e442788551146215c3c88831112e46ac2ff8607176a142c208840d09be40448df822d046e350a8dfc95d12c21b948ea86ab175247045dd81930256131a8d5c6fd23561b828dac4fd0a8e25744b0817b0ad6148429185250abe15745db8bbb236a2ed428591bf109e215445188571062225c8e08ba9065247528ebcfc11771475637e86e70dca17fc35584110e3e13ac1ed864b0c8616d416486a8a3a70ca437251d1894204ac25b51cd8ad647328e7c84f11461e440ca51cd9f4e0d4c8ae51cb8c0e471a8e4c03f03f5471e19486e6a38b0ce40b651c3811a06428e0c4a1026a1aec25b51bf89fa15e2887c3d9221d46f62858119022e01f405d803d007246ee20591b989da05ba8dac4fd0ad6181c24783a30aee213442888af11261e6c40483fb079613441e6819d177202fc23d46038c061d343018559236920de42b8836a36f15b42c451b58ada14242c147898fe61e2240ec8af103946ce3a68586a363156430391af976a46b63a68b60a3571aac39051118ada06e4888515d8ae245728d4c51d0a1e064a8d3c2db0325469624685470aca105c8cf87830f0e22bc441881d10a611bc2668576a347133c18d51a1894213e409a86bb0a9a12da880c4a72201467e04a8487021142162539084a33b181c27f8067079a122c200519b807a02ca8cac35706f1434e2b2914f21a63ec28aec74122b924762af86510e39180e30191411626285c5848565124224742b886fd064a0db427e914f10aa215c44b86e50d561d0439d87390e3e19b4325914a89870edc26151418dfa0dbc0c4834d03120dbc2b89140a083129c2ae86c9208145060ac81b305361d047df4fb7825605e40c94d57864a0de248fc4a70aba45023eecedd046e3eda301ca170c062f045f08b170aca0dac2b99087036a247c51a4603942e15a48ca832f0c061f7458984fd229e215442b87ef112e1b9c3038b0b06fe17fc50b8235045210348088d3c8fbb1bf40c4834b05861f7248fc2b5065e453c48dc85510ae1fbc1bf47dd86ae1f72432c2b506fd1f7650b8573065e15a484381b510ca28c415a837d0fce22bc3ee8315062e133c7fc82231aad219619784fd229e213442a88af10ae1f743f7889706fa1b9c10e83148c070d4c50b832f0ad20dac48d891f162613f48a7884d10aa22bc42b87dd115a1fbc44b872d1f620df437286e70de61bd42dd8603043a165c08f88650fca1f5a8cacbbd161206242b9854709fa15a437e81590af2213442a8859115e215c3f987dd103a225c3c4836b0696421c0d982c3036a28ac05f84fd0ad20ca437386e50d56465418c84d101da2ee4246846f082e2edc8ccc651232f157c3925195817e088c10e810b091a03b45dc508f8ad6423a8c9c4a72281464684486e522ef45dc450518fa16a1fa27dac5691f6946368b086e4a3171bb48c351898296050c01151878d6e42728c2c55d0e49460e04a8190a3031d3c1c5517f884614f28bec4fd1f521aec84a50df8aca151437690dea2f71e3c0ca5179826a153435d90a0a2ef228c44751758f2e215c45451738d6e1c3a7dacfb5033d45c62828170a2df149c294834aa2db128435a84b6a2d7129c36484c6a11b067c846837ca117422c1bd51698cf61cfa8b3c12b032545962829104a1f302fc87c51638ada1d4c2c451619fba223a8afc6bb0dc942762b284fd0a8a42728adc8af0fb919fe33f914aa2af433c4465155879a20ee457883b09a5452e36c86db0b6944be28e90c496d314142634b658d561b925adc89316b52d862b685070b052d6e42885788fe31fcc3f84af3916a208e4418822950b19442304a17950a45545ad81b715e6070450b8b61038a2d925b0c15302f615ac27e85470af22134457879b1f4e06741a9835b018e2da45b085710d061d247df4b67812a2d8e7d28b5f8a3606525aec6c90aba1c825add15516b6452c5428b5d22ae2bcc27983270aca43cc8a78b6910aa14140b5885716c6225c37286b516ce1d045af4b5b96ba0c9c542912f22aa2d6c0dc8b6496bf2d7419385730dfa0dac7af835722ba2da25adc57316ba0c9c542856509fa43cc8a78b69109e21544518857102a1fbc44b86e50d56456c5b386b50d6e0de45b18b5b06a6129c0c4867b220e13bc0d980db01da285c5b08149220a13245af83a1012a105c7d2515b96ba2a148798b690dee1d048ad51598aca45628adca8516ba43cc5b4857322b60d4c8aec67b0e75456e542856516ba45668a7885510ae1fbc1938378a2ab2a148898af322aa452c8ab8b5d09e6136c26b817b0ad6151c2bc884d115e1e6c7d3835306b62da438187490e71455e2b586570f3622bc426914f22954556542817b22a22d748aa8b650ada1d445b3912316d21d2c8a651238ad60d6c8915155950a45445ae817b0ad613f42a38579109a22bc3cd8fa706a60d6c5b487490719454e35b86e4a2a30c9c848514f89fa151c2bc514d8ada)) (q (ReplayFast.packedGroup 6 0x11b62b3846c88e3159c23841e38396078a0eec1cb03b9147e42b851e901f215c407479790ae1e5a3acc88b0eb11da64458768908322744204801913a20023fbc89d0fed1e2e44e878a8f5322743d44861913a21c240bc883102d1f1e44187c68f0f220c3c3469d91261a72408c8931021212644988908fb3224c3ec48479146211a41ec8a31079205645188148f8b228c3e2483f915e21223f2c8af107d1d763f2875c90bb1f94440484b8fca21b2416c7e510591ffe3f287fe87af212c1eb482b909620aa3bfc84b0efd1dae425876a8f1b21f43c6484591362112210c89b0841216e44d88768ef3226c3bc469d91121a72424c8850d39211e443869c8b2f21842cb484590b6165a421c8630b2d210642e85968a3f212428f483f908a147a41ec8470a3d134e42184d2902320fc269480f9082134a401c83d09a5108640784209003204421043d790020f5a3aec80307ad001e3ae80068eb31d64003522d82a6067e2b5819e8aef15942bb522b85da1a8c092c125059d4406281855b220148a60ac81ac8e5f15a43974fab8ad63eaa261c55d0985427e2b8909e8b131d342c4515d8dee4572913c1c722c5421e2b990868ea315b43a85043806a410a128c1cf04a1400e2ed9002a0430bc48104fbf8ae23efa7e8c56f1fa107fe0e981fe83fb074c0fe43c187360f021e3c39b078d1aa625586a8825312b409441f983a607e20fdc1d303f507de0e981f6841b075410645878ada161a265c4a70995131625384c48993129c264442f873e10ba1e1c39b07850f161cd83c488f715bc23d43e3873a0f8a23ec56f08f911e62b7847888ff15bc23f44818ade120239fc5710e7d1cde2b887368e7715c439d42cf83b20b3a0d8c573036106ae2b981aa9f5f15cc7d741ad8ae606b20d7c573035d1ce62b887388e7b15c439e52258a0e411a885c6d92215488e0ab816ea3df12448f741b38ae606ca910c19d0a3611ba90fc417088148762118460a437455c37244c3894e1b14261509f8db6427a90cc6c50d7e19ca90bc643229545ee2f786168e4f192c3638726a2d30b841718eb0a2731bb45e050d98ae64362895d1231781443e31a845e8f231af43c8479b8f3622bc8bd50478ada44aa3fcc63f208e1fe25adc6bd16b542ce0bd91229033215c40c47918942154c3c84fa7906e22a26f7c56d2271201e1e68fd307fa201c40a4deb82f6064a5b3c6ed0aa61c3a42ac57302b2062405f836b03651e4638781352165162e85883fa81a3034406a802289e7451458444c78c062efc2a98a17098e13cc284850b177a2ed43038854898f180c5df8791142e131c3a385830aaa2eec35a84f90aae2edc29285710652162c0dc81c3161228ac05c817b012a2d6c5d48b67221e2ee42438def1ba20bb41b6916e96cf2edc5dd8961176a181c1d184911bd6379c2e783c096b7154c8e047918f222ef242ad1f10af315942bc4791942e180c26383290e062efc27e85530aca15e442a8857112e213c45188150f222134457879b16b62eec253921724321aac35b8ba9029244142648bb70742471c2ff8607176a3e9c5b38a2a9f4f15c40da8b09082205ec7d384eb06a645a290ccbbf09fa154c2b290950af1485e5df84fd0aa615942bc885510ae225c5ad8bbb0dca1b9c35b85ff0c0e2ea45da8149242b05bc906c4ed08212d6e27e85650aa61ad42bc88ad90aa215c44b91d2898f2f043018bbf0ad2154c50b84c709e61424282850b177a2eec5da86b50c0e2d6c37044c7978222b42638bbc8b0b15b42c251dd817202546ca51d7837205c2450c4230aae116a263ca170652180c5df856d0dda154c9078bbb0aaa131c26784ff176a476c2c28a2b03722c240bd91d711461e44450909923b9475e2b4879d1162067439580bf018e197c8eb44c78aaa129c3018bbf0dda154c9088ba90292131c355920ca42715b40dc9086a4231bb42a986b72419160e2b68582a41f1bb42a984f90d6a4836372888f2417228c450870ea413223c37048ad8c0615d43aa8bc109fa180c5df85690aa6285c2bc884d109e215445788a310ae22b445088970652180c5df86ed0ad21cac32f85530dce17fc38892078c6a1a32200c4890801481642a88570fde0cbc1bf513783a644da901c12b02e11bee37d86f90b694806294853b0e49202644988088fe7192c90047998fe61e628d6c559235916262ac8588a403190c2da51ff82f646aa7e0c67d1f8147f60da91fb81b6045a8fcc21b063547de3a086f7214946ce2b68559236547d637390dd111947ce3a691e4a14b15c485247d391161f4a674cce91db6415427850e3a1c6133c7da45898ada06f42c4478580ce1e128e6c6f7239947c642a8857112e471a8f7c60700ce0e8c201491f8a0a247a8f6c08d088d47ae2b9852906e206b2402c81d100947a60848231020d3f062b98fc0a3cf02b40114fc181da3f0225ac4a109692d6e5ad8890a3cb15cc2ac85090372161a8f1c1b51061478620b8446906315cc1a980db0361180e50b8831065e180c8488830a3bf019c086508d8ad642328d8d0970fd11e168ce810b1012224c3c24401879a10028d7c81d0f0520c64188559236213fc8d751b1906214242ac856d23622f043a18582a363285c301883102f646c28eec509094e131c095910123b62edc51591838aa2460a8edc1c31fe546c68d883292356) (q (ReplayFast.packedGroup 6 0x1182086c10d025649845da8bbd1776150427a8fa9109e3f7425a84b707462edc4af8bbf23aa256a4afcbbb0a8204ac27a916c915f06cc1d2c0e101ce008a086d261176a2ef45dd854109ea04341d28bb7091e0e8c2bb884f10a23f7442484b30d762ea4457816c874b0e940869261176a2ef4328855f12be12542448a2b1772108c7dd8461007a0f1c2e785dd1536131c12286910542045a4afc10d177a2eec2a084f50aee2144424895f1ec205b24afd2d90749256e328841a915f0cd48e58a168c5b108c9344403879a22ba1d3d13b161104369308bb5177a2eec2a084f51f522134427885110b220747ee87890c5a28ac24a83a508060e8c8ea8bb70ca2106c25b81c910920e848ea83a3176e19447dd8bb9079a20248ce83a712be256c54d812f2502118c046810d251b0fdc370528182b2105429c928108dd106e3558fbc88072eec5de84f50a8249845da8fa9109e3f7442888090c5a28ac24a83a5102a257c4ad84b509661ae435792db08060fec032806307960f341e78bb9251a2edc54d812f012a3e9420cc41b083248ba946c6510abe108c7dd81c908f6118401e928ca5b72eec5de84f50a8249845da8fa9109e3f743168a2b092a12cc35d8ba90c0e1b7c50b833525b62edc54d80b9012a374296dcbbb177a13d42a08fa9109e3f741d284b325b31aac3dac6510abe3ef21d2cbbd24c22ed45dd8fa910a2212442790b50a8213d44af895b177e1ad493f9267074a1b84300909d0e261bbc37888450f69470642486e09ec30c7c372462d97763ea44278fdd176a06d454d8b09098e4b645df91a117520cd4969862d0912123c5dc8bb7084619442af8461021e11ea316cbbb1f52213c7ee91a117522efc263817b10a220244269009176a150427a8f610c5a2edc1d183fb09a20f340ce8bb9017e412633e847e8c5b05ec7d4885110122124426900909ea194482483fb0742117c046862d1115412626883cd033a2ee405f90489ec30cd45df884f1fba213440e8bb5177617fc12481ed03de0f1c8e08bb7074612cc36f8f60a38317fc328855f08b61a446b684150846197c1f791c0a5b33ea4428884909ea1ad493386e107e24b5e1fb8d6ca5ab081403052d389b213b40b952cb829e0672930ca9b098e18545de8bbb259a4b2c0959260a5a31854206824900824b3e2ee9038a4c318542a084f5081a0e8493052cba5963f8a966c50b24194b2e18f833522fa2ea2964c2fd1ffa0c12429c82310a54b1e0ac8174a58b134423752c38742103a960c51b03394a7e281855d0ca242141d8929ea57f13ac24052bd9fba45b295dd2190d194ae629b8724a56f0e8422152b5807a0f12959c6a71f414ac633e8478a55f01f405b52ad90120ff2086c107021a031406082b90ec21f3a955c447102e1e52457c0c7115d4aa63818738a54f208c3d050ed80ae43b2952c6ed21894a8e37d853ca3a31aac8e8519b88b601f48cd52a18aa2425c40a81910a36110a309c61320714a7e22d845f084e4a7601c80b2a53710942da5299884a116a94bc5190e554a560cf851d0e594a4e12f834ca5233e8c05b51aba012433c897d12f23553f362808fcca51f10a43378478a51b038c059528b8bc218642dc8609251318fc4308868a50f1bb43955285868a14f2401c4a1082210341e583a110063f742595283831206ca937c5a50d9942c620190b1096520863cf8821115d43161ad926f218918b625886e088ef18b423b842ea50302fc1b581b2a4ff0e8c933527d884e117293dc3cd08dd49e64208868a4ef0dc40d952758c2a046408b840d007a49ce03e80baa47b402491e52718c6a1a42937c8b70f46068a936c0df08f949ae06f8116a4d319f423e52678a821ad47d492659fbe12ca931c5470af205ec42690090339498625a925f9fba213c2bc525d874612d4220925b902e20d292cc4b51fba495e42785768b1715241d1858b0969147e28f88b6a4ab0574011525386a64946376872ca49f14e4240524da3521c3a925c5d9078945868b084b28daf108c23c46d18dae167436852498d6a152c923d18d096d21d643a8f9ea48b0f34921c41708dd490628d846ea47f045c91ec0bf033948ee2df8f9ea47315dc7ef84b6a46f0574094523586a606ca919c4cb203a0c12918c6350e3d48be3b08842a443140c8815215810202ea895c747225547be02185dd03fd47062368bb8a32b1bdc39b514fa4321cda89ac41708d944662ff8248a1cf01041e250ad83fe0922824c42308f5408e20a863508c13ffe2e783c09fdf131c54d4fd987b210227e7c12b09913f362aa85829f6700fc2644ceb8d5618d43854ce999d633a2457c56724411eee0e787ba893f0e5424f478589161e12451c54d238122762b2911891371594873489385064122448c5731f65222e2b28fd89113142c90a488789ee47ba442c5412159220e19391949103159489a41e18b92078243ec565229d21de10d8fee90e3088c7ff486d839e408a431c5051f99215e0dc8fce834315ac0d0457d8aca15f2162c1d10589080e0e68202849b073c1264253839e094a127c1cf049d0eae1ca83aa875b0e541d643af872a0eba0efc1cb03bd07960e581e488df159c23744b7894212da259c4a1096515ee2b2857a8e5b15a439641a58ad606920cec56b0339068e2b581a28e5715a439544758ace11d2239c56708e5) (ReplayFast.packedGroup 6 0x46342594dfb81f237ea9c9c6390e214e4630a840ca7174e2c9c993911df14e4e13282711b6d4e461358dbea7173a8c9c58e9ca71f09941398f04a71b09b4790538b84ce36829c4c5a50da54e1e01f93858bb607fa9c1c04120714e062878578a6ff1cbc9bed0d10aed4dee2a484b6a6f317c42f784f0a6ef205422353378b9a4cda9bacf911e960b647625363a6c63a0a9a1d3430aed4dce2eb828303fd4dc61c18e84a6df152435d9246a6db0e8c25a4fa79f4e42229b5c6bb14814da635b921b8dda486c39653678dca424e8498576a6cb0e8c92d53639cca0b6472253618a22143c7da535f86be3f0a9aec25505094d6e12a834ea6b313e49245127a24e22ca3eac7d50f954d5e35a84f90dc94d562a3935389fa470a6f5c5471bd54d461aa8153113a0de23cdc79b23fd4d3e04a8dd2a69b1ce439d86d9242e19cc9a5c6c70e3d4d263b1863e9bd302541d18de8a68f19e436b53458cbe1a3a9a1d0dd10993f7e7ef91a0a683157c328845aa66715349998fa8a67f1ad438752318d5648c292ec4f724b94cf601d80b2a677021c011533983da092299bc5cb0e3d4cd60768480a667213c84b8deaa66319f434a532f8ea64c4a996c67b0e754cae2928582a6530b242da53278d461b4a992c201048d4c8e8d5884ca6430e7c29e531f8d6a427298ec5db0d994c6e1988246a6331d2498bc363262b19ec7df531386be0e2a988c5410aed4c3e33c8478a61b43847d4417782ee1cba985c4ef03654c268868736a60f1f843ef87a3260322cc89752fd8bae4be601d81fea5830814120513990861ff41d54bc18e060d2a5dfc62f0b692eee06392c108e12ee6130834c976f031c0834bb5818e06725d4c5f3161300241064a9b844e3c5a44ac7ff0f5d131e88190f70e3a051c0b1c5d507890436263816320160432405d24d111d184e0bd819e87c70f8c27843fb87f6202c44a86e0898f04340b18509229a04343a68bbb02c62efc2638b091536184c0ac92f8898f2efc5dd8a9b098e184e5d484f9021a44e43c844c797764bf45df93011536131c095810d028a0cd49838bb90c262ed427b8bb70a920e8c25a882f219e2efc086874722762f02309c50907b2102c3098410a60f2a6c0bd8bb7082e13e42b58549094204349838bb5074612d441787e522731d1c89c530782c6043428493059fc213b44ae5303818e49ea980cbbb02c64c045d48a9b026a38a292dc5491fa6496c259530182c64c02978d2f109654c0654d84c725ff0cd40b652fd82c6043497dc509208d4be608685091536131c19a8174a5eb12dc978cfdd24114b1609a8e3aa36b203c44b512b8f1e4286804881d1f934b140ce4faf87c203ac7e44dd19ba20b7c6d24163821a058c5dec5590a121d342c14163821a2a6c0dc8b0902f62efc895810d1f9a058a515c6b71f210e9e2d286ce82c7043454d8bbf03722c240bd8163074e44ac0868a9b098e070c51585091bde2edc05c8095177a37d630a850912ba10347f292d2977b2edc5dd8bb5074637a42ec83c092bb185420844f38d6a42821d3c10d15362eec5df81b9161205ec35a912b021a2a6c0e18a2b0a1237bc5db80b9012a37d20b1c10d1536131c5dd81b9161205ec19a8ba909f22d6a086c10d0a0a25740b1817502c62ef454d8547021a0e9c27e891f175225740ac8b09064605ec2bc8e75109a1d0480491b482c74bc40b1812b177a13f44ae8a9b0a8e15e4426884f219e425c2798bc1235237ac3968b0906a63eba856c54709fa42b2974c7a511314a6e6f591c39fae15e2856c89721ea15e24b0c6a10d9d25769788a9b177a151c8568bb509f615e44279097025625749748bb692bb04341d3891f25e2051c8e186c503fe130435f8a9b02ce180c2ae895d12c21944124845b0c1a4a6a8e1cbbd1536151c8568bb509f615e44279097021a4bc40a3812b074e157428290f725e64bd424a8489091e28ac5dc8bb7036a108c584846102f6470a97ac10d0a0a0e9c2ae90f7153642b49788167028e180c97a83c525ef40742e78248a5eb0e9c08692f1028e42b4282855d21ee4bcc1d0896112ba2a6c3018bbd0a8e2ed427d857910a220240b3891f077607fc97a92f70bfe18341fd86fb079a1c745dc86890dad4bde08683a7123e4bc40a385050aba43dc1dd81ff1536059c1248602a5eb2ef45da84fb079644641fd52f38ca2192c1e250ada5e2059c0868147074e2a6c301891f0a0a130c30a90aca5e32ef454d8547074e043448f8ba90aba141488186ab09fa4b8c2bc52cd80fa02ca7b0c8490dc90e9e0868bbd177e15149668bb509f615e4426884f2012433c84b8a9b074e3d840958149175246a48c343a7829e13bc0ac83a716122f040bd819f06a64bbe33d8fef8e061cfa7b0cbbf1fde4b345da8bbd09f615142bc885110923d84086850502e53d8619a8f610d6e2ea21d3c159074d4b367f78bbd0a8a0434282861509fa15e44278851212e212454d92cd10c62ea435b91871ec246a4976c12b02e54bae2758410a5d337ac0cc8b09012a06d451544f39536151c6f584f2a5cf0f6423c52e582b605ba971c85110924b8619186e4a49b425c85a924ca5bf1aac37052dd8a32111a90bc64b242d4b6e26d84ef02dd4a0601e83c2a4c313bc0b8525f8a72118292cc3cd226947562a084f5091e0e8c92c495fa4be12da4adc3c70baa)))) (q (q (ReplayFast.packedGroup 6 0x9f46484433886632422b1c17b0a8e0642219c43319cd10ee2bd857d0a1a2812219ccaf03ce2e0c5cc843308764d842b14a05899a11ba21dc56f0ae22e6c51380af021e10ec5ca45638ade15cc57e8a05015e043c57d843b890a327a219cb9917060a0c65781e703e607c42b185710ada15cc29084d7174a2c0451180af021e2e4c5498ca118ca327c21b8433087605ec64e903906b648b43ce9097107a0644376812b22d62e8a5cccb83173232025d0c4f526212e660f3856f0a5e14b42b8856d0a42135c5cc8ba5173612341a7834d05de0bc41a9910302a6524c5d04b998506079c297852d0ada14845cc834f05e21c940a992a517452e6614181e706b615bc297852d0a42135c1a782ef05e21c94881947517322e7c2468153292713d498890e1034551d637690df099e4312640c28303ce14bc29685710ada15cc29084d7160a2c041a7834d05de0bc41a9872522063202a38c56d0ae60722640caff160613d486f4b83995e33745c1837300f60a0c131947101f2320430d875704a551c61b9807b04c651d430d8d00970715b42b981c90506079c0f981f10a42135c07880af17060bdc17a91032072340463d8cfb1a0a33e46538049086e51c25c1c4e509d2135c0b981492706102c6808c7b19f633e41f98437170552465be8b79090a2ddaa47c06d291b1da43e6548b8c12522642587b8a90f01eca3ad475056d520e01781dc99eb520c67a8ce1045232e218ec15306b64c1c18e548585ba3b0aa41d48319da08b465b5483844a08cc6615481845208bc6a9547f80563e7aa3ec5d704fe1d3c32e547b80f251daa3cc02f1f3d51de31082bb28eb1f54129503380a251d204fc2bb2066027aa3ac5e520530aec8148202a8e716342c8863ea8e300a41f9904328df01b4a36c7ff0ed951ae03c8252a8d314240e19046a8cf0f34244846ea8cb07041c454638d460b3a33ac67507be11e2a30c55b084619341dd845aa547157c9514bb7890e2edaa2fc4b71fb6460aa2ec88902de183c27690390815516e27d84890aed021609080850045516627d9400a8af13ec2be463d8b7218f2a2ac72b116a22dc41190f508da13342bb54538a0a051c0b754519b7e3a8c13b8f20a89f09f401d80baa89b09fca1347458e8a1bdc996544b866e0e2aa24c55d0abe40e292bc00f003602ca6a2c5d50bb21c7a69bc48f24ad1f6e3ed8229043a08d469b47db8fb608bc10b8d44a88f511c79347db8fb634e2a23cec504e2378aa22c5db05ee1b4aa21c00d016951067818ebd04ca3c7a6edcebd1bb609c478f50dba882436c6db826d1b41436e13790daa883377475f826b1e0950fe10b821d1d4550f600e80110175508e2eb942303f550ee78c8eb704e63da2a1cc5d703f550de198838aa47313d491c54358f122162a19c1b703591d460e28750a863176c0fc50db84ee3a72803c03b03ed3b467d1929c9d9f1574362900721ed3aae8e785769b5336a476782751d5536ae7568dab04ea3b42849d0930dcd1f6e1118e9085cb0b9486d87daa85f00640a6542d9f464f84059542b92b223ec04988c8a853007c010914aa84f175c0fc542580720532a11c00f0022452aa10c5510132065a0ccc5550a02161a0c7c18f0a2206622f7c5ef0db9507e2a2941d89fa15e2a0dc4710a1a15daa0cc615216d03a62a1857681c703a407180229b3702e46cd5417807a01f405a4b63909e205484b854716c5178e04080b487af0e5c2f183d710d61822a0ac0b91bc549e693c8608a82707540e98244a82300fc265540f807e010c26251438376450aa06c67b0d29502e1d89390a6c3054c27e835b26c248669918578a29f48648a78692a8131c8c8a78720a80f07340e88318a6ef4ddc42750fda1fa0672a02c2050045500e30686770d2950062a28576a7ff07640eb8346a7fb1e84411879f0ad6031c1e688110a2611ba9fdc6831f7d4fe628085550ea6161a9fbc6a327eb174c36753f38c921c8a9f8c6cf0bb213129f7c5270a520d329f6c255050d05de1ad817723fd455e37686e522ae1caa9f5c42b00454fa623f847d09da14e40d953e78dba17bc20850858a0642129f2c50308210fae1f5883aa7c717fc37353e1807200f426240d182ba03428a7c6f7242e453a9efc67705514ace1a692b3068d104e2e58244835f081415240d181a2057e0ae81b1035e057c20953dd81a6035c011537380764dca33fc7390cfe1cea9edd1ef04894f6679a80ff1be14f5e304884b0f5d4f563a793a2a61b054c0bd835b261a067a92bc3a30a823f4c40a9256a7a714dc22d53d186c206241a553cf831206ba9e6c4dd09da103a9b8c5ab0da50e061c09370a797399471482d71c894f263a790caa78f1aac3a7872082bb06140ae81aca78b1af4442495f8a82257a44ac895075548de0c29236a7871b948bb8712a7830d8c8ae53bf84aa0a2a918c4f50a9a124c04a85771116213c28d88151fba111c91884b6a77b182403693bb8ed621aa9dcc485276f105c23853b58ca61c8a8bcc4f922f14ece12a8346a763141c4ae53af8dfa0d2a9d6c5370e754eae0c582cea7531a9c167525582be49529d3c1350a9a1aec9d2c4f9248d4e8e1af838ca36b46d437353a18a0e10429a2c5ff0c6a4d128aac56722a94e7e35a918ca73b155c8db539b8ca61c7a9ccc0950aa206529cbc50722994e5607681aea31b) (q (ReplayFast.packedGroup 6 0x33e2634c5710ada15cc5cbcc2f18564d845974b8f88662e5c5c781fa972f175c2ed94a31a112e3e01f947492372dec35a8b7e89cf0bbc1a5402f995e0dcc2b685730392139c6348d0318da342401783730866139426b810f19f63264234891b171e10443458433005e31b427284d709ce342467d810f193231a4681846906e6246c5c784110f4e319450b4b8f8ade15b45cb8a17170a31f42479011171e115c632491b98ee1e9c48d4c7d8ade14ac2b68521172e2e142478c7d171e116c3458cfc98d331b427394b31a1200bc1b98433296a1a24343891b294631a450b4c6d89ce52cc6848cfb18da340c344829f048d320e0ec81d7069d31b627394b3190631b4148824698db197c6418691005e14bc296834f03b20b24636801d00fa0aa410387f329623422636c52d0a5e0d3c16382c303b2139c0178c852976043c1248b8718d932162b78573002e321408780ee990b197c2b785710ae6326415484690402275418e892e990734240178373086615bc297852d0a5615c42b685730a42338434586110c1a1c943608c85069e52a40ec85b5003a00441cd845b016e043c6414c8586e6139c6848ce10a5a148434587250d82183430894b30ade15c42b6857303ae098414b85b51907326423489d113aa4d844974c7f8c6616d2273c33509cd31ae028902890e307344384b8789ca13a496a47af88ae19722dbc22718d5139e2738b870b6e1ebc17683730a5a148463a8c7f0e42332263fc52d0ae215b429087550d161c9263acc7f19d91ebe297852d0f5d2e1e297852d05d21ebe1a58291069d16de2198a1709ce00bc1b982d109ca15c42b6852109ae34243aa8c75001200949f0803d007231943458717082208342ef8b870b6e078c3d7884b19f633f43048c7d87f20fc463e4b87998e330c6528cbf198212c41f88b8689cf00bc1b9843309ca139c2b8856d1906003c008803b0072334c50b8d090eaa319432186870d161c5c32585fd26520c0a641cc831a1231d61b985710ada1d5463a8ce718ca00bc2198651197a099490a8cdc990710cc50b83730ae215b4641875519a631d617482f505ee31d2641c433142e3354678821b190531d6219852d0a421c94181864b03f531c61328cbc98df003c05d4c6d8076008a634c2f118cb340467382731979246e67a803b03f6175c2ed94a290db00eca1c45b78b6e17242e385c31a16343401e83c88f4f1744127c03b03f5077648d8fa8805f52dc64c824f005e52dca59852f0a5a53040ee9474849f093c01794b7193251d467b852f0a5a1e9c0eec2ef03b91e9e2198c77142e0a74120424f99de00bea5b802f049e1e9c64d8c95190a21b41b984330ae215b42b98335293a180c3aa8ca290db09c464b47a7849e00bc297852d069a0a4c219833519ce31bca5f424f805e14bc296949a805f52dc64c802f05d214bc29681dd852e0d3a017d4b705a253040178c851916321c6388c67052e0a8c3d38c8919261f44127402fa98231b4017886d192e31d40ee8215053a333a0eec2d103ba1e9c81887d1052e319466c486d886621b46348335142d32ce34d82c498d3089c634486d90da31c614e8c6e90db00bc16881dd0f4e40c43e8829705460a744368ccb19be4a946384c6d992a32dc14b82a3053a32d46628cb310da1efc3ad8c6d18de4a92a60d4c12986325465b8267052e32d2a61c27104d6325c14b8cd8a98332146458c8704ca0a5c64454bf942e52f66488cbd04e2339aa5dc37328e152e62e686169a6f13fc69b54b7995e02fc1b9811528e152d6296852f05320d3aa59ccef19ed52c61b98ce0a95f01b4a56c76b0f59528e29685210e4a3382a4ec35514e151ee133947a99c315c42b6875484b314bc2968fc284af096412b820b19c14f5e5408aed26c22bc2670d3d7041931ee65e822718f531fe6708c7f044e330a670c229293910cea518333086532e62fb820c98ef31dc65c8cb7045631d265cc231044a31b263bcce11972089c63b54ab93da280c9b089fea95314b429586710c65082e2d3820b004533b665b8c75045e33b2a53c5f304193326664856d0ae21d5467854a3a94610ce296852f04aa0d3c27484d708660bbc0b944338a5a14bc12a834f05920764219820f19ea0a1c66885cb0be6083400b9056a94714bc2968255069e10cc2b8856d05da0ba4a518755294b33c4664ccc9044e320aa51c52d0a425286329872499a333446708cb70426333a668d4a11966089466854a18432084465c549f8c36094aa4ec23518d9526e174834a98df31bc108821b18d931be63782271965334e65e8ce70422334aa4cd36114dd525e079804900d14d6e1498240886710cc046935b26b933be6778ce6a92b13ec608535b8a5e14b4a4a82e926b55256297852d04aa0d3c1779474a92713ec90c547589d2135c0b953d7802e16d2988c7750135438e37690e2a54b012c5c9506980f6094a219c43319ce31ec1688263005607743d487cb20d145ae1fc8608a0d3098c15d810519f533be1ba8cf299431884129424f8c42093a0efc5bf0bc24f5c0ef4c9f8bc2182264ec1050575320607880b498cf07740158c6698cb3194677829f0546333c8348c9698cb18841288253192e001414e8b93199d2e6e0288b92973301441014433886632f25c9c5e904052e0e03d947695fb01f40774a0580a2179410144338866) (ReplayFast.packedGroup 6 0x331aa83c48501d154161919368aa07175c0ff5501810202da1c7c749071d53fe12d834ca9fb176c0fe54fb886a22c2a7cc5d30d9901ce18b831b058a17ac03953018f3e4c02a7bc6f70e4549b633e926ca9eb095415354f38c0e15241d186e8a9e30cc4a704fd19fa211fca77c0eb0045481e2ff9206a9db13f42a186bb24c953ae1328e48a9d302fc9c64cf799ee4aa2a73c1d7050d53960f8828ea9c708cc11b810aa9bf1d24a6f54e18e9e4c4aa6fc3632551537631c8097088d536e3a48363071553663769342a9af136c954490b81be0ab221ad0b51fba153c27c86b5096610d44855265891e0e8c9328576a9ab176c36754d3a19e4942a68c639086548ce9199102886b10d438552338a0648ca9b8c59b26e1533e0e982fca99b0c8c8be54cb83de0c12a64c379211e1fa428e94c7a16a45caa62c507216d530e159837ea9830d64847851d217d4b7628792dca97f0d641be908d0fce147486e54bb8dc252de8bb870aa96b1834308910ca96752cc35b86b517d552ce5f786bb185952c61ce84a909e1528ea518485159552a62b884a70aba1bdc7d154a5814a02ac01152238a0a050491154a38906123c57046e989f21ba2a4dc2c7025152162cd85a30c2d04a60ab8128a4c3136c930548184160832a3ec15b00c151d606b92d587ba4b52a38c68b26e60922a2ecf1b1e4a12c471751b989b246e266ec3dd00c1330e66e8cc2a89f104420585cf20714bbe1b692eea2bf13e48af490b8942152441e475f92162434011459782924bfa039c75f0b2d01c6038800100e550e633e92e6a867153c8b0c6b7214d2bce57993b68dd345843744fd181ca3f429f5c943128e008a8c6c4ff0a920e8c35d918ca79f0dac9e7538d8cfa3fb2767c7390cfe136c76753878db20b3a9bbc6b5214d4db635b9190a6b7153c1d1939ea68315a4867883b0a2a1cb2999c58509b2137423d853903554ca62a4936c83bf08a40ef5033843a40ca991c547243149fe27d927ea18b054c862458b89ee162a644c3311911082e0ea820aa61f099ca355267845a520291cc541247144ce314947ca25b0b84a42484784ca4e3241fc4f524cd1296252883e8d3b129434e4421894a211a1ccc399084120061cc88008ebb0e5c3ae462b8bb218aa82cc15928650786040944e8397072c0f04cf982b233e2389c5010e251d4628487509a1b0bec9c344c38a06130a5aec6fd16b9342e164910a9a0b13e46764d03826a4cca67ec47f08fa0f849f54cfb838a066267cc1b7226533de36d86d9221a19cc39d4cf1894e4162236c489079a11b223bc53d011211da677c4ed09ba2572676cb5b0a3a1e42670c1890ae61bf42af853c99bf037c2404cd99eaa3e2c16f8ebe92ff33644bf86b5130d33762d3859f1936185a66cc6bb0d6e276a66ac3330711333e45890b50e15332e280855521ed332604c88d4998f0d9c1c74cc5873616bc2cf8505098a43dc0a486ce992714ec39148778fb6324c43b8e99044e352a661c39b073a142c2074cc18022007465280ba997f0cfc29e4cb78dfa1c8a65ac6fd0a7932ae1cd812b195314142624ca7994e121424789b6994f270424489b4994b0e6c1cf93409947150c242841726ee2e8264dc39b073a3266285840a88c70e6c1cf855f0ca2118a64bc50b28b932561cf839d261d324e3ed8d5b1d52085476e4c918a82473c5d04c8983ce092263ec9970746267a633c9cd137e0e8c4ee4b8f83ce0bfa3d7c255050e0bc41a347138aaa1312386c093012a2c32315c4c1078d16de12a81f3050914b62f6862b0b6910ce386850f0e2500be3d78b8f191210cc0178c7d0b6e285c297852d069a4d6c64c8c9101ea339a017cce718fa00bc3d785b705a20adc3e687ab197a520c6334c8ba64615ea63ecc7d19130d7c5c34c7d971e2e1c1c481c1086616dc3d78a17171e2e1c63e803904920e2c05992cd01021a241554c8784c218ca63ecb8f28e931a6040834c95f30c142e982fd0d461b323d7c7af002252f46388b8706be2e3c040843328ca02ca3d7cc71297a020463287af171e2e1c1af852d0a5e0d2c16482c70c52075c63447af88662e1c2db835f171e0e2ca5e8c6518e218a4345874f19f61ebc67e84e50ae215b42b984d708122be467c47af8baa1eba57cc3f1171a2be49b08b8898e3339c6388cdc971f34245c38387195d16dea528b8718ee0e1c65485b719552e1e5c38ce718f610cc017810d170e52f45c7856d16fa15cc57b857118db4d845c043c9807a17541e44b8f866a2e3c27484d728e205d2634c249048217cc10285b50046173401c8304971f00bc19a8c8918da31a40ec82c718fa2e3c0114c7d805e2e1c0538c6905860cd4120820119f631f418e8c86991313a426b803902e531b619a8b87258131a619a8b8718d231b41488240990f15bc2b68573165a2cc42428b2a98fb15bc2b8856d186630a42428c20971f15c42b6857318f92e1e5c78335170d321633b86710b6931f64d989a526c224a25c3d475195e2e3c0f681d328e20bbc6348c7d073632140878081170e44b2642c52d0a5e0d2c14b811498fb097c177852d0a5e0d2c5c7829709ae0bec29090f703da074c01785710ada15cc5c3813f004626cc4d2892911fe4c344cf4c6d8a5e14b41a54c698a5e14b41a74b8f89ae10cc8088521171e0bd426282f7005e31a46538d050962))) (q (ReplayFast.packedGroup 6 0x60c5738327280e1194282815306aa423c1bc85110a3a1f9c3f4915b216a0c5c38782c30d5644141b693b315b24484552446587860b440c0c4fd2b4e21643f88851109221348ad9009064e0d540a987e12b623eac18d86e706fa068c356818100a2179410e82c508ca080aae7c36d2b35573636595cb8776132aae4c6c30d51501ead19406ab8f1fc4441540787860b44ae3915103071ad42a584f9094215ac193835502a655549cf9359111a0e5401a900922b620ec7d581a3280e060a374c3a10dd1571e80591512ad22baaae2c36d2765570e159837aab831ad486055bf89f21ad4aaa510fa12e42d40ca8433011a443aadec093032956ce7d1842e906b0e8c41a8bf8a5f74f8405a525987724f84a078044a1d313e435a93c2a1ab43a40cf45818b0219e4292852708f213ac39b4bf9890649621e1d5b32b7a435460583c326c2301a1e1c3c32b6656f497d8bf8ab7b56f4ad1c3272b45546e2a5951aab7b4354ad99151157156ce86a83732b661d5474255bb87621032ad9d2fb2b66402c19583c31892457c4478fdd23422b6aad9d00b0d6e1b4474154c98eb62e4a86ad5b321aa5324ac88c06a99356cc86a83c317f2155ca6455b988465522ad0c0af02314356ad983552ad20c9cad084fd21aa569aadbc5090b0956d6829853ca55b4ab442847e182a61f82ad7c5b50c8a321e2128c868fc30c5c3f090f50f4656baad9d59126da55a4195909115d956c6aaa888d112e402487a95af9f5614442bc55ab8da214dc2938961077656aaad6c5370a4e44041d889612b57174c22d55a98a3214348b955a78a8a15e2ad2c54526cf13f49b3559f8fd6212437154c98e8e46da9b6c35520e31adc19583790fd6212474394c90a22423a743c4cf0dc92fce262907122050f0e743936d17e6153c1e1900b22a22ad427e8579109a433cab68ab8ab3b0c9c1aa815306361b9c1be903303453a1e9b691511d0e564455a4e879d0e0f0aac4c347069a1b649d5554f864e0dfa724ce631a6a089c72450ed823243b4a52536daa9e2fca895c0c7082e44ac0ca52c387964b0a744c25505112fceac88bf29d0f1d1c0cc4bf397e6402c1e14bf3a2a22bb21e1d59107863a243688bf322a2153c5738acd156613fc19586b726da3a3c3a38aea97e70f0cace49858e8e45321e1d1510da20f0c35a8e8f1d12553c5568ab50746562441790cf2ada260e3a38ab887873a24acf88a3180e228c5f983a3130626140bd854909f212842b583c30d5e1ae4ab48c0b06b20c9c0a99301260e3ed441988110dea12d4097807287872fcc1d185090da210c47478e872b121d1c1e1882f18160104804835902de053c0cf48a389f21aec451559f95a22adc195918c9d133a24acf91511565568e1ac86ed217d567eaa78e892b3b45445745587a94a0462744d5870da2567cad086b51d1e1d1c74491510d6a152427c8ab906b2333c193959cab43454455a559fab0e553e195954eab3b10dc9cf558789f2128428584310ad6561c35d8ab702f60c9c1aa81530cae42343cf88490fbe2044373831b079617fc100821d16e20914967840eab3709549f748a382f6228aaccc32f056a0df2acbc3391fc156562429242ab271a1c7f7559189fa0c9c9a85577879a55daac7c32317e120d641a9588ab1b0e8cac4558586b25612ac5c32916e955ae20b956aab0f0d541939586ab1313e42a484b2ab0f13e437288990fe20de2a91c15b2a4538366e58d6101e63832ac2d4bf099e3fdaac1c153297d55de06384172aed540613e9500ab0321249804f61863e3d821e0c5d50781553e1aa81532a9d55fe1ec944eaafb153c9c946c78d8e1b042da557b882e031cab555798e9a3f32978c4f925e14b7e2ff92dea3db0a1c142863523d955de0d192a72ad555d60a994c09fef3fdc37255738c6210baab8c4871fa555be7f3853c9fb317fc7ec556d86b24942ab5c48708dd556eaad8448a607124420b9302aad31d1c98ac36d262941b6280906caacf07cc143505d873a4172ab2ca210d6a28929dac74d276954e635b95388ebb1d743dc55278a024f84a93411f90e2047aab1c7710ecd3f461ec8fd0a98f531c44755618cfa1a422c0c7470cf246dc2c08582aabf19cc3a38736aabb1d1c5b0555b87421aac66555598c2a1a42aabc2651d89060e02981810306001c3c68136aaab0c9c372555390e2012c84151218a9e18e41bc908f0fd2147489055518d8a440aaa7c54f29915536362864b0e49552e37b8741276920d64118834aa9319e423e55478b4255162d886ceaa8700eca7e43a78b320e9aaa0ceb11e820b5c71a553f8b3e16bc36754e783a6539aa9ec5fb041954ee2d385af0dba52c2a9cc6b518094b3e02192cea5ef4bdc1e04d459a8a0f02a9bc2f52a6b00fc0fe5533a60e0d6c18b553183da0c12a97c03f2a0554b680e8ccaaa571a7c36785990db954a635286dcaa4f1404836924b0e25549637e835f0695548e1ee8cf08897074c0eb8284888b1114286844aaa43035c10282a8a9af079c14245878e960d8ca6b8586998f1d2c663551f83ce0a3aa8ec12305d60b3aa8dc4f922d954662eb81fcaa2f081412255158b3616ac3675513818e11ba667c6ed199d544601e9038999f333c92844d789ae14f2a87c6a329a954362e985d5099530ee27c84ff187553eea7d913aaa170d4c9a155098e92) (q (ReplayFast.packedGroup 6 0x15643a691b6a21f05ec84750fd83e20a1287dc21b254943b61ba8e5aa0930cac27e93509af721f47d48aea9007157491045978d92461221ac7410dee247218bc183062e054c2cb8c2d09f2128421a8c3128d214244c28c1f186a15241ad8ac502f635ec60a880307462dfc08b80bf034a1e747ee91a1096a43ec5f74d7b83060c5c21a8c310a12161429485270b2e30b4a348c1f0a9226a44d590ed296635ec0a2813f289e13b482e8fe105d6097c1a74d7b82de055c87e43eba5c20f9c9b383eb1119200e0a9856b0652181c8da83cb079a309c374c0df209110d60c183170869165e8058183062e30c421acac50a8e13f42bc884d201205ec0a9923e87df04ac0b643178b2e0fbca34831709f21ad42a584a103061ba46bd84351006223441791cb25c245b45be8bed21f704ac97f480382a615ac867883b22760f2c1e690fb186510d60bd86b50a9610d47d446e9862e13e435a854b0ad6142c0a988030bfe1b84374888f02564af26bdc59707de51a40c1935a8b2f0fbca3495ed062e060c2cb8abb1af6578c5554d7b91fe23f435a854b0ad6054c1f385ff0c0e2a2419a92ff0232045c1239261027e029c02c802287cf13e425086e125e2223444b883b21ea0f9c2bb459787de51a4af68183062e142c27c86b50a9615ac8dd4435907e213c1d0910e862f060c1f79469062e2b040bd8c2b0a8a580218bc3ef28d2060c2b584351af6154c9ad84ff062e165c5f686b7064648440a992e11866223444790b50e1e145441d83cb079a43ee9a38c248b2f060c1f79469086a35ec9ad84ff2bd10c5e0c183ef28d210d46bd935b09fe156c66285050b2e052488186cb274226845be90fb111a433c89d831718654e8635584ff0306569c42893a10c0e2544991831717014e8642484ff0dc14d6e2a9817b2c02304a6bdc3ef086a156c66284a728d2060caf688fd09fa151455d935b15561adc19192e126ce223424490cf157e35ec2b784230cf21c0c29e95490dae06340c5805b09da514c011535b8a8a13f4afc888d112e433c87a8d7b28b62afc06f95b8886b42140a381490869470632a828e886b4404add84350b9a551221ac5050ab6129c84283b12b5a050420584e520ba3e8c21395dc87df060c1f784350a12261461090b315791ba68dc816d08160c7c37450ed89f21284284856b02a6200c9d085ff2c0910d61f785090a9e43b40c18985229a581c35a84f9086a58241d1935b09664bc418f882f0bfe181c8678d7b02f6470412381170232092403e82a129f651c434854fba4c257d28e0d4fb170135ee89d8ac6886b13e435a85090a9e15ac8e0817b2742223c7ee843522da1bb40958d7b25fe46845f853a18dca1b8418f85ff1fc213b49d04d7b89f21ad4250856b1702474c1948153111a35ec9cf51c189f21ad42b58ac702a644ec40188b30bfe4702b04cabb182e05eca7d5607958230bc0bd913b06b6054c45b87a3034a578605f811687fb0f3424183fca9f715ac37694faa1db402c1f7d0ed0306578461584f90d6a1284af685530ad6054c1f7850b100617fc3709605a5e222346bdc3a110760f2c20543ef985613e435a84a1183a304c1d1935b09664bc418f8323065220bc2ff8bed16fa20ec97f83ef04924bdc17d8d7aabc313f487681832bc257a455e55e189fa5784af4d5a7109e425c426900902f61514af455e18a8a13f42b58ac12bc21ad428591bb82a6200c8dd861506522a22b01c2ab2bfb01641065275a446008a87ed2e52b0e46f287dd1cb238e304c2ff8888a1f317542e990f6a1db57f40c190fb21da0c7c87c832317d943e60bd84fd2b4e21344279009212e14140b681750256053c2b190f9033937ae0958deaa1db43ecafe855302f6129c0c19603134a26845f6850502a6448c35b8c330ae2581491190fd25c213fc609811724ea57cc87650fd82f622344479009212e43f2b02c3391ccd580e2a9817b2c0313f4ad3884d109e402484b95e8abff1d5473a50fbabfa05ec0c195ff21f6448c61950fb8292141427e90fb2b4d57fe0a492cba5b64bba87dc84f212e2134804855302f643ec0b780bf259557f60c195ed09fa569c428884909fa57e455595fb8d6e4b82afcc59702922a248e391cb0bfe222455d54bb8dda52eaafbc1e727d957be2a995eeabeb079c05d55f389d6136c4ae55f18ab614f2af7c639078645d438855ed83062b0aaf5d4a5050957a60a990fcabcf1aac26452b7882e4adaaf0cac124fe2aea5b6c60716d94d66af08896a377142c2a284fd26b24e7c09583a12375578e25086b70a8a13f42b595e2abcb470445955e38646054c9709367273e22341f3883aa1534944854951aabc343d4a0f55df8cbe4a1aaeec3b108b941be02d906eabb7482c45855d989fe4d6a8e5c4ff2395575e27c86b523a546c61bd91b10329560e1939582abab1e3c0c855d383ce0954121868b050d574619a83271ce9060e1939575030556c69c0872ca937062ca4d55a38e8e4e5aa03c0d30221256e4ad845c83070c9c0c15261828a05b20c1d09103051f862ff86e288cb0d540a9908c878715441e1418388ca060cab48af088cb5644193909103062bb21e1c0990329060ead1940708ca060c8a88aee830745440c14317a5de0db4930914b05da09841a3418388ca501c1e182d1062e05240c18ae6862f1194a0383c305a2) (ReplayFast.packedGroup 6 0x56c89e4955a2da3072044c465011213fc1f2831701a62554282855d22da2b0c0bd81531afa30cc1ad86fd1d1a22344eb92e09d1b13fc8e64d7d81a6119418b916d1342269404483e51af9022618b916d0111255648f916d17d91196069846512aa3a34a668c1a9d1b2554232857501120fb427e80d3062e123c2a194ed0aee214442491bf1d9e4c8c56044c79fbe3ea2232c57501120f9427e80d3062e11944cb8995157a35f49918c2088cb15d404484fd01a6123c2a18577109e214484b884912aa131c74683170a0a13f473184649d1b13f490c8ac6898f0c5c2ba808909fa150c247857710a2255437b855d109214141f284c69cc71aac97044c7a5c21aac3a084c692ab034c2ba83ed062e13f455591bf1d1902261f680d3011230745f68ac312aa394661584f9026a0c8c9b7495581a6022460983ed1342269418b84a70aba488c91f86fd0a16255419c817509d2453a044ce5123ce0fb40448e629d9f30bcac7915e9cc7398c9c881170c2a046444483c927061a442ee82a10489398e2858339238a05d4276944f0082102a044c4fd01a63b3c1f6808888cb15747314089862e157491f922308ca326c2a183170aba48fc91184a70a1613f4069833902ea13a4276815b082217fc2bc86fd10a2022442491c712a1479e27e80d3182e46ee9918aba9cc737ac8814e5181a6398c609831707da39428a7c15b0111398e1f680d3062e453c6068be723ce0c8c731917d1835398e4ca89972376398a8f3c0d309fa47140958abd0a8e4a6a8a7c3ed09fa034c18b8e511326263c5f283231afa30449b78135157535f63a086f70aba14148a784c687db034c6be8ac302f60fb46198317123e30ac2508c1d23ce13fc0a9835b236a2df497f812b265220bc8e6d009219e4d040d2872f07960f3405f865f08fe30926bec3ed23ce13fc0698d7d1d9f30849918abc9afb13fc18b891f01a6123c2a1857710a221248e58d7d25fe04ac8fb91d51d9d35f65c0932315110fb618b874101a6479c8e68153183a247c61583a3094213fc1f2856b236a2df419a92ff25ee04ac6be9329105e20ec1f68f96a36b054c27f80d30ad6181c19491b5079a49ac61251cda3ce13fc18b91f902f6151c2bc884d201247328fcd1e709fe0c5c48f80d323ee4bfc55e848f01d2214442491cb151147de0958abd23aa2b028f3c317123e034c8f391f70a1626844d290dd192d47de18b80d3123e427c8fb91e70a16437427e9323135e26cc64b51e7a3ee427c0698c13182e461627e9322a1c3414c9498022a1bb055c09f816ea13f0c5c069891f293623f447f8c971575423637b874121953b3e9918c2e9d1b4c8c5f84e8b9f4602ea73ac6f70e823b3a738c81110a139be88184cb0a06407248ec6f70e822472736c50525ca13141de80229cd71aacaaa4e59a17e3a341bc4d35824600fc0a64d2b8746271a069d15101a518ae020862a81a70c9c0694b9d8aba1bf49a0888d0dca275e35590f7220601049798724923b453c48e40d3862e45b406991bf2aea2bba069c31701a646fca03835508d64bc244ec88d257a225a3aec85d0f711906262924b2205034e8a8831701a645b45499361237e2a5a069c0d309fe181c4eb831701a61d748b68355065e13fc078864126b62bba320c32f0e12190419c891f1139275e32b92e9238d21be01f81f68e3b1d0437b909f0c2e192c2e6871c8ebb0c5c069860707ca1bdc3a08e8b213e4cdc30b46419cea181c73686890d1639ac72c8e711cde122424782af0c321904437885b0cd2130e1ac846b9af60de2069c0d322da0c5a069d15101a5119630a941312a9034e8c295911a6a130c193846506aa083c18b856b15de2ad40a980d315ce128427c915f111a40248ad90cf10760c6c396872f00aa17ac28e81a508d61d745cd40d38aba488c91f80d292ab142c08b811912ba01f482e40d3921e24448dd80d2898711942858335260911964aa832713ae05ec2618b9d211a0d6419c8d2b02a6119498391f8a11b30244518c5e9c871fa41bf44c382f647140958327062e130c2ae923f03fa0d5419c90dd1fc234ac721814f044e423286ecb6f21c22e92044c02320a63e8c29e80890225275e4aa91c502560c9c18b8aef156a0d644eb8ae709f21aec8af9247111a143c86e49d78aba48fc911890f19860ce47f0815b01a7008c069811692ab526c18b891f1986325c193835513c2275c4aa84f926b5325e08b8c970232034c06b91e72379526e09f949a992f045c06b81192b42561c055813f192d4d6e0a99301260e52fc424831b043a471a5cecb6f11462e72731c55d244648fc9ad80229a6b0c5c8c283271a6a0c9c37e891f1cc54bc68248ab89af713f4978489d89fa054c1aa9361113a35ec54b837d109a2144157900922b62124ace5407866a399a9d0c255054946e60a983550345398e28587411cea398c0a291b9081600f408c4e638e82432c64b82f91cc54d6ea549406a47f142c0a39258a30b48fc8c25167a2ce440a978c7e70fde4af686790f52b6148fe8fb910926c22b4a910c50f217d47de8df8316a377056ca3a50e19f6242fc746c7e9212e46a2731c741273646f272bd0e110f939468fb84ef2be6565a69ac0f122ba1d0433d8e751cc63a3419c820f1a6a01c43b2876b20621f3c95282bb1ca20a4411c94eb1cad46168a88acea2db))))) (q (q (q (ReplayFast.packedGroup 6 0x568428585a1001e007c81c8465066641ec0a6816ea0f7142c83d44658a161192b0fd61f20a3075c0ec9050ac3f326cb0f54ada95a072ab11c5510aa63132849c4fd2125588656d848515c5587e0e092232c3602ac0e093dd022d587684b884f0af5586e0e08118ac3340bc0fe85d1081d569635b95a4ac2f13f49315615a52e50d6a1a8108a133426483656138b7a0fdc038946d075558462e881fcac1f025c69b560d8cfa0aaaa9ac2fb2a69582e024802701e601b28b5c5b90bca45aab04c5bd10e2581e1d587f70f6558162469512a8a3468409a88390f32063aa0dd451283511de23b930a9f7306243818fb9220d464e2829192a4b3140c92c56018f3222ac84455f99e923b0c1698f58abeb3d541848f46a24b1bb41ac912506f557b627e857cabd320748678470a7e314142ad93f12209578e31486250699577617b94fcabab08a4a3c55cb9d423acc10e8e92a8a3572ca2882711bb9572e13b82731b7d506e75f941b28a156ee2fd83e2ab631bdc2ac87430e414a5e2a184930af546be8d7919e88e34a5c238533381ba4ccc0de85250a5211ec27681aaab5b172c30b51b58cfa46d295fc749257d5676ace872d116622dc40887a30a2e0692acec51d0a2a40140d25597801a002416785a50419563e1fb83aaaadf09fca815549826a3632845c3572116432286ac35502a605ec86a55458cbe20d23c8c4f70f21483690683009777151c2bc47a1903a40245dd43ed8f420fb441184cd08e5544e2a2857aa54f1234920884d254d4cce0de9332a60b0d9c982514f89ea453a61dc4fd18754ca627b9328aa03142c972425783aa095aa2fc54d28bd50b6253942ca7fb122c9fe44038916100a858c4f72161201e2418806893f00b424f52bf86ce4c1433d92a90e021a4c326914a91031514440473da57e1cf2a7dc4250c6553be17886d58d461b527dac1531f694a9e063848d299e15f4288850d099a06849539512a9d71254a2b54cf891a15ec920884ca99b1a2c22f535186424d42a65c36d1fdd482e84783790a3a482c3f454a98bb61b52a3ec6ed28c30c8488b541b84ea36829e6c84d0af54f262e8936f807e07fa9adc207048d4cde9c295cb03fd382637687109b0f361c07f8e08a65b1bf49e45321895a12ac167531d8662532a982c7492659490640e9009018e068c0d084d124814bde2e78690913b13f444e52f3866a3f8a978d4a705594af619a861525594a3e307928ea57700eca8052ad8a164f340b9529b8d120aa2949d2c904914a3e30585b4a4d30c9c1aa837ca4c302fca33524b89524c82923c65508c1483698e82fca3f329148fbc48d181d479e7c58f0904d23c928e6c495091229228e2c4ab0da51086210922ea3870764a6751bb949e247c52551b581be427a8bfc65b0e49454e35d92e09fab3f5438847fb8f1a1fea8a7c54109654126102947c830341240c0513f8656454a89ed2ef0ea9437615982b5142d427e211847c950b129c2b784230cea2a127efc56f22fd3f2624680c71ec32074804851d0a323f221dec3bd09893b3e21194389d1b15bc21186751f761934322891c9ce3114423c4e5181ca53ba434c7f710d12eee0638bbb09a211ca6bec42325cd19fe1b6867e992f15bc33a891c973b12342a18577109a402440e8888950b5184ab74955884619d42b783d9251e247432683b31f7524762da8fe7227d222620b8563818e3f2220dc0bf24d10fb63d0900910462134a0d43eb8c2a40421f3c3d90dd10c5e305840c81b3157c54240d389124ab4a2d408981a60224a3483e707d62fb41f684ff01b230ac35d92e1011251a40698c2b07ce2fb44478fdd23422b0a06cc08901a651a41f383eb17da26844d283ed09fe0f9418b855f0a0a488c0a983230836051c08c891d022e029c619802306b603642b18c248837488c08c80a71cd90fae1f684ff0232023420d83e707da13fc069856b1556054c1918889158212842a086bb07d522260698089022e0c5c1f38aab0646054c47e8119015a029c65283ed09fe0f942829223123a008c56380d906b62afc2b1c3cd1739106e0bd8547239e15e21f3c0d3062e0224a3483e7158605ec48f8c2b0a9a12840a983ed211a46d46198b7d06b6046497f8e8d011a04acaea43e782320c5c044865107da13fc2af808d07ce151c21a85791f7a04ac42886ab1ec205b21f3c089015a029c0698317194a247c1f684ff0ad62b0447e8153094215041f3813f0046045c06c8abf079a39c4a2d43e781a60c5c48f8089158215040a9865107da157c2b592ff1512181c20d83e6886b151c8e1856287db0fb40448317194a10d42858955192e4e4408b861512ba0464a0983b50766113c44484df09ca0f6c1ee80852545325e2858339238a3f84276815708160ed40a64955886a142c18b8089194a19441f6946901a6437484f89551342325a4aac50b062e02242af84fd0a8e15e47de88510d56212437286e1063e17fc9068fe08e3b0cd49304435811251a40698317182613f4a348c1315764c8c8df8c1687db141418b891f01120fb41d8840b09da502cacb43ed862e034c04483ed28d2304c60b84fd23750fb665283ed123a502c4c743ed886a32943288505123e157c19c83ed0762119683d8fe087db1d044c7871d25750226069831708ca255418b916d08ca022406983ed17da394456149d789c6) (q (ReplayFast.packedGroup 6 0x5a3c44d8d56ad1f30848f1835516895a3680884c8a3c72b746108159065e21f49028859056a1fc452f91e306f13fd67fa95549ec73d8c84ad09503725a1e8a88b44a12b313c27e909510f93d8e384818322262d12405c5552d0e41b40958add0aa6202c7b18c2119f71d4c67d4f638aaa5a1c7438add20da3d8c5a2968b8372402ab44c4ff25c13d8e2a9812b0e12060c0bd81c302ce064c52f878f212e40243f48f63033a03f41bf56878d561adc8c98bfaad0b052483656838a0e4cac9734cc7838a0ccc663541180865042b40c1c902b24a0ab3fd25509e106960a9835b034959f61e6848b08e5537620b94dcacf715042a28c028a1b13f4244850d28ce2074411884d116a15dc287872c8a1b13f428c850d2685435e1a990d6acf34ab451c521b89f21ad490d53938aa64e4aaadc54701260acca1a495f8d6a257a3cac7950f32205c455871108661464aad567787861474abe53ad831214f25dbc34325091cf69d6873c8f0702544448783176d59d60bd9398ace7004c05a5671829e4452b37c48b24f555c62a880952ae159b62ae853ca2eb45d45b34613a012184ab35c18902b206d40d6566982b20dac94154d382f60d640ca94d30f1d4d9627f86b526c9599e095808d0869477e15891deaccb0d1c1a6818b28c54816902887ca86b50d42bd50f1817e03d487881b2a25705ec04a84872255598e444878eacc30e8c795565f90924d5ab27c1592c9d54d62ed9534ab1f16f4ac7565d83121c0c1b7834cac5317a43109628a35f105c8d7846eacb7156c1d8845aacb30dc4076873f0a6e14ec24084ed03654dde2a59376acaf4c847d086a70a795956124824703da0814870536b80fe02d2729d36b1ca559460ec81d706a156ce2a493a4a71f05640d541a5a7fa0692729ce5316494dae35b86bb16a101ae3ff876d00d5394e35a8b209b2756cc29e426b9c82394c1358d929e833d043ed516983aa075c15449d782ae275a7a0c6b526d53a7678e81011aa9211e74e938f108e3be274ecea31d7e09a474e4187830e06aa757cf910dbe3e1a71ad1691c690b567a082d505be3aba7a0ceb105b23d028b4d1691eb153fe011905329fd42c624883a321614d2e325934aaabf19bc9734a6786424242532c1b5229129560dc963a949708f4a534a3d82d605942784a0f8b8609dca3c47278dee1564ad887230e4e1b0490b955e8fb71f6c52589fd2632299a4fed651147a27f452a8a650fb6292c2ac8a0e94cb1f6c5259655141d295652a8a64acab1f6c52589fd2b4159463ed8a4b13fa298e1999312941f298c67c9361141d571e1af9436a52705140f6929293fb1f6c52595c70fb6292c67c8a0f09fa27f4991874914cd571e3a98a62a73b0e1c72d5117813218e46ee50df8ea64e5a839c753273929863038489212529563688a2a8fb759544fe8a6310fa1f6c5338a21ab8e216246fc1892ca11f6e3ed88df2caa298c27e8579109a40244fe86572282283a46fd65514c6151c4fe48dd89fa437a46dd0cf21911f6e53287db14ce2366376885f864e445a3edd657141e29944fe965506de056494180bf14c621f44288849109a207427e872911be236446e88db064e4bbc07380ed09b613ac36d8a612aaa44fc37386b30d5a28f4a4d83a50fb629541e6848928ce1804239841d10be41ca3edc1450bfe4bcc2078a21041a010c3ed5657acaa0dcc0cd81c9030559561939111141e42444fe565382f60f0a8f5c1b902b21d1c8f591b6aca30dac7e2564f837214240ba564d86ae3962b25c36b06954c2e985873eac93138c25685310366116c230803d074932de3a685590ca632dab23d0970785591687a887cac8719342da40d389f60f340695641815202c40115139872a44e2876ce7721da399aa86d50d0996440c22b8503256931fe25484ab0a6214cc63f563f8b9e0f1a834c61b20d158f621b83f3075558ee284914cac7311a4b15563788d21262b1ac4dd2c5d54462e79510ac6717ccb1756318caa117ab17d055041a0174278500f86be4eca0f2d00f03c93d266098e338916309216bc2d71c563b0c16d8eae85af0b5c71982d91c750b5e17182d71e9158b634f86a5060500ce2e382e30066078aa56c02d295a01b2b15c07b04a2032c3bf87c08f871ee43e19629840600141295627a82e102a984c67922964c22217c1c1085e46f2b12c5cf0c2d587e0e191b6a72b142c82e840a8e8b0d949ca436986d21d12ad0c1c5236d222640e900902f62222abfc201055903560ad81b501aa06aa9c1c50b0ab60ec4842923f0816050482e80a724f904de08d81369dc708541138ee2809b013403752f59d8a38f416b8f4aa5a335dc1fb8f78a4930bcc7d0507b8b9a1b3a661c35f0711119627c92f4885f587c0e095a1085e0cdc968816c885f07042328cc3085e056c0ab95869fc315042a1854715ad10be0e0842f01560462217c42f0c9e41ec0e08fe10666045c348840d053640bc143507b8c1e10be0e0850b02de587cad09383085e0f6c205442f83823f8419981fd20f60a1c32981c11fc20ccc0fe907b050e330c232850b02de587c0a68121024656849c18019095a55fc095831f0aea15843689625071a0d4c323944f081a10bc2da84e50bfe14f488586eb0da213f49ba91f5180a492460556258d16103283dc1c11fc20cccb0d81fd05024fb2232d61f0382) (ReplayFast.packedGroup 6 0x156c0bd866b13820d8c1e193ef04aa2592b2fd6bd10a221241cd965f139e5aec35586b71b3225f2b5ec909258a21f44e856bba58a2744b5cc4fd0dc9597e48492c513a213f45dd965f10a15ade96289d109fa04ac4af56b589fa257a962c90919f224bc0bd92c5198e448c4ea52c58e125acc2d7859f0d9a273c35a8011004225f40a692c48cd727543359250ad6715546625675939e537e3558d998a0a36620a7c9d10a8e053c2778159125e05ec21889d12cea5acc4269009033e3eac33594df13355ace2bd89d0aceb326c6534c93a12e59d2335c35b13a9100627d84008cd314a464945918cd2164433556ab83b63a82b4fc55d21ed591eb23884ea0af193c82b50438c32410aa77c5db29dd599e14b838aa3bb186c9874f9d82924212402c2f51f3a0a121fec3cd0746105c1fe880508dd47261999171829245c2843d1d923913d7e69e821b1d292f8e0de91fa97bf0c9c0864bdb86ae3ec25ebcbbd02252f462ac85829793070c4f843b5882210341da905c976303b43164b158e9a37ba109c2131e292c361958e58954f14e422d4a33837e4fe24b6c36b1ebd16063a3858082272a9c58a811303bb33e40864113822628cc586908717be3ea442c87f103ba2f8c1ab9599142e213486790c70a3220745538b1502b225bc4b6836b250602fc0768fb117ae2ec4a33949b17920e940a292f283bb2c348438bdf022628cc7d4885110922a9c58a815909ea25bc4b6818906de06cc0ee90dd0cf6532c26d915317622c3ea4d8335074a05140b941dd864e2c3484381dd17bd2a9e5538b0d210e2f7c5878fa897575a7c94b4b0da10e2f7c0898a3317b62a9c5868bc912da2eac095814702823f5c5e883b10ab647744279097031e023493e9394a3bb421c43e8bde9faf025494b8fd7031d2eae8438bdf022628cc5538bdb161a2f248428bd10172124c04a8dd8961b044c519908717be53ac42c87f110a221244278815210e2f7c27d8505022628cc5538bab162a05645868a1719f204348ee833517623ec4aaa83530d56444c941816701da13248828bd7074255c45e851dd97562c5467c81590a0a05cc086811314662a9c42c87f1109e425c095814917620c841bf818f01fe358a6ccc14909912eae5538b0fa10e213480486571b320432089caa72d562c540a9908717be2eac5e484fb161e04348ee8bbb24c6214405f88492396285c19b816d2cce044a5d5d6ab162a2c3c086908717be5acc5d8936117562f8ab59cb0f021a421c5ef896d154e5acc5ed9383085d5aceb558b15210e340c5ef56ab961e450c08651dd83822c3c0865087a10e070c8ee5087954e421c0dc8b152d56454408656b1864e1b9ab57c5092d5b06e482356ab838a4776b1d810d161e421e5538509208e2f448ee8a329b332f7c98c936117c52eae1b181c106660e3a587c37317562f7c0e1880b161d261628481c313092f0e7dc928297572eac0da959116292eae1b98089161f47ec58a4b0d90a221248e5431b82a64c1c18d49fd9756437c4fe4783890e1e0a4fecbab2d5a5aac8439225178602e428491ad201616142928529161a04344fe88830fd2425c3f390cf24a21cb45e8851d273127f64fe937714652c361a994392452281c5868b0f012a121c6cc56ad97564e5cb55874722262c5ab55c10d2b6e15640c15087a22629c25e5d3770fb52f0e91291bc8357056406d81aa975714245d5898517952eaeb1d810d0a1246cc5e481831616411c5e18bab178b0d4c8434bab8a9e50cc9bb90a717562f143559684ac771d4cb1d56a981da4f3a46dce0911b6227ab53c6b72785069606381a4a7fb4ff440885171769598e0bd966323055a9641d882f2b194e16a079384ad4707540e98242ab7740dcadd56a1815a58fab4fcfd727315a760bd9691a3fe5a443ce52498d464922b4dc5270c65430e86182aaab1f00b4ac756998cda18cab4bcee504523b52b4ac1c1071d5a4e0ce884d099e15dab48d0972731201e1d18806950b156c542568f8b4a185ab43c0672163152485855d1a84e50c438f548b838658ea895c551225550262ae86f728114a463b48068a0d700f483550958b9e4ad2830c02900dd410e2f484690196199c42e87809ec700f4830929080d7012401685c107e658f407d806a9c7f141487b4d578446355a6c8c59d1f41363e72a82691cb5355e2f283f70b82522c4384cb38ab6504209ed043006a12c409e4bfb823632ca5e9c3091c992e563b2903110e1297e3fd889b9136396a4e5c9cb1b2209946c749cb84e2099c71f489b9b2a099c72a48318b5619723fdc263017104f63fd813c81a32b7406896869017070c04440d195ba034452f889b189e21f442c87f110163144418954e91230e9444848318566237c5e940d19136313c43e88590fe2213c84b854702b227344e581b501a22fec6ab8b95065e20c41bc40d1836a226c627887d109e3f740ac89cd1396434c8d083531896514c0684d5782b206d486c871d25fe04ac09f8193004605e406a489b901647cc628480b95ba202c84a8bfa90171c246ab83731016313c3aa889b2ba22e52405c32710163d8a6abcd572d1e2fea405c6ab0d6a202c625568f8e120dcc8a88b450372313c610857511361d545ca8335064e3d6a8f1c32726b24d5a84ac6b706563d8a6abc32b0d6e425244dcc2115ba478c5a2817b0a8e))) (q (ReplayFast.packedGroup 6 0x22ee246848511a90e4e1c9858a88e74aac4284393872611cc2b981590a0a54ea1e9c55d0cd50e4e1e983930a421bac335885f133e4c7c4d543d387261484375866b08e627acafc909c872723c429f8473031215d40a783930ac210c41e988bb1186236448a48c389ba230c46c89da918721f442790b5031224841b5959b23fa230c0d949218d6a2d9a45dc14f031211cc29f83930aea158421883d3133e26ac220c6ed263d0e4e4788189029e0e7c2548ce10726265c4cf836b1f8a47f4086850b11a2583c4c94393873e12a467088f10a7e11cc0a78393088243cc4834441829e121425484dd09b615cc1ce832706ae0dac88a8a3d1eb90e4e1cf84a919c21c2427e8393117627744e68919082e1214a83884d109e214440e881510920c9caaa86e70d5e142c63389bf088611045fc80990c790f4e2d7859f0d9a15d43aa89b3117627744f595f91232056474783d3036a23b2478c4730ae64992461c0bf118511ce8df87030a4214fc27e839b0af22144424847311e223fc48a95fb2aaa537c47d48f18e06148429f84fd0af211cc4288849237e0044010801d002e23fc48a95bf0ebd11ce47887030a4214fc27e857910b21fc48df814f124224ac2428472925724ac4cb8c7d133d24ae193965f14ca24aca6187db18fa2352495c96718fa258a490d1bf06de06240a789ab02b229940d980bf2cbe230a239c7030a4214fc27e8579109a20742ba91bf08621584239884f102a053c4908a6511a25374b2f810c92431c0c29085750862158429f84fd0af22144424884f216a425c1cd95552cee1aac264812b1fae597c53288c688e71c0c290855b06de062426d84dd0a06441c0d9865f017e11ca478c7030a4214fc27e857910a221248df88f1135605644af935702560c7c97784db02e523c63818521237e14fc27e857910a221241b78189029e056453281b3017e597cadf88c392de239c246955a88e7053c65393b708e60f344da458b9186253c2c591bf128d162e0a7858b127e23c4461894f0e0613f42a2857710a22124490930512512486afd892307360c9caaa93570d5632d2478c489193624aa461c58b127e24848e789470dda230c4968c7d263e24da461c14f0b1624841af893f239e251c27e950710a22124afd89230666230c47851cf804200442d7859f0e9e4e8c98983370666059c0fe8923059e4bd2490c93f125211ae193835708d5230e376858b127e13f40a7801d002e1214a839455109e197c85a939328ca248446180ef279d32d66cc89368b17162c4a38cb502f223c437e8559029e32948d6874d276a24b44958723124218d48e7458b8e125acc2c58929064e24dc478920f2ad2253a2c5d25d0b1624dc1cd8ccb0e2616bc2cf87090d9e481e17c932e8b17162c41ac557244e25f22c5c8f1029e24b42c59207106a1ad492ec751128d162e2c592079256437e0e290de8b17120c1e6865f082e15343a9858b026a298c491458ba4ba481c2c556b7859e45ba65ac56d073e12a42ac8cb49a7308cc1168d38925f13ec5fc881d125d51562a1841728a94f3e12a82ab06a6494445b90f52c0948e642c8789020d43c637690c48ddf5a049e743d389ea12342bd88590fe2213c85a8fdd109a207425992390e1e10cc01a851d0a321bc437785c1192243c4a33846f07a644e2b49c36d0e0615c41cf84a92b3614f2b3ac0af0cb64efa3d0c4b11c710fb62a3817b091a031c1f687a12d25597e381852106de566ab18d12b11c557e64ee86b513d5557611f9536a9a70c9c1be49b78d6a26daa58c5552ab94b1620b89c69feb3fd41bf52ab90925552695cd2b13b149960ac953aa413031c47651cf882e120c2a883c301324aaa4bec39b00220e7c00e897c9bd33c2c79382691f19379e057963098fb156c66249d58a0a157426249d38caa596a4e8c5092a75273e431899e93831c4c6868cca936f1c3c85a920892fb155c22d897d08b9266e1cd8fcd18fa379a4bec6550165259604991ce92a713d4932492f909a541a484c98b130e448c49142d585aa57e246bc36520b1118e66084628cd71bf4290414f8cd6273c4b289d3029e2744a5881c311ae2424284839b002200743a691ad1bde26dc4e080b51bd119ae4b289d3029e2744484895313aa19ac4cd92c5125e0d641cd8713123e04ac586897c92cb053c4e894b10386235c48492c5125e254c4ea866b13360e6c1cf8553224a534c159809512ca27042ab865508b552c648492c5125e254c4ea814f13a21424335899b23fe1e9445c90c92366274a962c14f13a215b428481592a76254e0a789d123d619ac4cd890922a224ba0a7c66b1336242443e8851109213f41cd814f13a657ec4be83272aaa4d5cb3a414f8cd6266c484887d109a402437e814f2cbe14862b981892495053e335899b121221f44288849109e3f7427e85750a42157c2ae89c1139e053c8d0897d29620c9caaa86e709625adc19a89530c0e4b12b5bc39b1e9d52c6484887d109e3f742ae89cf0aea157c4e0814f0a424ca4962c9b70a164b14a58565f8cae24ba962c5af0b4e46fc36e466b8cd6274c9e089d519f21d44497936113a119ae1cd92c513a2159427e96bd109a213c4288fdd1092597c18f866b139e128435a96b7229e33e449781530dc220ec2ff83e9255a26da335d6bd109e425c42690cf12121c2467c8cc5125e) (q (ReplayFast.packedGroup 6 0x561a48cc4f9273d24562ad9336921b054ca9949098aea528a481c0af238123fe27c915291f715649da48e78aaa549a471c55d2a9923462499614919302542a79097216a4e640c7851d0256426244ac17b2b79222e11f95dc8fbb172444a81ca8ebf00fc17a81f6877b00f41e4845727ca058a116c5c31f3d08862ad83bc843f087c1108ea7043a3b2a110c21704223cc210fcef51db608a474b42198432087c3ee82330462352a10fc2191a8e3b5411a8ee48433086410f821b043a359210fc2191aa6088c78a42198432088410f8d5a842708b410995cb04320884754422d8ebe5a5c112822d1db91d7e7498e9104663a62109c211042e084a39ec5c328fd1cc624394dc8cd337146d282731bd9169e82d8a0e8acf2d3c35a8b54888f4514277910687df1d049a643938d0659620a7c3710d0603b439e96590e624c2a05bc68302b20dc40769659036613ac92740918dee1d0439d401d8a9a02440998190802f0cd41204011872602dc1f78011003a21f44269009002e195c4d540178726054c1f7801d0726053c008801687db0abc9024017a2a2005a0cfc33502e5005e0bd887d109a40240cf83532c2e02fc428884909fa4d84afd89b312ee4bbc277867b0ace169c00b8c9b13260ab41e6820d102212844e7401d87260fbc008801d22a2269200ec14f072602dc1f78011033616bc00e859f002e5acc366880b01de45444d5899f11a21ad40638e25090e25f44cb401187260fbc05b814f088e4c643348011038205ec1f684fd0ebe4c8c4f5475f82f607041f6953f0336242443e884f212e0e6c26391870dda46a444589dc87db54fc2b389df13c626042a986ed1a0a1adc4ec9089196231f444f92c50fc9004605b86692632111c1f783930336053c00e801701de00444ef88e31302031c3af401190fa213447d801111ce462c464401182f621f4426854709fa031c1f68b9d299e3f2432f83530022131c8c389c918fa276a008d53f002200744bd82ab04aa31f4059942b12fe362247dc9eb131623b47e491868cd34c64223839307de05ec05b814f02a622ec33493612412585a45dc3330e45222e2828fce906b1aac35a8d990fb51d7e16886b72a7e3872334c9df2246278a2c3c1e72591111e2d780b70b3e111c367839b0d9a481c3894447a1be0e6c665839307de05ec05b85af0042071422389db224627741b18587198e5ada223c3ef029e0e4c05b8567094213e422383cd0cd2054c41d8811105e1e7c8d091ff130e331c4f546698d6a0714741444789f205ec4de8b5b12f2331c89189be87df111c334814f072602dc1f78911120e24540088021003a005cb5988350ebe054c40d90df1205206e27c84a10ace0f34b5247238382330a1f7c447016e245433489070a9e053c2428835103613f4a83884f1fba15d40088021003a005c445875f0e464dec0e083ee9117245441a84fd2a0e213c85a8cc50a4e14a4a68935f11ed20d61cd86ab0d6e1ad447d8d99121919a605b8447122a19a44888545029e0044010801d002e31f43af86b50e46326c481848906be519440dc31f26cd1c8e05b8915002e007401080110ebe1ad44888393029e22fca0f80c7091a21347b0909c8cd320d4223c44711fd118e1599124888f111c05b8393122a244423189192ada22cc193866888c70e4c05b84471222118c47b83270cd21e7c7d581792d2519a648a884926ae5acc4864463922a15b41cf84a911b22464381815306aa0c9c890908f120e05e42ab853c888f02dc1c988ff0302245205bc0b712ce24b437e8393088e1d3c334846312d519a61c9892d12ce02dc22393c10cd24d844b946698e9e1bf4231c6530cd24d7a223c9a5237e4d844d940b792ce24b41c9819b029e007400b8263088e03bc05b84630e4658c44e3472392be05ec27e854711763aaa05bc0b711fe4cb448340b7888e098c008801d086202dc47f874f117e031c04b8d8a888f111c47f93c11255111e6528447138e265c9e093611399111e64d8447090a120c4dd4447813205ec1cd84470e9e26944c984fd1a6e222c4cf812b13a9111e04c8263198205ec652839b12de111c2ae8c3b0e46206c69581c11b2d206eb2395068e4702644dd8c911371111e04c8551082e1bf43918635088e206c3cc83c292df05ec4d2899309fa34dc445899f0aba32aa4b3c92d0e12053c2ac874d194a46b465b8bd71982259c91388ff132e264c04c84831335259e1c9819b125a053c00e801701de259c3a888fe92cf32dc660870917ae32943a6895f12ce031c6c549678ea22342496cbbd1259257e0498cc8925b0e4c8df892d26c213f48518918925b278c488865706b21e7480487a5212e1f9c45c8fb10e5e260432f8ca5122205ec1b98011003a169c00b89c7078625ac32982552bee4efc10680b50552043c044492b92224d8448c458b8d6a455a290c71305f2332a1c9c58b0ae6056429089d10b16444c1c9852113c6162c67c89a502b2053c1cf84a9036a2444471892b13be33844e38487012a0dac46f928312d602fc15981090f0e1fb4441492b8726162c67c89a50a4223644f145218b1633e41c9836f0e062994909852111c62694488965f12d645044ef832729861fa43f59097216a2124b3b9357138e156c4ec43938b1633e41c94921863e480a478c2e910ed235687b82fb0989230e17782f10995) (ReplayFast.packedGroup 6 0xb24360962d0d5138968b787209c47371c3494e1d83ae371a705cdc70d1d38067588efb04ca3c426fbc55d0df21afc390447b873a11ec0084dc78cfa00446424db38ca64fb2637c01b18dd345e7928de104ce3c22687cd0f043a086c68b4d0f9a1e08d46d94d119a2236b41118dc69be7099c6f14ded8032003405d4de5894e59b26e4c2271e71371630b8694829b003c00f814c9b8704d48d08fdb2841057e1d2815e9b8340c49524db9884619d26dbc55d23de4e14b4f4db58aba132a6d8d38521ed36262a38d889b4f46ac3c74da5a6f2185a6d1c5fb26f2084a6cfc019001a02ca6cec55d24b1365e79e82771b95351e6a38dc09b134d4c0ca4d87801650ba6c2d36114e5360e2ed92f89aff08ec89b4d5da7b235fa6a9c1db1601353604994509a97041407c8d869a8f37941398da29a6f36ac13982711be534ae2cc926e9a3f0bdca1846818d021b6ca654d1b8dfe1a7c39f4cd78032510a666c34727520d32664c6fd198f157c8bf4cc189fa4b820fec59d03f932fe0ad8fe2996b1bf48704cb185921aa2655ccab045608c47544cab9e2a089c7594ca786464842652c09323bd32562a395bd2b86556c0bc8c9499372144424884f1fba13ec946914e992b02fc91a4ba1a4722e82648c615137131fe381835097bf3e8c840447789c211da587c55d2aa10d2667c810d06d613bc94184db0312053c00887032ca22f7c27e941f10a2216442487f12bf61b9caaa837f0bfe437458786ab06d613bc94186d909b60d244cb965d1f420a4c63ed3db09912f7e67c8bde98e7154c9264c679fb64ca24cbc36f132d2fee17894fc97f3170401883aa97e72fcc07e81051a352fce69480fb1bed1ec603487b125492f062df822f1f3d2eb61118b5a973b157c2304b5b804e554a584c55b1fbd296e025887107f200a484147d584d203e44b587d50575294e2a3961d031d283e365910293d70c8caa049dd83aa075c15349dba9aa54b24ecc4fd0d6e4d64970474b8e9656824e6d0f90d1e272e2e785cd21ed271e0dc91b6937b29bc0dc8a92933714145f941ad82b206e40d6497b85423bc243fc2852716044a209c5d7082519660f58285050e196405a487984463c7a414c2b51401209e8d5882e904b0dac45741e58b86079431f480f860a1c5c57c480195520d6c538477d81ea40ca3bdc4a709be135420883c08c27099c03c861285b71efc3e982da8c271f441264595853e31fa2c9d03121f5147e87d821b2095135e11f961089a7137c26a8410842f16fc10b85e50c11126e1fb897a87ff0dac1a8439981fe0aea1a4c6b5175909be1b7875484db012407c806c823b135426b40f787560d2424c404f8d161a2413189c7137a013c6e48f3b1e66382c03b80f708d20474797941b20223574107823b0092272c76f411d8d121a2c4e389bd009e0e84a668dc91e6610e47058f3b08d203dc08a8d5d14b60fcc7f68a52809f26f478e89bd0d16271c70389bd0d121a2c79182631336013c6d682911b6a09b46cf85d1047640440fd8d111b860094029c0fb1051013e23486190bfe0d4c137843d00ee03dc029877d0ef61e044e68861100220b442e88b11166126c24c880f0cce164440485650b1a164c2ca85e70c7615143768399102220f4027811d0eb200c401383fe873333341488cd680a703dc03b843d08d2032c06680010092014c0278c73073221e443f87711056027424d880f1776184c42643998ad610f430c86670b221634269880f104a209c1cc877110c2027431d855302f64944376851e901f126c27d849889a715ac269880f0f4a22dc94a49cd8c321dec3c0886110ba199c2c8858d24a218ea4cdc4690c3217a44ea866710f6404c4e680f71335273610782632836174480881fb1a22370c0128972937b1a2c4e38263137a0a444e68ddd283637646c286891bbe03f42e8861913b2083c80881fb004a276c10d8d1293b7343c6d88829886e20a24ecc4691b5e27562f48b9b13a31d7433349cd937a1a2c4e3826304ea506c2e882910d161a244e681fb041e274401380ff13b601244ea8f9b1dee27645cd49db9c02389c02590fb13b31ec403449d59f12012403b80ff08d2032c3be876912ed27466b68d831a9a347c07e8077139f014423489cb93962e6a4e6c11505221a2c3448043299a35c44e6821b1dd927360218f7d01fe27247cc8ef31c4643ec025807708d2272e3db877f019527261f98439143e185452949bd8d121a2c4e38263055226f42f985d104762c240fd49c7852e26fe4df89c71bba09a46db49c7937e09d41338f04937f3c846df826f1df126f64de827104ea099c74f49bd937a369c1328db8937b09a41398d9c9377034461049b98a1642da16fce35225a38ac16f8e3a936b30541d18c2c86830d0465f49ab804e0404036499b80a2266a414c97307e6404c4149636933701dc821426b939609aa4cbc1891781264e2a284fd26fa4a1a4c5d0d1250d261e35a958c930313bcb1a467f8e0619fa4bfc36f1f7125f626892be92f700b4b044979805a584a48cc54b12311f7601b87dc92ef009ca4b47318a9e1cc2380c7012d3125ce2e0963c92df09c4aea49538a86254a4b5c26920d10b6e16d8bfa885310a4aaf49678d3e41ea4afc5472c45060e384818290db0a0c436408b811655ca268cc95002101ce2688072925b156c736492b9936)))) (q (q (ReplayFast.packedGroup 6 0x31765d587da987f317483981c518b930f661f90b3187943462a988950d6e5802851c5370a724d7a62ec431018a2b9c9968c5599f22d3c0bd8c5d19f231545a74e779eaa09cc7584de785623c9a62ad3192246317a629c509038a411a61bcf27070a3c625facb3723962bfa5edc093056646c25cfc5270a6e1172590c29b022924de1c38e76818b0da40628b2115822e7c3ed959114fa05641b58189036603b456f848d2bda21643f8832711062bac8df8ae913b2530c5598aa3293624da5cfd1fd167f564453e4b2199f229f4499d361167d240e19a8248818b03144818932933f0cd40f68240926715d41b48b21133e2f6ca4d89330312444c8fe836b2d021f6c05f80ed002224dc5cf87030d024bbc33d965109b613ac36c8c4b1892556c6438495091a16d45fa8c36973f24dc07680bf173e379caad848d18aa422c6294de79bce044a5cfc2b505662e7c49b8de791b22f7249bc0ed00220dac6f393ff074924ce499893716a213f4193887d109a21448678849219255543738b530d5617fc340867b1a161a44624c6452c852f6e1b4899f164215d41b18189222647f41b596810fb603b40088bdb25de312462589970566024c9c38d9f1b7d312e1a4811298931b6438196510cf61a0432a94f5190e57f42da8bfd8c221a425edc54717fa12342bd885117b6212463095391895267e59085470aea26744cf8b2f126206240ac911323fa0dac27e949b104a5a043ed8579028a02fc076884d109e308c40e9097091a428ca1a8de7021a56f4158851b16f649ec62450a3811a024c086865529c9379e32a8bcd81625392590c5750abe1bf432891bf179a2c84a4d8fbd0d56379c0c4911323fa0dac46f834b2d021f6c1a6900320ce0a4c12090dd0c063b5ca1d830d1e21379e5a983571bcd2c8659091fd0fb6428cb2287eea147300c44188d698070accaa74b2196420d5c5a94bcda37e19442a38575165e30bc88991fd06d6237c27e96810fb604342bc80bf01da024c426884f1846207484b848d2bd250d432f82b116f655648518c10973f2e7c5e6811297fb2ff462a947d18a52f6e42c87f1109a433c8648bdb1805428e93d909d8a3656f2847c32b06fd41ee5a988dd16a1379e44e8c4b89fa5552624d2f318212c868698b20980b51f45a84903818a44240bd854706d2054c481887d2c2e213c05f90972b72308c06387db126b43fc08a493197d627646164903a6c230ba359c6510abe0364b50845a8d5b379c81789028c6f072474240c5818a0da2240c65f29e905fe2408010818b33e4062817f26322d4a1b1cb5113b22c820bfc15306be05fc19994650fb64c64b0b80bf018e18b462a417fa65a4c6460289d918c105f61b19694818b33e48c284fd265a2d446538b2111ba0ccca4d835328ca21f442690cf250e197c3ed884f216a425c40e88dd06a613f44288ca716421bb449889350a8e312458895bd0126422438885170a3605f40bf818f0d561acc35686350c6e04ac1828c4b15fe07b4aac8b37092a03145a3862d259a3762062c5650cc6519c1e68843018a20443b0830f0052358a625c2b106523c42624c2550caa53d41558c49277e57dc02c80a92901312605890fc988f400c1434c1b815e4efa5fac3b308152f3632a95f6967f4c645754ad784aa59724e2c0ed0555270e9ce8f2691af237c5ee44778126063a1b4c47718360da462588d7188e4d8467c8b3e86d30da459f907b2632306a23bc8d7188e270c56b436995ae235c4e283690ac21d2423b49c591ae311c4e18c1a91af235c3a388d717ea271462488d9189511de381847691af2f3459f89c70a5206b446b8c1b211e0dc4625508f938a423a46bcbcd11ae2cfa5e6c9c5189241ec60d81c50ea62b5c8db817b0a4e4c145e64bf58ea6306a5e6d12318952e4633e968290434ff441049c58ea2306c83d91f3167d11de0c4857306de43bc23b8fbe938715d462389c5138613f443e8327109a214442c90cf10921fc4aaa86ab21462fd48688c49213a43243ed837f1896530c15a8d0b179a2e4434090dfa0ae57da868cbf510fa21643f886fd064e27144e1837911060d4c1f78c4aa14741ec59f8c47031221f442c87f1064e428c86989d906fe1f6c1a98c4905663f145e650a395ae311c869907b167e0d4cb35509d988e427484c8c4aa13b41ec5328b3ea1330d5c46e508f91b2312283dd15115ad41a6ab592c31fa5416eadd85fb0db941362aa9226a06714240dc815902dd3f7e2ab8fde9fb715cc16793210d4e4eb27e7c2cf05ad3f2601d96109f73123ca2b4fab8cfa4fa21ffc6fd07fd3e7e008856f24953e6e294834e9f333b0c79282711bc13d862828f5d894e4f847454eb39d663aea79ec1c127a93cee34f86dc9e731674b474f3383820cdc0b64f2f90da0cc49b94f15843a281277bc3bd08193bd6004801301753bce02585e5277928168228a048bfb136426d85fc9dcb1bf41a74edf866e4c4a23dc39f08f53b6e6f98f269dab08ec75a4df39be63c2a75ac5f32bf9359e6e382a695372a6c75a8ead0462350a54dca9b1ace08946b04a9b84562a6a765c77f0f9d3ace78082651e393aae7228ea79caa099472d4e9f9e16555c7934e99873a0e7c23c80109d2f08fc3d34e939e22373c13a8f549d230b1c8264e8f873a0e7c95880109cdb19dc30586949c6b37dc2da4e278dfa) (q (ReplayFast.packedGroup 6 0xf8e33e8bfe87771a8c4cd41319f464bea096c1b9273a5accab48555025a464c0a486ab0d961b0c19393c50e2645444a58c850262530c1bc8325162e0d4c582825527460aaca0b9130826345443f487eb119221240689555210a13fc59e412d864e4e74ab481b9278a5acc1b9812d026226ec464888f103e454459386b72bf61b8c26684ff0bfe2cf44dc93b5169904c60dc8501266a4e749e282b30aa6129c8a88b2712962c5c32a937b266e13fcafd888d111e207484b90b522e656a428e86eb032a3ebc08180f524f62d32096d56903724e749e285532d661554280856d094e490c84786b70fd21fac84b90b518e623244249173086604ac096813101a21b8c28e86eb0de218d42dc871320da266c99a83bb210a56f40ca863f2a8e0e9ca8a952b0d46023404788731f5e0f8c9e78461004614e4023834b06a641c44a689490eb1488684280d096cb0d64a608e5916ca0de21bdc357064e48841bd53e99fce3214ad753e5a7660954163925d05554f660c5905327ba081415645fb8bf6359a4eac46913a94f3e0c684271239348607a8d20a21f19ec1b889dc961b0d641958b0d1f62443c5b2c12b0fd6133c836884916c94f168a888d914294ef65a184ff210a2cea9dcd15114254ede51d8a6714194ed6243956b01f235b24e0d1ef13814eb636c90a4a757022c1a653a9a4aa3f5a9d1c65504aa4ecc3d7828705de41b29cfc25529ae115cafb4c7fa70e31fa9cec1c320154e16381836d069508860a582209f5703b47d5537d8ca24dee73a965aa40f023408a4e75884e42141d8814127290f4e0c4870306de59441e98e749397481ca6144d18cf60db44ee86d90d021344381855b1892321c34889cb22954d3620b934ca49f052428284a703120564a4d93b304aa48e4412959b059248fc507905b1acd167e2cf85af249d4626070918907494d7e3a0940882ff0e741cf817e9fbf1bf47eb4faf9f5e414c7ef507b84aa41ea9acca671811430e6e390c2a6a7415443b43ef84aa0fba9a6c48324f54cdea3e8b3ca66b051c1104c7fa0a6008c12d8c7ea6670d1c9d5834ca65331cc3f48fb0a64342cc6044c01969e299c600509ba12e42d484d9398a6170ad45d14fd783120dac9854baba52e3f5c5d58b63109e04ac28e83a1216a579c3874b63812a2d8c94b531fa21619ca985d651115d4bc60a0814707494b1624292c527714b7e1dc84c8a2cf14a40bc9166835706d40d552c590a615ea961c14102513ece8f78fb29c870abc8778e42a57f07540eb82a4a313462411043fd89ee120c1fe503381aa40ca1bdcbd705660dea958c557248d49ae9358117255700449ee50338386056486c9333002240ca94ac67d0dad40ce011814520654a36294853b294149be32993bea4cb05140f882fca4bb035c9ee94a503e24d7260dc6551835319e04a8c66a49f371c1cf93350021313604c8a5c90cb12446264325864a21923c8c6ed0f21319e633818ea49b09540f88286a4971a249785243a1aa2c9a869cfa721a547460f38b8f23a20bf2898c1e726b90dee1ab8bd706f62f6c3f3851d22613f0e0c4836b1f8548e607696689f4f07540e98240896f3e9c25b50058ad247fc0a99004a46b2f8c5ac522786425932908c3cd09062074921520f8c2a1a5a904c7471bdd11262588448a40f43bc3f44d0b89b613bc0cf46838d82342a2dbc70306da1a04ae2825527fe0b241a68179032a02342db82850ce6079c1f7d60329e902461f786830121481626d91e0a4073dbc1ba8f5aa3c305140cf4845908a1d928efc55724390fbe38183ee87270dc41c9815d0022057a1c9c371072603b427781b0a39f38a473c84b11d0546c68d89106a3830dbc7df51b186de13bc941515786de06241a84e4b9c96397c1118d28a23b0a1c7e4828a87c700540ab83e2a0f70a1caa1828a8d0719e400846738d06004433950239e223c641868ed698bb04d49e241ad938e14a40d64c558e1230fe65b8bd6987b1d3488e4bf58caa1a42579caf3250d2e5e96f824896db0954a4d833521a52d1e1b18b9693270dbc37749338a1e56f2388c255021910be811871086c70d8c2178cf914f910be1b1931915d610bcb1d936115cd10be1b181c512662b9a1b1cc3f06d231541b18f3d0fb6124c04a8b6d19f21d3c2a884fd10fa213c428881510920d7c9ea931328960c7c0b58bf50dce4d9c2ff86ab216e1c7c5a3863523c10d8e5b68cf916a2315461f83690aa213f421787db012a124ca0f8363109e214442c833321de21243c48b1129b62d4c83d899306a6197c1c58255055602fca1a8107166e2bfc94991570d16322259bc235238d10be67c8b6d18aa2d4461f8369038210bc59b848f28b2213442890cf10922fd419b817d0712494c5a94b6d987e0da462a8b6d1e7a47025b6cc3f06d231540bd8c5d239e30fc1b48c5519f215440e0842f263230f42479457109a40248d88cc3063e0cdcad28b6d2125473e61f836918aa22ec8e0c7db19274a5c649884ea36347fc630480f901e0a1a62accf9187e0da462a87511e7a4f045a787db2d3a317a62acc5522ff0714b1d4c47988e3ef28abc1e72a3e178e2f18286a2a7056c0ba5145801259ca896c753038e4e8a892d0f708f130f661e8b36a1ff12446b650fd812a234287bc5370a720d2a877d0b5212e59da869c1e7258257aa13dc2b104f5) (ReplayFast.packedGroup 6 0xc9450b867b23c2136ca654bd992d211d4096837317c2237c1938755064a3d6c19a8ba492d325a41b581890e06594409683272cd2038491c801123fa056433d915d24ea532c9c286d9270e3e841448baf0226367c9d386b7069a2f64149826127e250a45e78611012a09148108de08513003433d94cb0db2136c340825529ea415c5fe93e9016a0a2411c817292d304b41939669017e48e40088be113c2302462c88df274e318c62f85530d6e4bc44b492e1111a223c40e90b5213656a4068966f210a310a4b4c553025a133427f8c43210a034484d881f2ad511d68fe812d08ea1fb65188ad714d51e1e6f880d1211e317a23ac47529361fb43c387eb109259a407380bf247200441b58159025a48d456b915d0e0625a45ea92ef02263f5c19384db26ae47845ec90dd2312467c5e75235a47200441b5857317c2278446f924f064e37c462f4475acd248e40ac812d064e1fac42487e9216a1f9c40e80bf06d6062491a915d0e064bbc9c29651058649d410792ed17aa2ebc08986b72b5244fc23a84330dc659bc266956b25154bb636c86810cf61fac42487e722b60044a7a905704020c6426786e7256f17fc348527586e60dac97784e109b6039c2b983392a7a226486e9022a46b1fac42487e9216a0dcc5f08c0918b2237c63187550d6e11d421993450dc5474604992ed031d460e2f482030eba1992866d45324e93fe6131826504ce391497e8d949fef1b7c78f4c4d8126313272cc0b90ab650b26f8d35718c530162ad9192971f079c1224b5182ce091a58acf4d1cce06a47074a67a20a40724a1c6510d2111d63f387e90fd6207485a88492b5211d4266913e91331a0433d83ee8e1b44ac1b4437b866a4742096d1510a12226409687090e9a2c5465b948b17ae0dec3868099141922668f9812c8c7b3e5c9408df088931d34866437b8e9a4334a0a412da2a23014888837b28d22d0c0e18899025a2d441ab83270a9a13e4096888310be39643f487eb0a3a425c42483c3032a1b945eb808d09624d749678e7886f70c9c6029111128e250c5338b25025a2d4444c8a1306f6095422482b516060cd489895f7190a079c32a864f15f202d45a1812b00fa56cc3558b8f0592415c6e3820705511126602889906f64444193826306ae04b45a884f9128a25047fc837d089217fc3f38b43219e1cbc32f8bf4811f0c9c1ab854d09f2220c42f8e590fce1fa43f5851d0dea1bcc099812f22b6433c84b88490e5e065437286e70bc2023c35c922f00e605549a04449812a0d5c2a684f91fee3fe41be86af0fce1fa48679097102a431c397851d0a3218f42249182a233081c6b34c0591b2226259ec4f90d6a12da495d11908c922668a8892b113255a491a8a6c92574544ab48c051132153453392b728d203440e186b517c62c9c4a58327161a526c48c93a50c720e8c0958b17167a540449552b7a2222852904c3271fed22668a88898a2e70cbc303959f06fd2266ab48898987f0c9c7fa4899913244445ac4899980a299c27c854d0d6a30fc59386b509f20c9c58695550c6a22643f8832529862c14afb8b16987f14240dc904701a2426c4479554980b454495b4a6794ce30fc602832b05a204b49d387db28d2070c8b683690aa22f8c72990b916a130fe5de8c3e9f631d345e84c3f987e30140968fb10a9a46848bc88330a3a22948b98a13130a2d627d8c7db130a2d4a61fc509025a05640dc91eb24260d4c61f91a110721fc47d84c3f98c205bc35b812b2651301661f8c050e1232dc1bd4c05825a30fc888832b274e301261fd209266e1c249b29451012630fa9b2c12d0e9a47948df8b52a66f4adc2a691a122f25144419851d012a2294068917323d62d0a95bc12d222255a45a9520986560b44096855724124e9c2848585162a06e47298b510dda2d9c44f88a51156433c42487f10e561b8ca61865f0bfe2fd45885209825a142495b854d234245e4419851d114a45cc58a85092d5a48245ac52b78a12411c90481b916a53d8695b8712825b4cdc888812d0dfa247c38485550ada1d349ce8cb717ae3d846f1809301324eda99bc12d0a022c5296ad2d511214cd683f834ca5271214a2a5243890e598a18dc35b0635199e2f4866699fb3a6467e51af8b324e22029c02d00a545ae08792cc9303138c4c05163844645aa444c4871111167e1ce859ea2af07148b150e98e06455a5e0c02b17812fe621f8bf899631c1465850e185e2543a4b9c02d12e525be2df896e95830d8c560508f8a0a4cd2821cfa72ca93f4629196488f2b153c3ca4c85866a4a4a5ffd3ff21c12d962b4959c969b01448214b0d8a9643a24ebc487235d26e627489d68e4f1d04393494d9d323f4244ac48326c921ce2a988948de30d5ca19463f8aaa1404147828701024bea096d00b273a1bc409681b9277104b6193863f16ca04b231fc6f1037204b42aa887323260524389835706f6253415a8b03066a4e7c31f9130929b06e437889432d6621cc2aa91930d961b0c35581490e260c9c642949b07423fdc1be84ff0fd22cec40a923f07623f445a19571169521ce378812d03724e744398a41161a284a439d1510de206e44398b249293548c82948738de204b40dc922728c2220c095851d0fd21fac836909710921aac9cc93bd2aa91bc646c812c8c7f37d4473412daad206e4096915116b1))) (q (ReplayFast.packedGroup 6 0x9e488f8b548b6f0344096827916020cbc1b98b2306724e9c5a78505064a2d542ae8289162636dc15796aa864b154c35b90b88513194c83d860284f3454409680d10fda454414480d1025a2d5c5aa855304f20c9c97784ef064a1a041b6867b0f0d09e6068812d04f228445ab828901a204b41938b550aa64bbc27785b716020c966858863064916de09680d116aa034409683270aa624ec1bf87e90fd6425c424935723962d3c59c9383168243bc2db8b12864b04ac5a7856727490a2613c828922a20c94096832701a22c8c5088b550aa64e9c9778b4f09d6136c340836d0d6e19ec2688b410f0e257459c84ff2bf64f0c4468639103a2c4c7e380bf01be4d345a4478796020fbc1578b12864b435409680d125de136c1938b2316aa4e9c5a7868106da1adc33d84d1168204b461f837f09fe1fa459c90ef2be60fbc589428981a204b49ac8b5684f34544412878701a204b41b980f1039209e40c18c6306da39a419a828921a909e609680d10f0e2d545ab92ef09de1b64340812d01a224fc49d832704f2530c1928b1321be2c0213cc36d064e0344096837301e207243f487eb10924d5c5a7814922e20cd4580889923962c4c59c90ef04f11e1e3c3812d106a46fc9ac48358f0e209609680d10fdb46fc5ab47c58bfe3eb23c3c12d01a20dcc07881c9064e42445aa893b127e2d5c591836d0d024bbc68286d918021f14580878705662c4c33d94f520ae08143f682391d12488c96d803918fd1fb627784db02e91e1e0968b550d6e3fd41bf84ff0f0d1f160968b550d6e0ad419291730f0f1fa40968b550d6e154c7ee91a1169e04b45aa8b3918e6426c0958279a10a2d02068c0d121e609e2301c6531f7909e613c80d085134c2c5344279a3fa0c9c1ab828904f204b40c4966906d602fc1bc90bf223e1fa428e850f0dd6425c1e18bdb14ba29a42af834b162a19441768fbc85130d5c13c836b031204b4193826306f242fc3f487eb0a3a143c37586ed212e21241e18bdb2ca229a452e8a3f274e1f6c4c4929f0d565a2452b4279a3fa59a405f923906ae0c9c1b98379217e1f9c3f4851d0a321bac376881d219e425c397865f1f86044c301812d17aa044c518812d27322f3cb378bc70ca25562125cd5501e6381a068c28901a2092c3c382790f891e1e3e28787016e00441b88a6510fa2144424884f07da13f446295552cd2526c381867b22ba039c39f8a252aca136c8779189143d1f163c3837114ca0fb413187c52282299419380b700220dc443e8851109213f4b2e899727fe59a4977829304c2136c36c914b0dca3e8430886ab18fa3d023e2ca1922ba2764512478790fa11d642c87f11805092e43e884f212e0fb42a3824b08ea1e1c3e281b503563edc97f47c5866a21f4428884909fa056447688e9064e06241b5949b0dce22bc2ff93388f0f47f451344758fda21f4428884909fa47f44748a43064e45f497087db0d562622125c87d10b21fc442790970a8e056464a82b32b7a570c246849506fe05e41a9831f036603b48e8850b1871034614480d10496450423a812d14ca02dc008815914d20c9ca4d870304f23f5c51182af1c860dfc52e87eb211e21249ab87da88eb11d4532812d147e0cac9d383d30fb511d6532812d147e0cac1318a690d6e06249c292ef274e1b649c387db1f42367c9f88c4d14ba378431c93f51bb9092e144824b01a109e605b801102b2526c38192ef240a3f5a125c32725de1c0c05b801106e20624b2882b301262994131812d06fe1fa43f587c5109211d4b2e867b0496098413c914b0c6a1a442ff860f18761b9a23ac4db0e0615cc72c8dbe81a304b406891fd14d5034606882b3012603c413184750ae60624b34836b0dfa0d341a58293204633946df82ed017241948cb4475825a0c9c06882b313c627840ac8c6306fe1fa43f5818906d6526c87788490f0e22ba068c12d18120344096809328a2317c19582b313c6278491c96691312316405f92f10d563fd409684cd09fe275c9108c4281a304b40498c0928a2317c19580f113c62784131815906e6318c3aa89cb1bc603446cf908f06930624412428988ea23448a08703247200448fe887d10a2212427e815925de136c144949b15ae3f5c08991e10692285c19791d323964d5c41a8a2d07721f6a144d1fd11ae0a2408989d91451235e9778c4b05134bbc36c8189270a0b3c7d0836b0e065944b3480e1247200448fe815905112346b3480e7247200441b5887d10a2212427e837311a2237c3018971064e5554355898911ae4e9c5d9949b066a32d44f3c1452a61262691c80112cd214142ae92f1220523461b591fd13ce23444c48a3493cf07649d9897091a31fb443e8851109223444c481132b7e2f724c4c7ed1f8614cc0c4815924720044a4d882503e20514b3480e706d6445443e8851109213f42b995550d560c1419a816b2a7a25a69d982c904aa359c327924c91a306240ac92390022526c412966901ce02fc1b585730a0a46248f080d1012a234492790dc8fdb47f443e8851109213f44b489890fda290c89f8a6c9313279c4ec898892d321f4428884909fa5554a9c8c0b11fe31823f6d6692472004443e8851109213f428292f11cd6441426480d107422d8a23ad1fd025a11d43f642898512226223ac475247200440ac896929362f6456b87031fae) (q (ReplayFast.packedGroup 6 0x5344375863518423964847921d1bb24dec614848b182d0e7e1cf8b27004233e45f8439f873e00846198cf916ad0e7e1cf84e119f60e7e010911116690b963c8839f099a0b945f08baf07030d6c19183810fc10b963c882e5073e13342d78363063e4e9c604835b070116be3c882e506c60e7c26687230a9a05ec4518c09147e5a443f591ab17ee1e3c32d8195011a4efa172c791099a0e7c17286fd06be095482885b70b5e4cca1c0c3810d050b96172835f04aa4fbc1a383bb02561f5a1ddc50507751fae9908c0685cb0b944f189e10b6d0b96604832318c61adc2a9850502f60d7c12a93ef068e0b0c172812b07770eec88147e19cce3d6c1c28f4c8faf05ec3c391ab0f1e46a23c8c4cd073e0084619879117da0c8c010810d02f61e1c8d58177121a143c446878f0cbe469c37185ff0ca61a423c8c021186242cc619439f98aa0e7a3c3c35b1f691af64058a368263129c098448196ee44ac5bc439f899a45fc1cf802117de42cc5f8439f80420e7c086447ba166307a1cfc323073e11ec18d848102ed11ee1a9817b00420de423d939d149e5a447da8177260224348d58c1f0a1e197c424878f0caa469c3f08690873f05ec0108c35073e1adc405815314a21af4916819d176a0d4c05f8c2904aa583235ec0210f3a1e7c63988c9109204ac61086e5210a13fc60b4683926e3dba267cfe7266913362668c55099e33e4589893f164624ec1ce83630b6f1bf4282855d04aa0d7c9d98fc504b24ccc2ce86a50d7e3324881969f028e252487344cf899a3154010810d11be2cc2266c021099a04342678cf91625133e2668113004204340e289fd222233ec5838b170f222c42266c5b704aa13341af8347058633e45918b5516ae1adc653832316ce133c44f915b219e0c64943848184021202266c02118622fb44d08b31134a30cc8fe92392cd21adc1ce8ca7149a309405f8b671856133427f889f25e2304c40e90852ad6307232bc6bd16cd16de8bf85b68bc307148a345b7a222008458c802122222ccc2a98b35194e0e7419186b706f2133c26684ff165e42241a98b290aaa227c45488a523b648fc8ad881d219e1e5c4248a0b250e1b8c32f85ff22220084493892904aa2fd4a7a82ab1656080405f8059012a0c64ab59053031e0b0c596812b02522532270c39d06c511ee01094b3073e0fb4616839d17dd0fb62a990a6873f00845f88c2f073b0c8c9d343798aa645821bbc09516ed04b66e78f1104e23ac2068c4e309c22f0a047c6c90aba180a010c08f10fa21348048657064e023c43e8851109213f437383ed004204b4068808f10fa21441bb83790dfa11ec341835327fe0cd4a4d83730bfe16dc0e48249208607bc1ce839f002219cc66f45b78042501c1bc447b866a526c42484fd064e0d4c1ab86e7129e17fc82143ed811e4424193847b25de1c0c09680d100420de42db837706a60fb419a949b011e21f4428884909fa1b9c2ff85e10f0e251c821478790fa2144424884f216a425cb3b9357018917860899357162116de0a48d0a88f70c9c09680d100420ddc1a9837907da023c43e88511092213c85a909709fa0d5c2db8b59162e59dc9ab8b450ab62d4a1f6c33529360dcc12a913121da0724869810f08f50de6047887d109a402432b837906ee0c9c1ab85e1237e023c27e887d10a2212437385ff06f20ddc1ab85e1109e42d484b80d125de136c27584110f0e0fb4581967726ae2bec2688afe8f0f285c8e58b0a8bc3023c0688b0507da2c5a1bcc37706a60084047887d10a22124426900909fa034444c83790cae0c9c2f043798ca60de22f0c3532b3616deaaa83570d562d648c9935716a50de63d7811e86ef456404743258dbe221208fd28d1f890086047887d109a402432b808f10fa21643f888830042023c43e88590fe2034419388511092213c7ee909709fa46fc593894f12964684aaa8b530d5614142ae8b692d3e180c095804102822c5c0c794c3011a28549ee81148043023c43e88590fe20344193837906a62144424884f212e151c27e811f0e064bbc26d86d90dce1b942ff86ab1ca6459c9c29651059e3e8426480210db21a04381867b266609842da85d50d2109e612a93ef0511047e59389d916b1023e8a8808f023e04b4068893f127609e41ab832516da2c4c1bb8b55123e2d3c27c8327025a217c441851d0fce1fa43f590cf212e212439783c30dce197c2db437791b209e2192c12d064e447c1928b54823f023c0688279025a2c8c08f832506564e9c5a78505127e24ec1bb8b13025a0cac9d38b4f0aba24ec42f92271106147409587e90fd62c3c881909710921aac35f83c30dc6371c2dbcb410bfe250a1bbc6fd0aba141412a86031b66194c47186bf03d24efc6e389b906ee488c0ba93dd04720aa21bbc10f055208ec3484325825a0d5c508885f1106147428787e917b6425c5899399032a09545a0808d0ca20a2a08fc12d01a22c8c13c832516a9023e09680d1160209e41ab85b705a204b4068893d127209e43c3891f169e023c508891f169e13e4168832f127e24ec49e89390fda2c4c157837724121f9c3f586b90d5e456c8678849218e1cbc8e386f50bc2210481687b30fae047c6aa47ed8dfa526c48f82552cea49743298db3259e1fb417482f7251a0d3a3f6cd631c1e3d547a7806b1ea11e1e197812d01a2) (ReplayFast.packedGroup 6 0x511c13a8f8d0bae18a432e91ad0dc51f5e79387e51bc61fac65b8b610aaa3e0c3c989f914021f6c3eb93ef06a655a49bb8a028faf096c14080b51f1a00f43eb47eb9e4e3f347c192810f263de44fc89f707461f6a3f2cd771e4e03fc126c02704c609547858079049a407c04d46e39f9a1b8c7c147e18536387a3ecc07701e6026a3ebc4371ef117ae8f78f7880ab17ac02a82028f8f4e4430a93da8dc710f421c86e28f370d541ad8c328f3340c48134795890e490485e4793820a35da398c21b1aed1c3e35a8ac08dc73e341e08f78873f105c1cf46bd8dda26da2b1c0210aa2154c60f44e181122cca1e1c32915ed065e2a6951b107220cc3cc88a5032e147499f439f8ad620f43ce881f0ac50e060ac91d686f3363c73f42e786be43da13dce5b1b2a09c472241db84363a6a0c7c3c304f6450c79e81db031e1fac59142e5a8623ecc0fb41db84f60f0c79e827b0786063c1cf82e504c633e4173838106be519419b835b1baa401c75b81db06f22e8a266c59d10610e061e1827b011a586a173c27b078607040c7839f05ca098c5aa82e7194e13fc8de8b3884f709ec0bd818f073e0b941c084cd147d0e0613d83c307020e7a217c50506c509ee0c782e509c2313413180b904f60f0c35e8b23073a0c8c1b1842f0aba195c19b8d531b4113861e1818f09c21a0e67c8a1089c30f0c0c786e305ca063c1e1827b0126157c13186bd073a0c8c1b186fd0a0a195c27083371602076c65e8e591b4113866798e591b9d10be3a78dd284f7063c1cf82e5085e1a0c0c783c304f633e45aa427b873e1bb40c782e5085e313413180b907861af45088b23168218e49c98323114e1f1c6e783371602076c13d442f831e0e7c2178a3f14d20de41ad818f085e28fc1738a68885f0f0c0c7839f05ca10bc67c84e116a910be172818f073e10bc1e1818f05ce1b8e67c8b2285cf0f0c0c7839f05ca098c35e839d06c6156c32b82e68d7b33e41e142e78d6e329c1918b6709fe229459c87d910924214371812b0bfe0b9c0ed8b01066e0922341cc4d12be05ec3cd46578a0a16be8f78db0885f43443f543c3831e0e7c1728021085e16bc8fe8b31004230740bd8da7078516be172818f004210bc60e809904c602e42d781c91b2916be172842f031e00842d78c2b00422fb460e809928a116be0c7842f0b5e1bf42b981891bca00844d0836b131248e435f808b266516be1728263085e02e40c78021149a307404c839f18621bb49c988a9103237643988491184a3f04609442f8b5e063c0108b3102f610bc5f682e504c645e461585051b6e1bf48478505094e00842af89a51342194432b89b911c631947de88470d7e09842da8dc726f2250a32bc651283516be0c782e50b5e444c0108bed185606d46a68a4c8b5f444c172818f085e00840da8a4d0126098c28285730abe4a7c3288c130b5e376490e8e32885f063c010842f166205ec6189123073d10be1cf818f004230c45f682e5085e30ac09a8657113e22a4867879724a20d4cb358477149910be8fe818f05ca0e7c2178021149a024c847850502b215cc1318c3117da378c72c92cd0a7606cc1a98378885f1d540c7d17f073e0b940c78bbd085d13860bd84cda3561e1c3c7893285a73afc1698f46885f202c010842f099a52cc3688682899b098c21780b90b6e00844e084cd1b42376435e8bef17ce138443946bd8042076c8688c1f16fe44ac2488c2719223052217c17b004210bca5986d10e1e1af48bc87da8e1f098c01080931bc2367ca128e3b0e1e2fbc09a8c2c8e1f45d4439442f8a1237bc2ab82630ada270484784cd085e396405980812b56332c22b8846885f024c0108c8d1b423764217870f17de076c5bf470f8e1e309c245940b18291c3e90e84230d161a1c43f8245052611f2217c17b0ad2154c37688730f1e1e643f288ab085d13360bd80212246293a0c7c39f05ca14240c784cd0e1e46ca3c8cbe707462f922dbc0210b6d1c3e01081b903862c645058d4d165d13360c7802129661b442668e828d07098c01080b91bc216de0498099148d133601081b916322ccc6828b2e831f402c01081b90386282c049818f0e9a008413185091416024c2b684cc8b5f1bf472c418f80422c642aa8b330aa61bb41bc86b70e1e0d4c4548797031e065409581790776266c83686a10695133637e8e591bc50e7e172839f099a0b942db8683004230cc79e874f14d64cb42d746838b6e008461982e504c6070453580930d0602e43a78de28d070084619932d0b6f30240108c3302f60b941318c630aa61adc34185b714d61e441b186d1026a370c8d08c4f107220cc3cc88a5032e10cc046863504ee117c8f78da88f23302463186b705ca098c3c88c4f237a534462188a510925a223c8c021186614146048c630d6e154c4f082e504c64e0c2ad908f18861e44b44888f212e065c095899b098a245479985a52c4a2e940ed86071d791e4604681188b6f1adc2a989e1004230cc0bd95bd22f21e4c3cc85b706c51a0e6048c630d6e154c4f08021186605ec17281c122f229ac1b195bd0f261e642dbc849115653442198c4f0c6a16dcb448c428b6f423c9bd44cda2fe13322d7c26301e2024c6cd44e18c721e52266cbbd004205ec5f8880b14a245e46178555012614244d7856d04c630d42a986b710e61e64455870f0866)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5c90142dd9d2e0c347ad41379ef217046bb8033086204dc7c3823525a2563c126c869193d04de30c802d0b820e5401984310ba21e9c97c823b05a23bc40e690fb0bd21ecc3dc902d10c21e2c3fb885d0c760eac1d786650e121ac41fa84af0a963e4425b94ef026e3d2a06ecf8d01ba1a4c34b80751aee3c9c2e887a71d2e4be410782dd049a3c2c3ea82a31c3d03767938d771f0604147c68075006602bc13e8f0b0d261a5c06e8e1f009225ac03d87d50f821f4410d877f0f9219ec77880c9057a280c14f87e481bb01d46bb8f2705423bc410d89ef047e0a8c06e42dd9e4e480c1c5810c849b0a64ae39203021903767939203071627d203acd771e4e00cc2188ec50056089c03a80dd1bc6511c07f80a30eea1f3c1cc40dd9e4e3b14113802b0862115c7c18f79020a17241f987dd07563a7c3ff876d04da01b470f804b10bd01d67938f8d1d8a09cc6bb802b044e08b43d487cb10fd00ce6bb8075049a3c9c01982dd1bc63e0c3d683eb1f0e103411a839b259e140c85b841107b6037431385c70c5237ca06ec7ad07ca03fc13180dc87d735dc01982dd1bc63e0c3d680750bae074c7938429022a1e4c3428e9907d637cc314865d0c2a182c94786fb284e0a5c16486c71c490fae7c18f270f2635dc01982dd1bc61eb421f83eb1ef11e4e6bb803305ba378c79380ff004e01d4131827f0f263c2c3b780790fa2328445144299f061eb479380ff00ea175c0e9824d13f222fc21c84851ef227ec9678043080e10a430a8685251e54644f781fb25ce1b0c118827f0a4a10ac7ad880522051eb680e8f7908720fcc564479384c609fc04d80791e150b760198f271aee01d40f08283007621b4785943d24e6387c3f68f8305ba10341de92cf07b6189c31186948c4f175c0e98e350cb9171e54f848515410b76342823b1f1e3bc431084690ccd00ce7938d7700ea341c6848ec5044e1e4c078803307ca3e0c3fe8de3288e20d440f8f790f5a0e6c2ea896f28f2520c7c385c705a2101c7c88fe51c7a4bd416e81d90d463d6c91586d326f212ec2da82cf0316189a3fecd770f2600cc1f28ec51e4e20647c3840d007a1ff413192151d3d1ff6113802b0ffa2f0240ccf831e4e3b141138075049a20641318e9f18de37b477a943d0102008c01e939107ce2a342428a8e903303c44478ec48ffb1eb43b588c480671e4c0788d771e4e3b141138f830fda378ca23811500663e1c1fc896f103e1eb2019d4471bc603c47938ec5044e00cc06ec81f0f9e0aea019c0750b9603c4113802b049a123c24483f3120a241c54680a3153e2b547bc87730eea191c32980dd0c1a439c3d587cf26122b6c53c8e3d00660b0485d8adc8fdb3e0c6bb8819049a2b24484854309fa48e498a8a7724322b4a3c9cd771e4e3b1411387931bc6511c07f89ef0fda0f947c1881f0f5a25bc30a8f868fdb09344fc89f7091e3e0a3c9cec51e4e35dc03a824d0172098c3f68f830f2627e424289fb07b2223c77b47ed9e4e35dc7c18793103227da03ac0751bc63e3479382751f0610f454f828f0d2e174434987ed01e235dc08a80270542028c77887730436404c546897303d218541e28f788fdb3c9c03a8de31f1a3e0c3c9843d13f10b6e21b8ac880eb3c9c7c68d770ffa078401d8f0b1bd201d416d8f87046a1f543f642db9f1a3c9c6bb87fd03c23c2c01d85d11072083c10d82312c223bc47ad82f705d254dc7c88f4b1c7a22ac70f82db12d522ae150869290733e347938d770ffa07847858de9007601d47c180f10faa387c34982a11de2012c3ae82bb07ca1f343e487690fa201b4001949e80eb09342ba80b500ea01f470f80f9009225ac3e087d10efe1f24064819b057a0dcc31b47fd9aee3c9c7c68ec50056089c139873d0f5a1ff43b588ab1e4e20e41f288c584da1fb2455cd771f1a3c9c7628273044e1cf43d687fd01720a1c04080b5007a3de44b98f828dc71b8c77848a38d0a3e3a44cc02d0b7a09b49dd8c9e911f0f94113802b0d0a18547c78a1705023c2ca3b82bb000a523a3aed01d10323de4016946f12e5199e87d875d0ccd21fe64e8f8290bf0a4c778483d81f20aea41ccf8d1f0625cc7bc90950d2d207e01387750ed6207c04d47d9804e1f64ab1826c8b1f012c4bd8e1e887f0f946bb80ff087e3e342eb81d300620e847c1840d0872028c3b9876f20261f441d5858f0b8a3e44a358f0b0c5209fc32e860b0c2a258c363944c887f00c413a843f17f2405405148359bc63c9c07f80311d8a511c11381cb295a1eb4002931090670a6c7c748319e1601e4650481f800a26aa3f2c3591edd1b8e1498e1e849b1b8c40f8f27049a1f9448789111aee20c4419861527221a541e485d5007a0ef431183db07ba16d47f390531bee197414094a5059a0d3a419ca9310da089c76248319aee207c7c18f27049a1f9456c8f8d241e1a5c349843715263de4113821b046200f420384051d8a3bc47ad961903c20a7c1748346904b175495a481f9aee09343f28acf1f0620661fc83f31f0e42547bc47ed9c3e1f5e0878e84849b378c3f28ad90dc603c47c1811508723de41268aa51db6511c3eb92cf16ba47ba126c24d1aed1fae1f98f828fcb522c37146138c261dba3ebc29b0d261a5413085cb0cb91b8e79386e313fe1e4c7c146e39e4e35dc3eb80b91bc603fc4fc89f11db6) (q (ReplayFast.packedGroup 6 0x1dbe2cc876e8efb136c4e6476f8b4619723aec7c910b6164221fc43f091e121460740f788d203da333c667121d1d5e77f8e2d09623c2239ec79b16611cc67bd8d6d07ee3dc2358c2671bb1199e01089a08bd732ec6728271191d170e9b9931b10d9169e6c68dd7096237822c7c6b1090735546df81011e3910fe609848318490ae690b9194842b085421f8ed680eb0ae403a82950d250ae6785803300423e3403a8f271bd21a4c1508e1f12d61f443e482b9057912de34f94d4846708cc78f8f11046e35521d7c4b71d4635541178f1e87330ebc3b78d5485bb072473f42538012004c059407585ba083c7c68ef10eba3c9c12980751bc609d41cc877d1f0d0e667c68f271bc6083c1cc8e1f0b1e08fcb33458f9f1a3c9c6f18275006600842d38ec4873309d40198021041e413c3e6876912ee35da03acf27006600847788f8d041e01d47c383991c3e170c7788f271f0e098c1398ec51aee091c6ab83310bd50e660198021140a0ae607e8f8280eb3e34793820f00ea387c15c86671d890ae6402823f0731094e793803300423e3416e820f1e1637a430d82531bc61d5c98742539de20b7410782b904a60a1c7788f271bd21d74019802105ba083c11f8d7707161cc42c78e1f05463e3a129cef105ba083c12982b99f0e1e4c6bb42539bd23c2c7938ef11f1a0b7430d80330042083c15c80750f9a1f243e58e1f0f561d6c3e8886100fa094c6bb80050e7a080c7629473007610c405d477d8efa387c01980210b87170c6bb475d8eba1a5a3c9cf27006600846f487fe8e633c9c01980211f1a3c2c6f4861b0e611d7601980211f1a0b741078f270eba378c13a8d7701fe1e4c3e682b68f273c9c778875d1bc60b741078d77004e03fc02592908ebb0b7477887d51aee3e3479380751c3e083c30a875d05361a4a3aec04b1e4e00cc0108f8d1bd20ae43e687cb0eb621847c18203020a1e4c3ae47d59f1a3bc479380751c3e00cc010820f1d8a09cc08682870ccf35dc13980330042170e2c7883280eb00cc010820f0b863b1411f8d771eb61f5407c8f0b057e1f343ad90fb1f1e0c3403a45c38066008413985c305721f343d5947f1aed092e333824a905318648c1481fa08a43ea40cc5b922c6186c9444805810209f499e4793886251ca3b7c7931e390b7616e8ef08e6303e4a4342dd8d2e3c9c7c6803300421cc46bb8805142e012c2c78f8f1f06041416087cd0f921eac3b487d10e7a3b143b783e505ba01b46f1800304fa527c785480584c609d41398de30f4e3b12398c7311e4d1ffe81588708ffb098c05947ed8a522a9a10ac43f042a3a8a3b1c04b0ec51f968e783628fc3149c81e47dd8a52497a3ecc15903651f0e227905e8f830fe45c48b85091a28723d6c7ad1ee60fe46b547ad87e20fcc6b745f98bf228f210ac2151aa9092e1258dbe8eb3046c3ac479381f6381a3bfc2e90d511dce4148ac48d631dcc358470f8e1e2b123bbc5732cfd1dd692a81b28ee7041407f8dd88edf17b42e88616875f0ebc6b680fd1a39028e36b84d91bdd028605080030145171e04380ef0b8e40ea3b1c02700d91b8e7e692ce8d63344c0818d6c8ccf352c68980f51a3918ee30c89d48c4f08746a445c780ae03ba2e2c7d12c51163e81590fa846708cc6b782311ea508ce11a82331ac516361398f84896f12dc69e82351d7912de11482271add10fe7af822704223522214ce4504e639fa1d5c5c9006e0eac434821687eb0f941e243eb87ee22621d7c10501f238521ccc10f07210e562f489d125490c260eb8fe6817b02f441e42dd87ca1da44d58f8284ff172401b821500960fccb038b92849b012407d80ca826f0fc412683aa81bb186c9a487c2813b03f463582bb206a51ca03ac2991edd00ce7938033086235dc03a80dd026e098c7c1810504fe378c6f982dd1f0e08d41fc809d1c3e0a4c5ad8ef0813b009c03b960b2ac6027216ecd7700663c9c03a80dd026e098c7c1827f1bc6009c6f9810508620b74778804b04360c247c7829b1c3e01dc04e92910ee50c2610d804b006609fc6f18027020a10c487d87b30f6e40c43b8876b0f9202744d582bf00ee0fcc70f8f79052e404411f920285bb18a42eb81d30be608ec3428d7f20223a6414885b5059243dc8b7845c84ff0414218845710da3de410783f304fe25e47c3427f805a083c74b823b1eb63bc4025806d0ece1fdc1d585c51f220c248108f4a826f037403a8d771e4e00cc2188f83020a04dc6f1802701461dcc3b7875b0ed21f4413f82dd1f0e08d41fc89ab0fb2163a16ec0dd006601d47938d77026e378c01384311f06041405187730eb61dbc3e8868504ff378c6bb8f271f1e43ec77888311f1e3c9c6bb8f83020a09fc1498e1f022a427c2348a2e826f35dc7c18105006610c422b828310da3de41f98137081a2a7209bc02d041e08ec778804b00da1d943b390310fee0eac2c6820281bb35dc7938f8d01ba1a4c6f18275004e00cc21880ff01461ddc3b1876f0ee61d6c3e891dd1e1651cc14a8ef104362e643f040dd9f1a01d46bb8f2701ba098c6f48f83026e0a5414c8ef105ba3e1c438948922c50b767b782dd1de104de6bb8f83020a00cc2188f8f0c3204dc808820f072a3e1c2dc83f9193e219c4359031105643ecb1b86e2872b083c0828e9704763bc487d8667206211a43e48e1f057e) (ReplayFast.packedGroup 6 0x250c28281892cd248e405f801125e22a0c613887d109a213c40e881514b629f460a9085183e5654ab883cb074233c42078967099129f6253934d28ce29f460f4a5b90fa21643c48cf924720084613848d002259a405f850502b2151ca4d8349211e478460f8a5b16fd2a0eb34923900224bc405f81890a0a03c467c85730042507c8c5884d103a29dc5f48a8317ca42145178be69507129c9a6946717ce29f620a855b27e21c1429e4a77acd248e400892f106d6141467c815929360d2453b802110863e0a53bc90f24b205cc833916e94b702548d2810723d208d48494943844233e4010966906d648e405f80e10022250c2858a5b09fa30b443e884f10a221647ee88490f1246845f7949b12fa2dfc8e38a050bfe0ed460f4a5b928648e40089669017e0dac67c802109fa507c8c5885110b221243c483d1184603145f5848d012a46944be8107166e2dea4a1d239002259a405f80f119f205642a380211286210c2bc884d109e214440e8fdd1012110452d8c15184e46848ce8bef16fe526c530cc850691296e67c92392cd202fc07880211086151c4a18579109a207422086ed079d11060108c23018a491460843cf8a8e0f3c2bc422199f2008422082211366295e06a8a50844311042828cf902b20084b34836b247247f405f80111492293c43e918b25e213f44268a37103a526c1a48221148e12149a68577148a0434acd925893a33e744e840d5831205640da90d901aa4332220ccf9004211044a443d18dda0f42220ccf9004247f452784410fb528be2a38baa93a72fa462e8c2693a3142c4e6855b076244044e8845d2b56274c72c4a2da3a62dda514c8492396286a50fc02110ce1f6c523927f149d210e8e691f8906b2ddc1948c0d16ee298460c478d80420e745f445e383b247621b2c5e3051d057e1b2815e8ec30e1c124461f84b63332289c4a7161110664ec811287ab1984917815507aa20421e8c87d079f20d4427413b81725744a2340d18e9e1c7a032c54723aa0e8c2478953079e0f4409784430d5e1ae420c406386de0342003c87d10a221244279097109a207427e854700ca03e403194672cfa146c289861f083e198c0c8915502a20c3c3b080071d0e1b9c3c685bb02761abc4214a1d9d5e3d6a50cd00f058e3f0c38286eb04aa0d849ff931314220aaca0f83a5109e49344d290b519d5284634395671b8d281604a849309fa43f459b81068efb15143be43c3864e0f0a15cc74105710fae11a83ea930344b4405487f86c621fa412c4e9130116ce22b88248b3f16cc2cf49e3890e41a2039c39700e5278695f90c293af27749ec49c980364f3a080c101139112a62548fd093a3423c73a49cda11e4df2111c2231de5272e2a192c49383343c68849b78446296a4d5c5532b790e960768011074926960f8830500720a12383c707177126262118fcb233648724bec15925e604fc0a283a525a922460ac84db09d647841d29049112125ee187915492e32a0c0108b3492df11548354965944e244454b427784ea09da4b1cd371b2e36aa4afc5f70d290a8e1518690929f42ac219494d9662008453f494b986a00845784949a3fa29424a1c4f5292924fe0109591150124ee15789ee9273564453749379586060c53f4933a83e213c40a85450c72025c24992dd0ef915de31c80990aa615dc4278815216a4b749c9490582922412268c4db09a124a635586b5180a0d8a488c55312ca507a487c50325bd1df67ea941e86cf19ec1b389dd0e9219ec9828367255233dc293877c920f0d9c4be867b13b924162ad95cc91db53cc50b48e986da4fea471d2111025235e2db810c88f711ec595480789ee201a468c823116a44ea464cd211a311a367ff83c10d1920869818823116a49421c0cb3d04064304095831f070229e23e5c7cb298515ae1e684ff0ad6054c41048c590925ac245fca7511b22a0a15bc021056d22ae5718021184d228e599802115011fa606390c48f03152c3c0427784ee3a923e5c7cb0fd122662878786906720cc527488f932a0084482487f965e008453e486b941600844f648699652008453b4867948a00844fb486181122bda42fc323156d21766948e5f045e390241cc7db0d7628da41ad0b50b85057e0ae815e906742cc528483186b65412403c549100d1ffeabe918f2b851f5637694c7227d1f4682384dd22291f2e85a957c8f03153c1b446bda2ee170e2a5933e893311fc23e84d90a4a161215ec02117ae060c53842038a961ad427c9190819713e435e407587f252bc5e04033840635dc019802100ea3c9c76f85c3044e08d47628f8710da17cc3428de31f1e3e0c2c780cb1c3e0a4c7858df30c421ef4a3540cb8bae0084024807708d2032c3c08779105a1f2415e809909321e6e1f286168b873b7c10185c31c3e0a8475a86948b873b7c7938d770066008407c85c31f1e0afc3e687c90ed21de434a804900ea172c7c184690f96032c1f283f300ee3de46f184572569170e07c80490066008403a86851f063e1c1fc87cb0ed61f3c15f42039de235dc793879b0d2a3bc46bb8f270f363e1c2f2821b009600cc01080751f0604145028e1f0b86080a3cdc21b0066008403a86851f1e1e6c7c14203a096080a2e1c29b1d3e170c6f947cb80ea26ac0368de3005621b4762479b820a207a3c9c00d00723f3a398c7ad0e61))) (q (ReplayFast.packedGroup 6 0x441441a40e382b201340108cf910c62de4010804d123e088467c887d10b21e24428884901aa15d45328993017e443c2b991cb140a303c4e88c1881ab33e4026891f044215d45328993017e597438181890042443c2b98a4f149213f443e884d103a110452289d1148e1214062c5770e2101360629141009a007c67c8021185e131c5f8404d818a45040108cf9003e03140718c2f01aa2154246802119f2007c4d889ad10fa21643c4884f102a213440e83cf1702055435586af0d721ed461080952ae2272caca934d020e328c1d486190bce211402641558942008467c801f136226b443e88511092213c7ee884d103a13f40ac88850dca1b848a7812b026604bc2de92f3182e45543008155061610721e7ccf9003e008443e88590f12214442484fd23a6281435587b51841038e062802119f2007c8a08948818b088405b822119f2008406294b3083e15d45328993017e24c443e88511092213c7ee884d103a13f467c8021110a46848a7840f02562fbc1d093570dc20c7c2ff92ad079e2f92062c41f19f215d41108a65132602fc0ac87030042443c0c4949b084219e488384db09d64d1c2b08f9f01c6478443e885110b221243c48443018a28145bd4443888605641108cf90aea29944c980bf083e108433c910709d64d1c26d8021221e526c38181890ac23e7c07191e110fa2144424884f1fba13f42388b7f12362ddc41f93570dc2261c1d08fd92b1511c643e88590f12214442484fd004211c45028c1e88e3008435a9357145a02548f4444382b2088467c857514ca264c20f84210cf2441c275934709b60084887949b0e0606242b08f9f01c6478443e88511092124c24a80c50886307a210c2212936107c67c857514ca264c05f815906de00848878547002221f4428885910921e242108ad725de04344488093286a041c1588b7b16fe246c64d8443ad6a4d5c095831f1fc6562a210c22110fa214442484fd083e299467c80210926123442180c5184e1ad441f96b523a60e8409592bd16f1107e67c8575044229944c980bf0aca008446588cf0fb620e452784fd10fa128435a883f2d6a21344278851132e0e8401a812b025e207442482c323a61b8450d85bd257a291450f83e90c0220ec0aa841d149219e49a384eb220d1076a338519083a107c21043cfacde14641e74441894e519c9a684152be2291a207c02113a5035691c8c28803f007c06a88d70312103c2b986fd1bca3f041b593aa881f1bf464189cc81ab48e406a41098ff6372a06ac40f01aa007c2858cf90a8e00840848c23018a4a5c04a88df2cd22134427810d017e207440a90fd056211c45bd410981aa3ea44278815212e213440e840f0dfa042400f850b031233e42a3802111be59a41b5810d017e59440498477088243f4158844317d22dac238c61513c5110e0c4836b2ca259a405f884f102a213440e80110a1625f41a5870716f20b2494789e28883004460c8be7091a25f4a1a82b116ed103e3948cf90042103c4ce8fa9109a433c2204109a47210c406280d51f522134867884f0882157c33586fd10b21e2484b881d003e06240ac8cf90ae6008422188df2cd20dac08680bf01c259440498109056219442548ce1084a19a423b8be916d611c432f95588cd3142ca4d87b5076a4de43634477826a11da221c55f0cd63ea4428884909ea33e4010848d13320dac3c687b512fa1aac8e98b7888831ca467c8021081e26a492993fe81ab1ca467c8021136623c200fd239003e03c40c48cf90ae6151c0108011108615ec426884f103a205446b86fd0882141448f855d1bca105446f966906d604346db8e59017e594404992f1098a0e847d2844301aa59bc60644438ca219a206ac5730882007c0788cf90042210c46b86fd0312379420a85470af62144424884f102a303c60c84fb012a035422186ab25ae1b82220c01f19f203c4010884311ae151c2bd884f212e213440e801111be59a408680bf0882296c53b896711be008467c810d0a8e15ec42c8789012659a405f81090562039c1b5884f1fba06245304a778042303c60c83a316c5296e00f802119f203c442188d711be04342a3857b10b21e240499669017e0424158884d103a1104073836b109e3f7484b80110312296c5308b5f28cd298637e965100422dd48d08be5293632d41a68293133d296e00f802119f203c442188d711be04342a3857b012659a405f884d103a11045d08c0f25b2326a4b3d09d28cd235e3948221881e0dac9ff401fa472007a06ac55d0042259c30188d6803f056400882210dfa007c11086fd002206243948cf90ae6151c01088f11bca035420a8a451492516c426881d14534984b3442218e5233e40108221136747f4466401f801e007c7eb43d58cc60f524b3c50516d25a7c09583a12541250e1f0904891e323c48fe883999f200843ed8a37107242ba478d2392936103c37e818919f2056401080111286142c8fe966906d625f41a4834b069a1c1c50d814505920a4c94788f102e5250e00886fd0e12526c0c48cf902b20084b34836b23fa0d241a691bb10ce3ea41498851133e28a2207ccf90042103c61a894313b22fc24a1c94319f2088407885750eaa29da4a1ccf90042103c61a941f10a2212427e89b302b230bc68286b517e2526c8e98a611701103e110857519f21d540ac85730042) (q (ReplayFast.packedGroup 6 0x1004199818e880329fc1af834705862bbc576831f08010bae20782eb000d107e4c5887c85d70bac1af8255068e4fbc19b81fd07760a1c0b3951d071a169434383ee883b1bb435a94b726ad103e1af8255068e0b0c98c831f06660fa4578890d15010fa61af83e9081e2764539440f84aa0d1c161840182a60d6c893913a87d3276455c43d7974a2c0454990b317450f56a4c8a96873713f42bc941f0a22143c3c38af083fb14141cd81fc87a7217411482271a610f465b7839d15250e6e817953529fa1314006946322dd07f6282902f1c7e13248b7814703fa3e820a8d3ef0a0a38fc881902f00824acc1428151050d0c2e16782d482ff0f3c199801f0292470c98c835f11760c2c06086c30d96371c0a99617017e0ab40bf820713c103060a491c30a0a366418283010736030409a430b829214140bd80e50d5613f4a0f88511092448c18543cf803e0c3e1998149238614141af931304aa403cacd88bb0592464c2628a110f5e43841558655282e0a12185d1d312ca285a072c30501ca0c02175c35f04aa403cacd82ed05d60ba488184cb050e0a1428185b284430b246e3415188ae4daa09dd3ff29fd04d61778a6709910396177968c81a7387434840c384ea3c7200fc0070e9e007c078836309ea151c2bc88511092030c9e080d3265a0d7c9ea931328960c7c0b380e5026a1b94355939b02760312072c4351c6203fc69240d381860d8c27a8547003e15e44288849109e3f7440a80070e9e0044996835f27aa4c4ca25816b23422bd458e91c72396474c91885ff163612c485b9571163d030e003874f14c50196147828b03e641fa003c3630022001c16881351a06394c4424007800e0d8c27a80110a8e4c6406180651649030e1b184f50a8e007c2bc88511092213480484a10aca034c0bd86b5107e1b840a991d30b7a498c5da883b01860c2a069d31906c6001c00883d1164d031690c8bb280cb48646054007a632088400f836309ea12842a385650af221344279009212e2054003817b003a48640a989e913ca498c5da80bf18b620ec316867d18a23fb404a80651889001e199905106be0884a4d801f06c600444a08947128a2d641e78b03190a030459d80c5000e2d2c33e80d527d6097c07282aa818b023404980c48183526c30a82470492410c10381ef1fcd001e27a85470af2213440e8007017e0304069851b08da197c15582ad04be5012069c4a109ea151c2bc884d22aa054424688511012212442790970aca00740c8812b07a61004069860509621b94187934326fe1bcc1ea43d3894213d4426915502a2433c428856519364b4c35c86af20920f545ff86eb0e55001e24685470a1a50d40038ba0879f0044989836309ea151c00f857910b21e24428884901e2471c8e583290bfe2cec1e9811301260ac41e78dbd091a02e47678b4a87a70044828835f04aa403c1648a1105562fd405f8a0516850f3e1588f1284434c6400f836309ea151c2bc884d10a24024424822102f6054c9318bb5018613d425085650d6a0f3c41f422186c613d42a3801f06664c4c2bc8851109200441e9825504425ad435a91d302562c140f3880e87a713d42a38579109e42d484b801107a22c5c4d5851d0b850f3e8e986e1107616f4185c3e907ad08861e8836282ab4d5c1b1401f86c6055400f830b1a060d8c0aa801f04424f0418583a9a6c2290a185c011098e2822110c01f02aa0d8c7a090af06c6055400f8f41044213d42508565148220fca0f96b507422134428812b1092054c41d86e10dca17fc1f4831f2cf108860088a0918ba284a00fc363003e13d40e081532bc2498a00fc15506c60e740088f3d003e0f4498c8b2682ab4c641b188bb066613d4250856502aa3ea4426885110924c341af8153230220ec53686b5107e5ad48e986e1074204ac51383e9257a29620aac36311760ccc0088a1507a2538450940e383da2e5c4f340d581d6250a062d131022501361af8301263a0c1416482c703da2ffc9ee820520860ab415285ed177d007e1ce8b24802348e4062804d0a0a129c0ac8cf90ae6151c2ba8021002203c400f910f07a6264c05f80d5091a15ec426884f10a2207440a884909fa055423780e307962744278822117de307c19195710dce0e843e24221809a15cc282854700220354246857b109a207467c857501e2007c4c980bf02aa008488780c507a6038c4e88a2f13b22f9a0aac0d5009a007c1e980c50e0606242538cf90ae6008428c8415082e14f42ad8be7230e307a071d46717ca276460a40d599f2007c02683d3004203145f489d9184d007e00880f103120134282801f19f215cc01089af044230a443e855d0dfa3794246884d109e105440e88151452305c4e88c21012a55c41d084c50256294a008c011018a013400f8cf9004203541e98a65149e276451b40d5935e295a062c04d123e088405b8cf9009a247c110857514ca264cb2e80bf02b21c0c0c48021221e15cc2a380d509fa21f4426881d10c6038c246815516fe0c2c4e880c516ed0c2e2538b752cde4d3420a95f110690556026891f044233e42ba8a65132602fc0ac887d01aa038c246886310b21e24428884909fa0524282854702aa0c2c35586e129c64d9a185c04d123e08840ac8703293600440a4890f1fad055643e88590f12214442484fd0a8e00848e98a050d56) (ReplayFast.packedGroup 6 0xcdc3a48aa907121bb4a85415f82be04343a981dc838b0714086415f82be29c4289d23901e5057e5eb815f03bb27c4079867d01465a0c7e68a9f153a1f7c24883a30d1a3e5a079c1dd155255a407941dd93e207745388aa1018e03cc8788bd682bf057c2a586b521821d1c55441dd81e606e40798aa113fa2f5c0af81dd0fa22a7a0eec6b52ce2206a079caa113e22a94079810d03ba29c49538415a63220020eec1dd01e72a844f88aa5091a03cc5548a212bd903ce4f88aa1154a1054538848d0cf60dc455288f5088e57b419380f310a21f7c42488ff26ae2a640488112882b0d5495340f38e962a9407981b7123e044ca0f8851109221348678159021a13f486495552d622aa435585ff2cba264c6cc829310c6285c808887681e71d2c55289f101e62a7c94b88511092056454c84fd11ee276497081130d562da40a081471fbd03ce3a58a99154a156c32b81890a0a13f44f88573094e276408986fd19c2144c72c8415154212342be884d10a2207442492e10d562da48808167153a37446b680f32cdd1d2e01081b702190af612f93a882bf1f7c0af82bd201606f40df810d004227c215ec7df0e960af49fc810c8e971f7c0af874b140e29c40e3802102191d2e3ef874b021a057c8268bd713e220248598a349013057c82688c706cd1d2e3ef815f00422f220afc809101e15540ac81b928a6057c3a5810d004223d41c9415f837215540ac945317ae1c246628575106204340af91c9031d057e47a815e906306e44fe84ff07ca15540ac945317ae140401096af15522a7c320854f02921f5454c480f99f604340108a709013202467d810c901300844049569155120260a98bd72ada22e43f8926917ae55b445b87a306b2068c06380bf11721fc4acc8a1720e2008407c80fd01ea2a8454c862d029232444738d1488771f9c3f7881d21ea10ea3efc363021a008455147c584d23c0c78486df1df51ebe60e802115b10cb65f6832d16f91e364d0872b802223f2388c975004223e2372c951004223ca357c07b169919ae57b802114dd19a60fb9427226e00ec3344429870e10a2334c9bf02220a4c72589c104ea39fa28dc5050a35196637692928c3f129c2ad80ad2b6910a621489c28c0b39dc78845df8dda1df22cfd41b20fa211a09ac2f10269146e0a3817285b713d42a286b50b3e1bb428d9251199e4d0c4588fdd09660fc416d459f95a6254c56e4279831e2ad20c6c18d04b63b9202dc05b04f21c8a1f4c55b1c7d0e6e06f92aa834b0fa41cd81a487d3157c32d94e703490f3e0a9922d065244a21cdc01b001e02d4225430f93f2004452e41a58df64fca0a8d40f27c20a3a02dc30f0e9e016a09dca03003e29aa071cc371cb503560958af8810b383446480f901fe362a02dc39b061e167c0a8805b010a09e467c949b0e920fa42ef83cf13be2d546318c4102f61e1c8d584ff034a1bac4468c5701c618141c280d502750f3e02d83cf0b3d177e5348a1326c229b22cfc279265e021467c861f27ad016e13c932f0b3e0d7c0a8846d04f20e2428284a7214609549d9825927de0eec7d08cc52cae05840a386a520a613c4102805b0549167e04283630b3e0e74576885f22f9167e55b8007180d02161cd8084899f406c22d828312b510861ad8a7287c73f9c829802306960b34267436189f2146a042c35f08424c641b0818f02a211b498c836113b20d7c008859f0022007c1f18923164e107c32f94f51f8e428c12a93b304b208149f783bb028e0214b2b43e382f6448c0a99617017e031c1f18fc68b3f290c8598a0886c30d841af842182a211b413c94372766574cafb82c9040e1a1c74c905686c3177c0a8818906c211b421082550b3e3f0c3838ccd0e0a003432c91190b69177e98c815104f2177c53f8aef156a44ec1ad8831064622cc27f87df159e468c30a93248bbf4c642a289d909fa159e55c921914e50fa630a8c8882ab0c1409182fe82a305540a88a9507d20e6c5d143e98022187c5819361174d05461cd8605036e05541f4931902a10fa60aa93191526151413c83d513b22864543415182a20f5a187c279262505561cd8155036e18120aac15502a2187c13c835f07164ecc161825520a2098c19483e9127a2d5c5aa86ed031e154c18782c906c6159c508841d26ae24641f785c1111a177c69584a50f763bf21f4c35f27660b0c13c838b04aa41440bd8153121a063c631830f05920d8c5089357055648f44464151803e0d7c12a93b327de0c3c0a89249077505560aa839b84f24cba0aac61f0c0a06dc1cd8a8114fe0554a0f439b8c3e0d7c12a834705860e6c577832912190e6e30281b70c3e4d84578839b02ab0ca442883e910920c3c0aa461f84f2536a302c279198518068e992e92459162e1ea8577800e0f5a2b0c4d909da05d228dc6b52bca4942286d545151d13162f981da8953007c0c744778a8e13f4456857888e313f485692e088df00440c7446d8036003c0e981d7089602d432a8286888314e4294845d0506116a1e9c85d07a6349c11a8e46886b2a1c5498a8d29da2a2a175c2f51cdd09e6199827883b7110421a8ee303b509e6175833706be09e21eac3d51525110e27c858a85d70d7c12a93ef22ae0baa220c4351a8608446a744359ac23b8c75644218032187a207d0b316e110062ce82ce85d733e498c825505d6)))) (q (q (ReplayFast.packedGroup 6 0x2782404ce8f1391200674793e48fe73a3c4eb47df9d1e4fa23e8ce8f1f5d1d2e74792f08e8b3a3c7eb472b9d1e3122393ce8f115d0d2674783488e473a3c67b47119d1e415a37dce8f0fe51b56747935e8da73a3c82146c79d1e1b1a346ce8f24a919fe74789b88cd33a3c33f46539d1e1c9a324ce8f17fd16d67478e8c8afb3a3c4aa45779d1e2472296ce8f1259132e7478c9689533a3c54244359d1e52d21e8ce8f0a590e3e74792a2871b3a3c82943519d1e1bea172ce8f22950b6e747910c83a33a3c7f341c19d1e3fa20bece8f0c9103a674785b480473a3c01140c18a9a032a003c007066e1c8a003c0e9120e05f48968f3d0afa07441b1800701820c7c10140c1838203041a9838881830b6c0be857d1e7a44b40e8800706c649442548a9301822a1a16dc57d1e7a44b40e8800702fa0d8c2a580e9038233541a98929214d001e54b80071749074682880e9211e0704911926a82fb03a48968f3d0afa2e8c4ab8ba7152a001c2a3801127062c0ca498b8a81d305f419980e9225a3cf42be83630ca6001c1e8417d81d244b42be81c100b646f41b1817d19aa0e3c254843482fb0d4c67c817d01d23cf41b181c100b646f4896857d0aee2a5416d8a9281d31c8c0e0805b237a141479e8333029a0b940e8816306be13349fa84c91c7e0504a8e85270a520d440af80e883a30b941998f3d0382051c1af850509960e340e8899a85cb3a3c282805b06660b940a681c10172211ca0d80811dea02ec84090cd007a4f84264922b0ccf0d7c8b74653863e016c05c8a9515262a3454385450c7213f4b5345b18b9e0a2a2c6cebd0b1a3c7a2bec8bb0afa070402d80b90b620a1c74f83d38d160f4a2d8c57d041e016c0ee457d841e070402d80b90cd215f40e08293022d168610786d1074e3ceca5c84a70a0a31d4b17457d83821c8c1af838d00b602e443b868b085110862108ab88a83016ca2380b884ab095405c451385a2063a265c5ab0b3a016c32e874f1bed11de451863908e72cac0108a7880af3a3c27484e300ae414c7fd802288e3174c36a444b820651ea20cc55b27ea132a20acec71a8e09c479443ffa46e0e92146c65301710536828828d029a1cac1469051124e0ffc4d4814d09fa25d447e84c710fa26744278851212e21247318deb16d10ffe828828d12ea27640a6428d829a008414683ff09fa10549a888ee882b1064010819b03ae076420a89168833151427e87d4882b43a447743ff87fe008448943ff87fe1054010814d122e4d8447743ff83ae07640c483fe882b053401081d703b243a4ac888ee829b05341b693fe834b1d5497a414d834a41442d881d703a616840ec87110cce0a1c20a814d05ae1c5c7e686d2882b10540a6c1672016053220ad0510e22074c0ec954705ad0e468288666834b0a348288667034a41440c788fc834b074c0eb82870c6a076416a86ab00420c8448b8e012a8202e40a684bf034a244c4a790c8834b3a3c0e981d7050e16c42d485a10e2e587c0d2431583ae074c225938b01710a1e143884701710a3682887108517149c9e942819d1e075c99d41dda84e07dc01d817e839b07040e68bec83a305bc0b6815707065ada0e6c0211569071e12393c90481071602d80b90e9e3b6a0bfc9bf051602e20afc2812429044e6c78e7f1caa3fe472d4111851a436c05c410d86aa482a074c39b0221039627e8473283d03160e681d10629030637686bb0a82576a05cc0e9017203040c780e90e060084982810c818302e40748021021a004400f80c1160e10642ae86fd278e11c2060c0e909fa2eec42888490042043400f80b926c203042ae93c11766330437e93c6818303a405c854709fa2eec4288849022657ec010810d003e25641b380c4817303a4010810d0666057c0608113123e007c0728a1706521d3c9968f3d179e02e49a78a3081cb03a4010810d018253c408940c1838a1f7c0748021021a052428283330182285c07286ab08ee03a4010810d0666057ca6d8021021a33e40ee40c181d2008408683330aa61c240af8cf9038e077427e817f10fa2c5c42788510dda107c85a884906be030432f86ab0e161b8431a92b683bb2c4c8598be0838f0ccca6d41c581d20084086815f095e007c67c8b1321662f843a480e900424c5c086415f81d200840e28e8500421d4c08640e982be03a408681dd293903a607481c7228629c20e3c15f033610520afc15f038e2a940748f3d02260e4446e8aa887230e440af950902be071c55280e91e7a044c4ec815f06662a621c8c15f038203a20e3c0e91e7a044c82681c70ea641cc3ef89fd07222a7c35a831f066e23b20afc15f154a144c538880b01d1144e5f180e882bf04340af81dda3fa03a20afd59114e103ce2a294d881d3057c552851314e24d8455480e926320722074c1dd155203a447480f283bb057c552868d26c229c2074c15f154a03cc074810d03ba2aa49b08a7103121d120eec0e90e920432074c57d02be2a944f881dd153e124c27e80e9109a433c804874115521a348978a708d1b5aa4079457d82be0dcc07981130eaa15f40c1844714e107760af8aa513e207743468a9d092a39ea346c15f06e603cc6be857d0abe19444c4457d8cf21d520eec0f303ba3b3c54e41dd82be2a9408689f1092a07743a7811283bb043427e85452802214442491cb142e) (q (ReplayFast.packedGroup 6 0x3b5c7178d551d3a26da188cdd51b760c446d642718c9609c475d8d3d1d2a38ac08189b68c9736346d78d131bb204144db42818906095406f847901d615f4314949b050205143fd8bbd0cba1754022448381be11e412a857d0c5219f407583df0c9619342e985d50b961fec7cc8ccb26623d043a994b30566120a2bed41b0b3e1fec01e88a087bf15f43a683df0ff61974a0d43df83ae1b5c2ab842309d60f7c265830901d20d0c1c686a9211e1b422bec0a30d262ef432e45618d865a12254c71117fa03a223cc67d13e20a5c06f80eb04aa0984254857d08f219743a68bd10dfa1564abc872109b2400c89244798cfa27c434986910fa214942bf8675287211e430b823f0ac11f4612a867d0d221a4c3a680eb01be12a413089f1052e075c533853721ee438453682811d221f42536c03f00865044442858f0fb5299e075867d0cea50e423c84cb0c2e1364276838d047e00fc0b949f18bae27c23e8c1ff11de27c22bec1d70dae155c8ef842309be0f7c2eb845d0612010c3e844a983ae00ec95d838d0aae12a42be901b0b69298623f847d09b24caa52ec65b08bd296e0088a8894b301f402c802294af00b409b4a538096420c87d4a49871a0d3a523c60d26b524e60108939152528d6526801113e908b63d5822c946317346d245f78bee58ba391c2e52b261c8a517c7db148a0e8c5234a2d85b61cfa514c2251ab5026e07f809a8cb32b1c5628abd1586196455f4a219d5a38c41718f3e845f32ac510822f1d41288611a8caa938b19f44e245fb8c9e17ec3884a1f85ca532a50cc67b0555285e0a08022942b4d845f84a1180222aaa485c67d12151dd60c48774940f06241b593ae85330a643ba4a058eaa1a4a4fec03b022927c62e8869093d300840088c3093cf175c0fd865493cb1d5476d41378b7a04da4f1c5bd07ee088a4f0c4350d1d1d5e87c865c84c7098c3ab40b384c602ca2d3c2630b4d277e1318d1e899b098c26641dd84c607720e3c263200d063613181c68173063405c415182a202e22cfc2630b3d275e92380b887c70f8c05c4441888202e2267c4cf0171274e9d980b888db11b405c4835906a02e24e6cbcd01710d961b280b880b7016c05c476f84c61dba4d2c9a5017125be131896e9393098c95749c3942202e24e0c26324ad094e131825290df098c43747c784c61f1a4dfc26326dd195e13186569373098c94e49b384c63d724d8c2631cb125a64b480b8935b2e3c05c49aba51a02e208fc11f0171180e30180b885130a2405c499da4de02e24cdd2650171023e04780b887df0fbc05c4999a74202e24c5d131017118fe31f80b89003200405c498997ea02e24c3d24d017125f67e180b892eb306c05c4967a56202e24b2cc470171256e88e80b892b32b5c05c495784c63a2a4aac26324e5254e1318dec92a3098c63746ad8d5a02e24a7c2631d2d25266d980b8928f098c5ef494584c63b424a1c2631b052506131933c927b098c6cf493184c645aa496d3bf0171161e2c380b88ebf098c3af47118e2202e2494c263226d248e131906a923b098c7b1491784c647ba48ad1ed0171241e131943091f753d405c48f984c6245247bd5cf017123d6afb80b891e723ec05c48f1aa9602e2477c2632a0523b6131952e91d34e6c05c47a784c61e9a12bc2570171096612c80b891cf098ca1148df84c64b3246bc263284d23561318d0c9197098c84048c984c64042457c263204105f60be80b885070a0c05c41e983d202e20f8c1f1017107fe13181fe84fb09f405c40b1816202e212ec25d017102a605480b883cf079c05c41f984c607e20fdc26303f507de13181f68c8f191c05c46558caa02e232ec2630cb902ee13180ba851f0a3c05c41eb83d602e2327c64f017107ce0f980b8850b0a1405c40a5814a02e2055c0ab0171096e12d80b88f43331c05c465b8cb602e21bdc37b017102be05780b880cb019405c47578a6a14bc29d8ed102d9105646f80b884ef016c05c84c9115d02ce12980b3071a31a20c3cd4704ee10520b8c159066a47840b89153027e0e940c3802284cb336c672826519751b263a387228b5f51743ab82690f423dd22d3c8d50b5d093e57a8b6f150e46145b940d180b602e42d380d10bb650c43649003049e22ec38b8e931192232c13a8e7f1e8e0e141838f689197016c05c8e9301c60c1c78748c981a2016c2ed824f28621b248018dcd0b4e034445d871700b6176c12780b91d2636541c283071ba922ee2d39312915b52ac00f8329144503462d3805b202202e445d80d10bae21b40fd9087007e36d43a7838b06c60cec25847c5915a479c3e288c79eaa1b7c7c248bb80b607dc00681f90b3a509c90082cf2a49169e02d90110ebe347c2d39427200e22ea2d3c05b0ebe404468f8db506c60ba41af916f22360e1c8e744b19a2e51742d382671c5a12c477f48bb9b6a016c05c88af910a0d8a456d1e71fee3c42448ca23002227ba2e2d0310b892216a2e85a704ea38e47ba84b11f15217e591835b1811217602d883f017121167be8ebb04e63c72421c06b1d71078ea5781e2907f39fc72282731cb50af674782bc8c3f3a3c30f43e39d1e0f8a032ce8f00c920e67478e50906b3a3cb20404d9d1e0132418ce8f12f9206e747889086cf3a3c1b342b99d1e0ae2184ce8f06111dde74787768eeb3a3c3ba480f9d1e) (ReplayFast.packedGroup 6 0x208c3f89599150e0d9480e8c91276209c655883cb2af5080e1c081a103071424010820304e227cc0c1939d14e6161455981590a52106e0c683532451080e2a783730d6e0caca19820321820d4c20d939d222221aa20dc7db2cd621fa0d0c74d00422adc1b9874d06560e04010842315d246348af8ad1111a4024867911111460d64405872d1402147420d81a129d22b8a211c3730e9a0cac1c08021273a28042118ae3201606e44518359235619f401083730fce2234409837d2b322a54648849909fe12446b686e701fe0fdc2ff92710889108e3a68021273a28041c0841b86e64444451832b06b21e521c0c74d0042007420d836915b61e040108adb0d6a14241c0441b8836402c3a68021003a2b6c0e181b913f229e41ac956d20e222e455787f12d0a566454683351be9106e28085550e9a008400e8adb08360dcc0c1847300422b2427f815928a619040a48aaf06562f149b4441b8042007456484ff0e9a2b6c0dc8a7906b255b483888b3155e2124735968487f719f4530401d98a60fec010801d2ad21124a348a0111b2280a1fdd6af003a55a4224946910d620cc4fa43eda166293a1e7c03d0ff90ed66078021159503ee07d8e108017002c007800d07690076b57801c879b23244f3845e834700ec2c7419782fe250414340cb8b4a166488c401d8196007476780f10146065c0518ecf084619d42ab81a3243a11749c5901b0cae158418a872a8347108c76780a30346427c2848def0aae237c01e803b08b63acc34587ac834714246f784230cea155c33786871f76118414389c10bba406c32b856101d1032e00e8ecf0aae032c8ab886881970074211841b0aae455c0d1801d1d9e55a42248499019643c460b41a3803a03c40518ecf032f195423682870aae108c4b380b1099e129c32a8fbb0bba14242b692950c5a19f42768839131205046d2823f25a5032e010846315a5030633b81d0803b155c8ab80c103460f3c00e80cb0aea55a40c78021032e30bc0bd802102a62ed43ce879f212e212443995d70caa23d45c04197aad200844d780c701e215b44e8847b182d032e06083cf21660072060c3cf004203c4ab485570ada15d48ab8b2d124e063c0608b2f13a22414b42814910d21aac361871309160f346e383a1019617fc4c480931bb204ce22b8690819713fc1fd40c1aad2155c8ab8971079e00845968575089200740c789250aa610c406086ed0b86032c44f85ff219e577c4c440c18d6a13e425784a10dda154c04980c10b86065c1f68203113e22a4452812b02660c7c8678837250e12cc33186610b7a25ec89c86990d3a0b0c90643cf803a55a462988bf0346031c00e9569092e0d548dc90090f4a1f9c45c95992b86432432a83cf11ea2a5a24bc1a3018e0074ab490f1158d0f3e8388ab8834755a42ab81a315ca00848ab8c2883470d6c00e855724a222dc45c87a30fe247fc8ab8abf26da118cacc8ab10caa23d4547401d8aae112400e9157115500762248c531146125c62995690892252c0a984490932031c07884310ada0d6c8d59307218a068c3f3888d0f1e20bc28e850f0de61bd43d288b90e5e197c331849b158a26a44d389d1185a13e447f801d16ca0f2c9d88b7f0c020ca41e786b9227201cc08d84b489370084934959905662a5432a955889332b440108c14892f120c2ab844922ae228a241c0c708f7122c2b5447985de23b2215c2df0e261b421f8d02f038e235c22f43e18be6257a1efccbb19fe09cc67243ab97e639746fc80f91a5d0c460f4828e84e3070c4f9418da436248485440a38cfa028c24c81c30cfa028c53087530e9a126423e842b08fe0f8484f938d03ae0634138831f06520c9c1ef8a1b16ea2ddc27f81b925a60eac57b812b12362dec0bd945e84e3063433e80a314c21d4c3a6909f271a1604138923907be11e41888b8116fe2ddc1f88af688f321a46068c1707e23052188c31108f626ea188c3111416294452783f182f61bb4af7825487bf27d455e8abb15120c4603390fe84e3008433e80a314c21d4c3a6909f0b0209c418883531f5609541ef88a306b22bc21efc35512e221ac23986ed0f950eae27692d30a36285a188c18d0cfa028c53087530e9a4e342c0824b0503219c4f78a03140213fc30386ed23e9063633e80a308fa10ac23f83e109da13640eb818d29364784011418d8cfa028c530874d08fa18c4292847f09da136484f828104e209540c68173062215f432e87570ba63d047cc431193e208fc32e8690831b19f4051849908fe11f4318842b03ae0f8412a8167031a0a4487b81231f42008c2ce803f07bd0a0612582718ff6095207dc0fb01f23c4a075cd711aaa09cc69e40a38cfa095423c8293052e037c07584670aea075c2be862909060a0421886d70aae108c0518d7d0c9a136427684eb09961a2c1a1838d004a267c0a2887704e216cc24b849b07560c4477781371dcd0eae7b98ebd0aea17246b78105093d0c462ba83111ad604dc1f883ab1a81126e33e829308f20a0421880df04aa15f4051868b052e193431481d70aae108c265834301d60e3424181451afa09c42d98d6d1ee23dec24d8ee8892f125c6b68ce91e62126c795449790ee125c76c8edd026e3b8224bc4971e5a3aa479b827f1ab5125e1888d59026e357a188c87107f21edc415849684e3376c13883111e3a))) (q (ReplayFast.packedGroup 6 0x125c1c5874904f2167c3fd908f08f5125e1af81cc881f07341af8475039a016c04c80f1029a46041c587490d161a1c13c824908f6125c2ad840f043233d482a829313a2168471f83bd0495103e57a8b73081e0f5224bc4970a0a129c314814d0ff613343b7865d297a4fd436e85d52c5e132415681411072171a24bc5050c52003484784cd2d6e1d5a23dc1cd06c6007cb3d84f50acd11d667c81cc84f307343a4827883bb077409844639252235c34741cd82ba07345f3801d17da2aac0088b19142a057455581cd17ce00745f68011163205ec04c8703211a19eca65836d17de1b644888255266507360ae81cd08c62fb43a3818f1555118e0ae846314222c62231c15d1556324c04c43a984aa28620e6c15d155607345f68011013203c431b41cd82ba2aac04c801d17ce02540e6867d1f9a5a0c5f58be50f22124431e41cd82ba2fa40ae801d17ce0264555912b14aa2c620dfc679057102660e68099037e057404491fb1631073604c81cd075206fc0ae825508c62fc4381836d2b124bba231c1bf02ba2aac008936116311126242921e875306fc224815d15562fb40088b190752118c5f3908d1429118e0ae81bf155621f442790970022594c58c4449838602621d4c099038605740df8aab17de154c04c8bed00222c640bd8153283e585c42780bf212e24d21b3cde926e63b6a0dfc0070133057451b805b06ce28241d4801d0ea628cc0df8a3b13e61fec3ed9397013228e41d18449148218e46ee83c11bad11263ed8a3b14720e8c02d8099088b35146eb43a986ce282451f801113e50d9e0ae8a3706ce29049e083671482057451b83a90ea228fa1b3c15d146e4c644f9818f13e6057451b801f21660d9c52142858e420a1438f41ab86ae0df43f387ef219e43d49c090c6830f032c0e8415d8042061c0ae8a7303562ad40c091bf156d06aeab4818780422ae40d58ab5030600841478aad003a2abc24881871f0506ae0108ab9004236140aec189035605720c3c0210222260a0aec02113e605742228ab508922abc5d88ab1091a061c55b84752a25061e01089f3088a2ad42248aaf02ba4234328855f15720d5c1b58a071f7a518c457893d030d11260ae82b300424a5c4998859156e1fc48a08ab906ae534a222c02113e60574159801d155e1fec04b8dbe82bb00844ac8ab903120dac4be841504aa1bac55b89c5199a431c558815d116e43d4b0281b915690a3e0888fcd051d10b65678ae710062bb2138c15304e10af60eb82bc81ff00ec07f40cb8b52032a211c02d13c506be06b81ae839b070c0e6441d8a9610721fec1d514b10fee2f1814c8777470c0a6439f83b21a8c07440c58aaa21fa039c0c500e50e0674886d286f7008459f4365890e0e7a06ec26901b903fe168879281eb121c1d180f501fe03e44718fd2851f04449cb81b906ca0a3c5b0853f0a4a50e40108adf2b8229ea1b2c28f0dda04449cb8183004200740dc8f83090e1fa453c428f822246b40c18021003a2b6c1478ae3090e3e0a147c1111721060e088948b03060444010837310d614248f289c7035a05640dc8a010aaa0d4c0c687da8307060c088948a8307007401089f9051e060c5de8a00851f00841ac811106e62ef4500956d1166212414785552d0a2d84355886709fe5552147c02117962802142c6f90df503d61fe80f5100d0a0605f83fa84e309c428b85150f0d09c62b488112601058ea0d828e8223007428481630aaa4e74088801b03a6075c97d8131a7160a12088c38106ca153c376813102c6402cb4286ab0aaa129c2848729003a15b41ab8271281e4f8486488b1216a1c2c140957d0c6a0594088899b0146022c5db42818aaa1424a07923f0a9e5a14355939d094e1d340108373003a15b428d91e1063e28c414087ff06f61a1c31f42718262058c2b6801d0e5214242aa8561293609c40a48a0f094e19041c6802307760f6c30584108777074421680e886f722c485a92710e150d960b18131201606e40a487132d0a1aac9ce85610e9a0dcc00e88a3004228044898373064e0c6cac282010ee60acc12a89c305522a54a0b898a84e3052400480130c8241749f3952282c704c4284874d00420dcc0b18913293609c440581c30b0a228c294903284e30dcc3a6816304e2444445142718e9a00840b18ae902620e044138021140213e42a48373064e054c48694bf05861dcc159837b152906862938f9a82c744441ab86ed02620e043a6802106e6007492888b1117242d43f8957d26ee21fc40587db2b322a4419a81e7190a0d94345824882630e0401081a10a9e04c40b186b509f21f5410190c114e5080e28481b902b2484c1a9818c82c7153c0108ab30d6e50cc8608353242621fa098c5090aaa16142aa8203070206842a785090e9a06e40b18131077641b438986ab04e20d64a198ccf0c6a05442114271804229cca19835313a5058e37680210f96118c1958a7282630d5c2b6874d0a1206841c0854f0372059c0b18271028e155410180f1004200749289433116a22e453988230fe256645438df506ca2ab44ed93030d422ac409880a302fd09c6355863506ae333a0b1c167028e06e410181a10a120e04010801d1996111453984232ada1a2c0b188b5298a10444118270888b1adc1958f58884706e410180f103420e04010801d14e60d64ab688b51172) (q (ReplayFast.packedGroup 6 0x7142ad84a708ae1134a5e9284823b10a40e2811d08b2114c096411d823a04c41a28429038a098c08e805b297a17ac81f812d89325334096411d8852098c0e28451066602041a2811d09c64194274863c89c7138c31ec00700b626e40b7838702e50cce67c816084c7001c02d85290a72049c1a18161026206dc13183331fb518e6040927c8c6318e47c5442980b610a431846399d8609cc7924631850e058c040805b081e18be00389b887d30fa46c3462d852604522f1cd6524ce34ea2f0c5432839171e02583f7005a2e5403645c38ca20712288cc8b0a22226214cc29b0531051e0a38a1683ff00ec2e881fe82430484a1245b985ca1cfa2dbc02700d10c4605583108b53378c13a8f8c8b43060c501459580420acc157858583062a5a1bbc377143515f60c4836b1d220af41a6451d890e14722b5cf8904e63b022b4c68d0e4d159e2e98687143d15965be80211525155e0e981d7050d154627784db137205ca2a5c67b06da1c0c4be805b27fe2004ab481c8832729342a2842f13ea080c0e48a0b02f64d540c9812b259511167df87390c460b92217c3ed149a2944101842e87db29444fa820314162ef41f642038406152c51a801d18aa46b43a684df0ff628bc2224203946a152c3ed855114a2080c5274551a3d628d22a5d68b14691506a4d833522a61c74324451d8aa2025492188890256204c7b0451b8e8653da26fc5b709bd145e41c8cfc8a2b142c206841109ca247217ec9eb05fa0262030ccdd00c217c4b12450f95ca280c2438adc89bf27d404b8abc86170ce4185447f8cfa03b423f430b82aa0c2c04c44d583ae098450f44d389b613ac205917a88f711ec51a406b9f1a3e0c7bc8e1f00d635da267ca012132280a265c5252d3513264dc840e896b0c8c04c44ad85fe0262251c1c9093f296c5be447b9e9212548fb44758c5e188c1434439922600844d4442fa6c221aa1ebc7fb13da284c88b8a0c872f0e5c47583d709fa10bc99188bc872f10bc1eb856509460e5c45e8021119e13f40a9883b109a507c9e088e4885f0f5c460801111790f5e1eb88cf004222f21ebc8e10ea2239400e88bd00b607143fd911711a506ce1eb81b3085e232411f84d2885f06cc21782e907ae129c96785350a6614c429189d704fa0d3a217c3d7008606cc26b84d283670f5c02184a7259e10e44f3847507ae129c2698439119210bc13e92cf03a612b441a80af00b6010c2ee853509c613540ba81c9036612b426f84e3074a018223ac3d7094e007496741b387fa17cc2ca81b2885f0f5c21c88c9094e10bc967443988721854123443989be135411d841081bb16e42f280dc885f14c429189d687af137c26a840a826f129c8e2403180621a2c34383d7085e3c0c09b8f0687af00c4133842f1e4604dc78f41dd80b60b440ee83371b9e0c0e1708d8c838b0f5c1818439038a016c26681310bae1974312805b08f611d224dcf1b04ce3bfa23ac05b02623b6c1c38474838b0c0c21c81c488f70e1476d447580b60d1c9f7933321c20bbc9198363259e12c221cc439226618a402d85d70cba3b7c45d44398c520f5c181805b08ea1d3c345865d0ba604b602d8f991bb61b7ca23838702590556207815502460b5404c4137887204da1ebc3d70c52016c9ea865d0bae0c0c13d447586061502217cf010d623c72210c421159212544fc44218926123c4fb43d780b60c0c08c8a5e81c7083c74080e31cf639542258d948707016c0ff833103f50d9e2a8854f15d90c961c282aa8607016c16bc0070ff509e618182d70131058602d82870262058438b8279064a1dbc1d3845908ae0cf60a48ca8846f08dc69c4279850e05842e9871700b609940988c710da21b3413c86a10d461164003894515f20e0c1a34325850e016c638813104ca058438b8325067a001c02d87fb0d86016c4e0872a867b174c9fa896120ca1332192c05b050e09940988c710a5214ec0038945064a115c654432586ce04c20b0c05b02c20e1c089833302c30a1c003813100b61fec326845708b2270434594410e9e1d243a9826518e23804210830505fe04ac4a281d1067a0e240b0816907d21d846d18363064a0f5a210c7fb01320b7c1f48d871371103e18282df013110062568121207d0f4e26c84dd00c10d9e3fd805a84f31334a7c42778c52175c32e41cd82ba2aaa04cc1cd06be07342f08098849f07dc0fc800d080102661278475039a016c13b87490e9e026448b8367068e4fbc45782791c7e11ea1b3c1cd049e0f4c02d4099849e073402d827706ce103c12781cd00b609dc1438687026211d404c80f1068e0a9c15590552b2e01f402c80ef1ce22722207c24f039a016c13b828702620cdca3843d384ee0d9e1c2811284ef0d9c74f424f87a6073413b833700b6093c48b89df038e21bc217424f849e073402d83d308ea058ca1d80812632217c0e6805b013203c43fd87fd0842423c00f424f8132073402d824f056209dc1c18f26849f11d40e68277066e093a1e9c1cd04ee0cdc23a83d3049f4c6412743d3839a09dc19b805b11ae103c1c383d2893309ec02d440f813207346f3805a84ef0264078840f100a0734a7081cd2632016c207891708ea0d7c989827908f6141432b855b22de44cc4578277092f36444df442f80b622142178276881f11d40e6805b013203c4207816329c2) (ReplayFast.packedGroup 6 0x194c04c41dd8ff6378a0ddc1dd1f15050eab4813d80c61c0c2b881c9027a1fec4e08cad02861164832864d0c8a3e8c3918941067e09ba0a1c13d04a624f4031870306da192401d849a827b018c0e4889b00c646fc97786d90db607240dd814301c61cac13b4063804215c4394819b040605641b78189132e597403180932506021c4bf8293053604f46ea8ddf1b5e0d743f18dbf0eb643ec689413d927a1fec199855120ce04f20ddc1d303ae09aa06bc0210b4101062e988d501ae0c5409894bd0bd618a40af865d0376098c13d82e704ca0d0436882f9071634ac345821303a2202431580410802417480b427b85e611c2132c8d501ae057c0dd9447006300c4077838522dd098e46a80d7026218a40af85d30cba06ec26084bf288e084e01882e708b906ee46a80d7026218a40af94470d0e174c32e801d09aa1d520afc8d501ae1c5ca234143839209ea06bc0d711aa050c74f40d78072035c328815e82c312ac13281d70c5203a20a1c8d50e2e035c63882650376050c0b041bb8e2e174c2d586250c8a251c25f86cc82c31c5c06b868b11aa06ec0a689c105f2058410941bb8e2e174c32e845911aa035c1328c7101d21a844a2826302c305840dd80ee84c71c5c2e9865d01d21a7c00e913c84270754b5182130dc9050e3b7845908ae169422694f881af174c0eb86290cba114422c80d70ace02044dc80d7003a001c3aa40d783ae0074040803911aa26e40a187df06120e7c06b866900722354368802f0afa0be42bb9313071a4b041318a9b15ee2a245bf90b31701035e46a86c30132342404089b903ae04ac30f80d721ca045a0a1c1d70b4a19dc1f086cd074e129c017814306820e6c156438f8eaa3a7a137c1c91d5507de01d88de822707fc48b8f7326e63e1401d81f7041e3c7c7bd826f0226043c70b87311ade00b44b9946d04d909be9b981ff1f0a3c7c13488051e05044e01d81f7041e245c0ff9373022639f473c8e7f1cf610dc73d80f1022e34b414d82930b8e295c727413d81fe250403f87fb003a00ec46f87d9027a0a2c8cc826f00d504f607f803b11be250403f938f0ff6007409e8167010615cc0e98917119211542ee8149078e185480b81b30a2a0f6c16d838f0eaa287209ec1590ff603fc01d813d122e232422a85dd25e6464c1e3413d81fe00ec46f894100fe1f643fd801d100a0a2c8cc826f1bd103fe14381630ff60074218893d138211e404089b90ffa09e4207803d067618c4075828b108a46643f6849b176220fc0b587d905361a4c3aa873f09d61b649c3881b081603fc23d8021027a041449d449b839220fa09ecf1b027a38ba24cc865188111e623c816285ab0b542564479908e020401984c9070f0e1c077443f8a0a4f8433f4429a63e1cda117cc2b184612141b4409b845e178a03cc079004e026a20cc8531f710e262fa952887071ef44b543818b4a16741a887a080eb00ac03a437989b64baa1a2c59f27c2058a192c247040e09240f781d107010b5e21f802112110b1e2d48f2684c724e419382af1e2d097e01088692b222b3a121c3272b150826563835b14e903360668005019d077679282751bc104b635f86c501d103be0778209009a0d7c0ee812d2796335404c412d825a03bc02d80810c5d0826077812d00b620fc02d8081000e25020eec35f1e5e0e22096c0ef00b60de40e2804d08ae10c47538e451cca39e44368f2f0712399c6968e7b17a6083c11d8e7d14ae0a7c74040ef80b6226c02d8cad195e038c026827b0bae07141738667068211741c480430705038e73f8e5b04ea3652065d2cf244a406a026c11d00b6071409680cb08f21164a8683630076013446f810f01dd013608e805b038a04b406580e326e621b4797805b08f207641a2804d1009038e34380e281df071422b91ce81c7032c02d811d038a04b423c84592a1a115c19287e481971d3c018c0ef00621a1c19d838506a6016c08e80e3119100c608e803101de1a2c0ee81c503b20b24395805b1192097c06541dd838a0ba402d88c90086076416482c70e56008c104824681df04740e2803104860bbc174805b025a175c31a81d906c612c434586290686077407487490ea61a1c1a28263058e0cec2da863901dd098e08e803105de016c0e2812d04860d8c258833b00620474177805b038a04b412183630962077416381d90bae18a407485250cea1d241a286870ea60d0c34582e90c6a098c077c2d70526001c02d80ef0ad207b410c81a311210f3654a8011174503be077838100120f3216bc363055a082c10389fd049604ec82c88ad2956107400f8a6884c7016c1b1825f0961090e2ad88c283bb0b24018c05b023a0714096891711da235c477820f19660cdca6687490ea60264123803106760a4c125838913fa06dca55801f0a2500c602d8d1703ba00c424d412d91aa1a8c17887172952245c20c411d823a090c09881630c521c5c0e285d3073e34ac1d3812d0931090e08e824304c6330c38b82ed27ed098e42e824380b60b5c02d8263050e31941ef8345068625bc1c3875309c60a5433e84290d12090c003858d108a03ac20687c089c71d3c02d8263050e047463283df068a0d0c4b786910b9a3ff481284998ab60cf2131c26308ae116408e85d30e2e0e14af1839f1a56113619e83a688531a241094333868a4192096c05b0686))))) (q (q (q (ReplayFast.packedGroup 6 0x44e01e88de819f0a1c75f82271efa0414066829304c9033675f8f21050e35c4015822701933c8470c8f7d08d203e402480cc817b0f9431540a78f4e09f203ac04900e902862e6839e80d3086c02587b080bf086c52940479e4235c40238f751efa0fcc01680bd00d203c402f8e19022a029c0508f8c814f35c40248f751efa0fcc0168f85081a1a4411a826d053e0a5433d87651ed23c145c6877900f609dc1ac80c8814301243448f8908d2078c13687650eda1dac3bc885b105a1f3c067824d0b22127415f807b09860dd41378f0480bf02f416e811280b308d41138f850f4e3afa023cd71008e02f403480a101e2340402c805f00ba072c75f80a7050d072e80e92cf06f233c202cccb90d21011e05e8069294e072c01e8f8d1e421a247c48f7d1ae202f40ea806901e20054023805919fa386408b846903c6085c7aa8327032a2de210bc38716f2070c0da893883c708c41138f551d7e253c13e962b1e09072e05e81138c5a05fa05eceed017a35c204fc09f05760014a6487cc817b02f410d8f20817b01a408980bd07ca072c7ba81e31f0a0fe47be41e38142407484a816283970fcc7be4113805a00ac0148f751d7e38e42ee902f2a6e0bbcafa40bd809601a4078806d0eda212c05e8f850846085c1118f751d7e16ec021902f1f160bdc5fd95f4817b03c47908a53022501a605080f1041e3c840348ebf02c602f47c286110c2a4ad47be8f750b9200dc6b883f31cfe043c70c804904da078c3b2876720621fdc1d684af039608f477690fb0225072e1688f5519b24c9c16940bd8bfe072c70c806902c60a1c0408f21014235c412280bd052a3e241f58f7504c700f405d40bd839638640348ebf00563c8410780bd2475072e03482dd02c501a605080f1039635c40348f8504c608e41a28eec80d335c4034817f1bba3c8410780a101e2185411d901d1dda3dd47be811507e60a6c3b18f890b261d92131c06902fe17fc3168246839735c40f3809903d60c44790820f014203c40e582c10f9a1da417c8f8504c63e320e5c0691bba07ac18880a101e2072c7aa823f04723e1477682f31759072e0f3832b013101a679080f10396079c03480991ae209ac1958f5484d7083c11f82391f0a3bb42f2804b2051072e6b8830d1f0a03c40e58f7508460dcc77641cb86ba0c3405080f1203a0f94907869104d6072c70c426b9f0a3c841078f151dda08e414a8277005209aa1b9c02d061a3e141fb835d1e42083c078869104ee0a8470c435d861a3c8405080f1068a3bb411c8f5506ea3da414f8690868b3e1410782010bca108c43882471eea1ee480e891710960f9417b86090b763e2a186cf21041e02840788615047642546b88eed1eea012c0168f8d0d123e247be90fb07e6420a089cf890d123e32034c0a102263c8410780f105821f343b4830d0c2a08ec84a8d711dda3dd4025802d00d10c3679080f1041e0b043e68769022607ac01d80a11f0a35c417cc07105e70f941fb83c51ee9044e790820f01e23afc1798f850b7e044c43a802b1ae1044e1798f85050e058c0408f21014202ec0898d71048a00f470c82951eea0fac7c442f382c63afc790820f014203c43088615256a3dd401b8d71022638647be83f304ef0afca46826c8227044c14341cb9e42083c05080f104ee0b043e687ab05e63afc0b181cb1eea35c45e08f850c2a4252179c2771e4203c410782c10f9a1da40f380991ae23df41318f8507f201c213bc0a1022605fc143803b12a9044e790820f01e20a6c7c482931dda207c6b840a181e23e347be80a11d7e35c401581131e420a1c11380a70d1209dc16ec10f1cfd09de7c48e19009211a4066c0690eca1dac818877910b61f3c5cd80cd0b220afc776835904df0a447b441138142058a053c02b1efa3e1434883f90b7e088c13740a1822610c40788d71014223247ba845f0f4e3e144bc82351e4102866b88f7d1f1a10c4078820f1e4209dc0ca80a1014e3dd41f9897900e23e143b28689047640c47c490fb1dd9029e0e980ad014e0b9c22a901b10c60b7421f42e78c2a33bc80b92f3027e417216ec01d123e0ade381875484ef00740bf845f0fc22c8402185dd122e1a44aac963f0b2e13540ca8a0482273c84057817f1f1a03c46b88115201a044c34482931f120996776879921f5044e10d827a81433df47c6843101e2026408980af0d5a37741078d7104c63e141fc80710ece1dac3b887cf056e0282131c689047e08ec7c48f551dda0c8428f4113886203c448b83f11eea117c6b8820f12f2044a0eec19513ea080c0ee82dc832b3e346b88f21032a04147be4195870e3d547908231000e09942ab874f0ea6098c02d8d0104ee0b9c6ee87fb032a007c2ad8a470a0a0d144d885a70bba07420caca6914d6154c70488a90f2e06540bd868285cf02340bf83871eaa3c841188373057e1f343b489770b6e3864025827b85263bb213bca27144a177c511426f852a3bb2135c7c511aa38e2132c00701de0e147b483871eaa3c843a7875304c6016c135826515de280ca0f82b1109e2a5c183830d216a3d1c7768433023a08ec463426581de06dc07783851ed2098c3a9874f04ca09ae578835b19f22a02132c6ed0efa0d6c53f42638e923e320eec021003a1d1c26f81dc82bf156428d87430dee43ac0af8021211a137c3fd83152a92) (q (ReplayFast.packedGroup 6 0x16c1c38e93115e125c04c81bb05c2068c13a8e2e839f06c4080c05b070e3a4c07f810101dd06c6081805b122e07142ad82130065040e2e180d102fe0cdc0d88343067e040c66141cb80b60d8c801888483631bf402d891703620d2c4578fbd0aba0d8c69a88848363016c07f82c683470c0c0dd418b84e6000a005c00b0187030c6ec410380b63a4c080c19502020c1c6e682751e1d040602d8195186e09d46ea40ff870a03ba07ec0ef1d09035e60980111575033e0c4836b069903360ab802281931944143409f8042161200bc02f288e1feca45809f005e076c0568017038a1594a238e9f010202ec01e86951f06103433e80d6815b00bca2387fb291600bc74f86290b9619740e29447002e027c3428f830ff6020446581db019a1c6c37e81d71a12341c2b280cf019202b473685f10dd2035ea4882d700422a32067c62906860cec4858d92819b09e419d87d70559027e00b94471d3e18a40eb8081005e071404f85cb0be602b4074809901921a8c19c88cb05bd027e74f82950d29005ea238e9f0c52075c040802f013e005c14a8207015a172c34a40ad8cba03a44658e26813f00bca238e9f010218a404c809f1196500c05682950d2a08f4050840e815b500c04c809f1d3e18a4209839f288e3a7c04c802f0102232c51087fb017603c401282450d0a35dc7c780691de100be32a86450c9a511c74f8d091a0e114422c81d7015a00bca0185770316033c066809f0131033e0eb8081052a081434a8023047a00e417e40cd802e00be32a94471d3e342468380ad005e0322056c343066500be32a944708a2116453184570c9a19143288635019e02b40178e9f003a341c1a081d7288e020406b818b019a0e6c3fe40d79d3e075c21885770cee0f847c18ec51aee3de47c7827f1de102b600e80ad1d0a15940e484a3079a004419e8327161a2a42067c655288e3a7c53184570c9a00740ed829307c220941489283019a02b40e48e48819b3a7ca2380810ffa045c98a8e9f03ae511c040808d021e1dd4a4d9395019a076c335856507aa05ec6c440cd852a0f846e240c98132235c04fd37500824bd204ec6ff275900ae8bf802b0e8e45fc98a802a80f70d4416d875480ef01dc03d82350c4d01ee03d821b1de21a24775407b9aee1a246b740779e4e3b5c6aa868910f10146a1f8f1f04223af2000c163000255a41ef8703260a014403b8371093501de33d87030ae20ab439f84db09de094ca9e40518cf60a1c0b1870301fe15c414b915d1a361cfc34884db0b9a01da000c57102c619ec143800105260a5c8ae805101fe1c0c68d873f09b60914308807793621b32028c287052e155c33d825d00a2016630884350b71014633d869080030a1c33d81630e52000c02c829100023c8c70d8eef0ad6091410786150c223dfc04e8431086e4ad47bb4001841e18640288e071bfa37fc13985e923061994000822d10f5014610780511dae3a541398ee901fa11a43ae82ba80a3014441440598aae19ec02c89e10e7501663a4867b2ad201648d881c880b34bbc3a4867b055a081c14385572ad213bc36c81b10936097425440479436120454440278cf61a4a001c02700063e24023819500b219ec21740598016009c023802103060164501406d8ab2146a02cc7471f1900ae06b83ec8017065473f8027008e00ac00581dd085d002e0018f890cf60084013804713fe009c023800b0042133a005c02b1f1a009c0018f89008e1a2433e86771efa0724010855713f612242428867061e142c005840d0b3e0ecc48b83510af900ae7c6802b00063e243448f2100ee3e12015c047039200ac0138047061e080c448802113fe3df421084850a1650644fd402b80b200ac01380470392080c010806d1e4201de11a8d7080db009c02389ff07ca10c44488d7112f201c47ba876707621ea43ed8bc11f523afc42781e71fba27cc35d914e80b33e3400180591f1100ae7c680031f1200ac02cc6891f0900ae013804710ce3df41fc8d70800b00ec00240279e4201b47be400585360a1a001c003000a3df402c802b0cbe011c348869304761e9c6b888c91bba53340808f7480070164015865f1dda3c8401380771ae2207c0018f6906ea3d5411f86908007000c002802b008e0a5c0fb817e800735c477680771efa016470c89d5139e188400180c91e0901de79080051efa00ac023810301fa068c6ee88df1c31009e7908f7d004e01b60828d70804f00ac00288c91eea3df479080590cbe27c40fd8d71004a0fcc52940059efa00146ee802702063c82013cd71000a37747be80590056009c0368eed1e42294c04f83e507e610c480e8f7480db01b4002807a80db00146ee8f7d00b2386403b84691ae23c8441e8ecb049900167be8059005609f47908f05000a386407e8b82800b35c40158f2104fa3c147be8059020a51dc15d8003000a1f343e487690b8a01b477683f91daa3e1203dc29302fd01660668e19041e00ac0238f210396078c7aa8d71009203e411a8059072e3e1413e895b0ba2557478282e91c72073c03d82511e8e00a406741e39e4208c46b841cb9ae23c840bf820f005608d410d8f851dda174412a8ba903f503360668d70819f1d643df40cd9e42083c11a821b1f0a3ad4776402b9ae23c84066828704f6033c06681631d7e089c7be81050056011c52983f31eea) (ReplayFast.packedGroup 6 0x15418e414f800e13e402382430c0201ce35c8072828702448f980d681db001c04880d701da162459440ed9302035a036c00701ae02444c7806c8123001c06b809122222ca2048c007157605ec60a80912246305a048c00701ae2aec2c0801d13020244606912b1489035e0038abb027a035c434817b02a64d8460b867b2c2e02fc1b68fbf02be03b2080c67b0e820ae401340ed800e035c4348abb027a050c3a08c15283e2134804817b02a648b4b0b8353017e0ea2036c36d0e8601b4ad885d30201027e09e809f0336066401091bf03022b4204fc007004221a40c480ed029e46fc04f8ad081db001c09e8021031a27dc569886906d61bbc05f80ed0122123421d88828333001c09e819926c221a20c6d1fd031906660108ad2831b001c12f413d800e304c0108ace813f001c04f8869004204f45699099159d04f60108acf027a2b34282815909fa0244a0f80e513b22144355815d109205246cc96b1220a40742ff8ac9060a59741b79283090a0cd4149821f008d04f601091e3159d027e0038021027a21a456691eb02b206e4284802115a6027c0c68353035904f600385550042240443481b902b2271ca298393013f00840888ad28123001c1da4047813e0084048804707aa001c04f802101222a5c1ab813d008e1594b3491fd247202fc4f78a8f0566123421d94d2827b027c010813d152a001c04f802101222a5c1ab804711ba159209ec09f00420244023841507a90246003809f00421b9409e83270daa2a44023856522fa057486b8090827b001c09e80470aca027c0108a95030229bc0cc86ab0d6a2a442828149232644142938a8d14ca27bc499897c8333001c04f804701ca159209ec007013e008454a80470aca2a1c35b80e4813f001c5448047093e159443e884d2012027c57b817b0d020db40a9819d017e19ec1f7813d02bf481c6c4409f800e011c24f8af718da1592023c007013e008428480471f622dfa023c007013e0084023815f000e027c01081b903322dd400e8b7720162decaec831f2c9d0666003809f0042142402391ad16fe0664adb900b0a522dec0d28af702b2106a0d2c0472166027a0ccc007013e008402391ad16fe06e40afd0b315ed011e003809f00422e044c28007013e00845c087030dca011c36a88f302be2dea023c007013e008400e8377170216045bc8747034a2dd45bb8b7f112a011c5bd8af7037206620d2c007003a027c0108b81034a2dac0d381c306ee52c4a288b7a834b06940d3c007013e00845c0914910c2050c47b8ff2834b001c04f80211702070c00381430a9504260788431012e042204fc007013e2a243a681a51e4e165462a41a5800e0074546809f235a2a2c37295b100da1b5415c81bf0d561434548409f800e069454a9569152e1bb454490c902a622d445b88230f46027c088828f1516100c8628281151d06965378007151255a454b832706ae0694088896c834b001c5448a95063e007454681a515225764545828f2ad22a5a0d2c007003a2a342aa8a890aea0c7c19c9685273a0cf417b900b137a0d540a9912104aa152c31f8131152e0a3c2d941a38d1604720cacf1d1aaa0fcc78d418b800e27a456240d7800e035a028c0070d161a1c0c582af1e3e1d54b2e92ef236218a4473829300a1062e00380210c6a15941e686e50a8a236c54b92ef23621a0436c80db0e5622444998a8c80a3014476b82291d29061e00387030dfa1d540194179821e3aaa09fc007034904ee0038636826b071c163411d9ef21fac6bb410386d609540c3897c81ff001c55e80110f5d03f6003801d0e8e1d3407e80f1003e10f44dd8183183e2af48598477037a046207ec0070e8e007401580971376044426f40ef804200743a3811115b903460ad90368187055c09f81728167069c963405b8e52001c561804123fa2532020c0212b222bbc19395748017074c0eb80c8800f001c0054033802e0132005c05b001600cc1c3811d00810136793818b1d89010617e82d50082058c01c859e806323243af89df1109002e07e81b70016016c02685db03f600248bf803301fe0344870916f11aa00c43a4838711920cf49698d2b0b16083410c8c990c2d0136005803100b623246cc804c8063016c0e38030809b00cc3a4838722fe016c005804d03f603f40db85d100160344119858a809b00ec01f804d0601002e1af944b018607bc005803b01de074c02d8931100a02cc0e882070549030e005803b00b6245c9b98943100a25043fd91e707d223e42d7836280171d243a9800a803f030c7be400b806207bc0e9800b03a20e1c523400b80b6074c0188103066201341a593d11d2207b41c68135001643dc8b782050fe60ab419280570d16218c00f84610b1e29a41eb90b3027504d63448324801700c40f681d3009a0d2c1c681791d224f4419890f722de040c02d82050fe60ab402b883910c60c941b1868b094252ac30a800b08c2143c21084990dda2b6453f8ae106ce0d92081c74f0062571c06841018e061112026c033009a03fc01882f105d2074c02d8d990a0a232409a861506490136026805b00620bbc0e588c90bba010c1e3955903a60882018c19506c6040c02d81a300620404163403180b6245c46b8337038a4c4c01882128347016c48b94ef049e125c19b8885009a4c4a0cac05b03620b1c0d88195039e))) (q (ReplayFast.packedGroup 6 0x3c041f98d5085e71aac66040798c2601e205acae5004207da051c0a30169030601e8162816b02d4060828685e306e4adb422f8d220a6c0bf4007800e08ba03dc00700f50bbe003838e85cf001c39e4209800e0822171c0070615080e003820285c3001c2174193800e064a16fc0070871073600381cc85bb001c4a542db800e196216bc00708e50b4e003894c8583001c50242bf800e1eba15cc00706590ade00395fe855f001c4b842ad800e24da152c00711550a0600388a284ff001c4da427b800e0f0a13bc00710d509be003888e84db001c270426b800e158a132c0071375097e0038b8684a7001c19c41c9800e0722128c0071345093e00388fc849b001c4664243800e249a116c007134108a60038c208447001c60c4221800e2caa10fc0071329085e0038a4e8427001c55f4211800e308a0fbc007185107d60038b2c83df001c61241e3800e30aa0eec0071861073e0038c2c8397001c60f41c7800e2b0a0e2c007157906fe0038ac4837b001c56341bb800e2fba0dbc00717d906c60038754835b001c4d741a5800e29d20ccc007165d06360038b3482d7001c58c4169800e2fc20afc007186502d605a80c12ac102d6060801d0cfa028c0bf80b51fda0f6428383e72c4d02d6051867d03a602d415480938476024a05ac01d0182028c0bf867d03a600ec28b801901be02d2060c0c10d161a14b418055003a3f341e0811c828f07540e9814190ee091402340c1a98a015400e8141018104ce1648a48818304cc0604141a03a1cc2099d4c500aa16cc39840c1814604c2030c1410ab6051c41a901880af001c00e80c100c2115c32880570eaa511a02bc0070086232448b80610ca2115c0c380c100ae00744f2838d067e0cd40af83250c2a406a030c0570fba015c0c6804702660a1c0c38169053601820b4c133007a05a4498883e80c314a429d803d0cfe0a1c14a838d00c221da0b4c13300ae03040cc818d030e14a429d803d0cfe011c143852f0a6a1a442e7816b0686045c0b481671b460b54a5c8feb0d3e1f7a0b5c691050e14bc29a838d06860bf413c811700c205ac2f98f3b2c5d063602b853902660a1c29785350a5206940c683410359063614a83430482091419a81670d1206320d6c0070332069400e8057018214e408781870a5214ec01e867f0a5e14d4348847d140a55647de86b30d7e12e482d82ac834b04cc41f419980ae01fc1e7413380ae01fc01e87fd1192245c02b803d030e14ec294838d0cfe057ca3a901a8183061c09988c903320a1c13080c10cf64bda0ccc1870baa191406041878aae115c18a415f82b6218a099c1330c8a19b4aac80570a7614e431985ab0b36423429785350a520d0c1a0873f09de057c48b88632035057e0b1803d078e057c43186ce82bf0b5413c8167107d04ce02b80c10bba173c1df95170719038e1648346818319ec50f4057800e007402b86510182038c15b815e81c704cc00e81870349030602b80c101c6057e0038917029e2e1c81f40e3818204cc0cc40c180ae005c02b85d502be038c80d861503a6030434a41a78bfa418a071c91700ae114c0af81d323261b0ca01872a80af069c48b804303a6057c09987e101c605fc08a808705ce406c2cb855b2326052443190e10252015a071c0e302660b1a071c007026600740d681c901c506b609987e1034e245c02181d302be06b48cc8b9d0b2e2354213901b0d1a4bca0d6c00702be00743aa867b2ab200020d3c13302c50666684819882bf04cc464815f034b52f40b185eb207d06664b18d07207d063697a809883031a2c056415f9192057a0a1c5570d42050c34b83d10d25050e00387150ea904ce0a18457003a06040e985dd031a04cc1a882db000e1d546f441338cee0604464860d02650636003870306121bf433b8a048303050c0afc01d030d050e22b814307be053e25381b32035050e22b844f08aa14f40038b87122e319209ece831c8a0b8c714410b800e1e32083c73101db103402a40638cf61c0c340836d04aa035c031933281af1a041b683ee8113001c044409f83ce0922049d4851e7217cc2e880e881231cac3fd406383ce1c441434001a28202440318021000255a45764091a282018c02a80210002299450094eb10b21fc4b2e832729860952036c335008d018e00091eb2282062a000ca65000255a402a8007132659741b780b704aa0a4c0318ac313fe2b8415984ff064e0dfc6718f191dae1f9c189915480a32314428400194ca015400080070aea1c240088203110221643c488511092213c85a8495132602fc27d81592bf6472c555849f10c62b043878c9b0866042c083808d04ea262a000c0070aea1c2402a84ff00420dc433d89dd0e0659747f78447238213544be81b5283e2144424913f039a3a442be881b03ea0144000405580da01540108ad32ad2027a036c06d00aa027c62a818302220acc793406d80aa008456886ed00da04f40c1801d1592153c1ab908b28c2236c3ff82b502ba18d447a804680db01542ba809e80ab001c06b8575157601b40c7809101ae1bf44798007157603b4522814310d205ec048891f182201b460b91ab0f1e20bc446817709f209c42f387870dea1bcc983835b0a9a0b444c8898d01260644095812f029e083c19a80550dc212cc2de927880ab13e413886ab0d720c0442082c30f66) (q (ReplayFast.packedGroup 6 0x6040834003803e00040018007073201f4012894111be065c075803d000a041478d8f2312e60a4c3fa82151b823b5a012c02507ca001c00f8001073201f40018f1d1ada0ac413489b91e0238dc14d8f7f05263ba402590fb0f6e1dac8304025800e007c000839900fa015401289411089009600f80250002001c1cc807d020a2504075402580020e6400381130329007e003802500ae007c08e8033005a015200fc02500ae001c00a9391003d0096003802500621a4c3488615002900c60038031050e009414a8215007e4e44023403f8102098a018c025000e00b496788c9122e140c07b895c805b041c9c887a6804b001c012801f006607846f44025807a40740d1401f80aa001c001801f003a0654139826905f200b401281e11d7100b60f08d3c803f01540038015041e000c08381950d1209cc00f800304e60154078803107e600b47bf8845047601a4774403180aa083c0788f711eee3ae430c823b1dce012c40f839523060084244805a804b001c1f981e11089007e69e823b0092043c6964007800e01540d3808b0006024c00f819507e609d46eb4007834e022c001809302c605fc06580f107ca0454083829b0ba21a4c30a81fb0526009400380fd1b7e377c02f8dae800f022c0b181a7020e1744065817f022a037c30a81fb007e0a6c34984d3062e0c24027873f0362367438480db08be007c1f2850b08164b4c4ef8031000e0dec010842c834f069c04581631192032c08a8615045d069e045816300ae4072056c60b00a9022e056808b0d163b6a056c08b026202b408392cf203a140c4648917082203de276886281bb149c31283510ead02b602b8106811702b4065808b022a0a6c34a408b815a032c083811500ae0a4c04540ad815a1a2c6bb40ad815a0154065811505261a2c30a8f271de2086c02340ad82ba0f9402b868b203a02b2065c58f0001029e07887fa8127355413a8d1280e3041c04980dd0366080c038808b0262232448b8335048d022e08a822f0baa1dec34386290cba037c37e87170e32022c0658115045e18a418a8379034e03a465886a90f8e07e41a194bd0a7901c604980dd036604541178107012603740d98203008e091480e81e700861a1cab780a707ca03c4038876b01ed080e02b89890caa2c840bf41b3820e06cc02b80ae836700541238245020e40749678503082213b40d9937305ea4bca0d9c015048a1a44083901d259e140c83185dd282600f433880e90cf606c4a2486bf1f79037608380010732163c0a09417020e163c1cc807d1126000c218805704fa06cc06e8f1f1dae3c7440c8ef881bb04147748f7b01ba3c020d9cd551a9235bc06e8d50819740740a04093820e024c0a081c30195064e17b82ea81ef1f3c07b82bb1e4503de3db87cf254a0aec76b40a79aaa35b46b98d510896344a049c10700020e642c7801d282d01266a48d731ada18ec68e403583623a1200ac0f1008e085c087822b0006005401a82330f4e029c0498689032601240d98d551c0e09dc77c40499ac6383c02480f683670cbc1188d1d070635420c9cd731e4608c47ab409381263c7207bce0f1df658e47ab40939ada08c47a8407789ba58ca029d633055100de00a8217008e00d411980a7021e4a6c01a8015008e08cc7e487a7015e029c2e8822b0aae17cc049868900a600dc277820309a5014e02380350466005411585570a16024a01bcfc904be06ccb194035802a011c1158035020e23240a7902f015e097c348901d259e01dc1bc85030bed00d600a803b2bba011c10b822b021e03c42e88fc90f4e029ca9b82e9015e00d434482d10aae000c023803700a635cc0c98f2280a7174400180f700a6407496784070c1641b4881820300f6132c27795c901d103de68e8d510d5e352201ac2e905a21744a9b8557000617cc04988250d120f9401b8203006a35cc7bb8f070c36095a01ac0531ad6347469185c1086e00d407b40538c32014c12b8e1304ef0124b1c42578b8210dc3fc897280a73bfc0298e04840706cc12f85d1259e41dc203906d2206410426581e585ca06c201bcf1d1c2a3c047c08e371e8a25ac34d811b0f7e1f4c1624015808e085c101810f04560a1c10a8295002a0ebc11282150be608ac00194b92c4a00dc1138ebb108637f201bc0031a7a35b40758d731aea35ac30c8437006e07940b39000802b011c10b820318f6043c1158287042a0ebc11282950be6155c001860f002a31e4075825d01d20936129905502ce58b451e40158be620941488081008e089c75d8dfd19763b040298eb9007a0052101c217021e011c1158287042a0ebc1128081052a17cc41282910006339c6728f1d1aaa381c79180531e3600f42e78015a0ee492c1298167002a58b41018256845721b434583ae844b09341128d5504563a8a112c231044a34f2126cd631d62089c78842179a5a396c0238227046a086c7228e7d1c9a3b5408b420380ae02ea0d1c287010202ea0c9c21b1ddd05760d187308197402c065410187b20152072c0570ca900ae4838604800300ac00082e10042280c23589fe8003000412681930202085a000c02113fe0004ac882768003080c01089ff0002450450080e523c61f6a072d41f10a2212427e81590e06080c89f815d01ca0524a4d86ab121e1d12180c50700a90bf65b08054821b054c08642f99dfe) (ReplayFast.packedGroup 6 0x1c2047c255069d00d62a384a7011e022406e817b024a037c32f867d0cee04ec01a8113090a272c497857b017e0154426884f0a06402440e90ef245a44d412a835307960d1c4cc825912ba0e24b174035822a00d206fc035011e0374092817b0112151c01080df027603f41a990e3245a06b4804884d0af6516c24280552706044a07ec08f0112037409280df027600d42a381150226121407e93cc822b000c4ba40fd82f6151c20b8485214215ec05f884f01fa0aaa089c0210225037e01a80dd02f615bc37491b524da0f9c06f84d90a4a14dc02a84fb17762134804922d06a60aac12a89b3022900d62ba81c9011e04942ba803482770084099d0b303ed04961b693ff023b4bbc36c800300c5037604780890aea008412180dd25de21f436c884f00c643bc26880f681bb0abc0108575011e02240d889d911ba107c0b583530cbe000c0108243100204ea047c0210006157406e8603011e1aac27e887d25c605aa06ed1bf000615d4010808f01ba0262089d0b3045103f6877825481ef008407f82d681e71c4434840eb8dd61bb4044800311e50376001819b10fa131c4288b4710921574179860281b7000c1a8817d0e49032e1258115000102ee02192cf203a1774a2480bb1cde1afc48f850303a6000c06d8173197e055c09280ca81b7010c2ee92cf203a512405d8e6f111602740e980db025a19c434840db8a06418a065c0b9004502ee7f280430bba512405bc0030c050276001828c812714c40a7845a8123169436082848117071424981c681130224010809103ba022c0e18be304d9022e000808b01120084048911103b9022e044802101220774045801d0396028c15282dd0502222428e8813039e55c425084f9074209fc284840b07964012048c08b05ba022400884fd26460a02045c36d01220224010956903ba022c0dd870305be13f41ce887d0646073c42892ef10921b6437393330bfe098417283b71f590246ab480890042062c1408153011606ec0bd81dd0a8e015427d857924c621344278851017e40248ad9097109248b41a9832325c2469c18c867b2afd022e04480212ad2077472b808b2ad20224010818b0502054c0bd922d033a0d4c05f868125de13ac36c90170c1e203a045c0892ad200840c5828102f607742a382df00aa13ec2bc884d10a240244248153245a498c1a980bf0cf60aac13091cb008e016419a83248113022414080912225022604482dd01164d84576408b81120b740df835502a60272044c09101162bb405195a3054a015424180890001024604982dd05be024414091ab109a02dc57681c90a223ea457480bb00aa0f9c9c1962081773ee42448adb236a0a9205bc0910502054c04982dd037e0d5c04ec183051e028c00e8055054a55dc56d409183722bb40da800101260b740df82df247259a415280bf091a10ec048884d1f524a5ca758ae915b601543a59084812359a405f836b06ae207486790c70a321bac93d897d00aa0acc048409b83860002049c1bf2ad22bb449f956915da06fc19381b5016e0004152848d2bda21643f88703298625f2048d59906fa011c19088310399022eac881be80eb027438840699eda3adc16c8f4280630974018405f84820a74149803907fa048c1a3404f9a6637ec730403f8922019c3038887216220343558789194a23a201bc28d03ce183401286c6805f142c02a402d83e6193c1434017802e0504284802d053e00da016c695002f005c04c802d026200748a28cd701460a1c3428fcd007e0f24a128a4b0855005e0168131003a45140518287009e00bc01880170d0a3f3401f8a4b0be64b2401c805a807f0a9c154836b15f9005e0168131003a4514051911115fa005c19a8141007e083202dc0e903a204ca027c64d0ff6193a024c3af14960852017c9c108d900b60278049005e00b2024c3e12806076c023402f809e015427f9315050e00bc0ec82df04de4ffc0d0835306d601248db808907220abc24780f2809304c4143810f009245a2016c1311d3e029405582870c9e00c407481d100b600b402f8a49059a008a02fc28700925482016c055050e011cad6802c80b700c407481311d3e029405583e301c606bc1298a9b008d013e0988e9f014a02ac143864f005e03c40188e6d009e043c02f861500b6504ca8b835307c5017e0238a9b03b6094c0ea9055041a142c0b3825f01d2513cb16952280b7083c30a8695009235e47ca8e211d9201d47c9404f9cda013c08b861502820a8434a404f808e045cafe81da80931a1414f8140807f0f849ef402d8c0e00b201bd3ef0b0500c614385a30b5a16ac3888131006e05e40184037806e11d41b682aa806f0a1c3238c710b36168c0b085ad0b561cac3128131006e00fc3458107079200f42aa8956807f00dca458030806f0a1c32182ef0c8d00c614381310b5616b42d180910c8d00b66c08dc91d990096143800304b9005e1248047013608dc6558a291a7d005602b8b9e800f13f427c8ae6800b396c69682351cf9000e0038003000a00f422b85b30baa0f2425385030ff625444a980bb00fe020c00a84ed09ca0f6c20280dd1246379425d84bd099a19743118695006e005c0cf9372802f103c13c8335059d00560038003000a115c3fd85b30792140c4ae83bd0f4e005400b401f83de008457040058006001c0ae8055005a)))) (q (q (ReplayFast.packedGroup 6 0x3ea039c009006e00fc0238011005602242578049aad20ca4039403f82f2027a01bc31f0012004419a8047006e022401f8747000a05942bf804900e6064c2908ff102fa4d4a039c0110146017c00d80732166099489580b480e700440108199031a4d5c07586bc809313ac1808167032e01542f78561259e58b201fc0090022017c19a8047001e0c0417e8fcd229a149c0b3803f015a057402486c900e64294b1687350e221a4a039c1f1259e0ba444584d30851012602f8009066a004418080471f9a00fc0ae80ad05fa149c007804903e24b3c174888b09a61aa43888e22809300240088301066a011c7e6914d007e0bf4291856d03b609342f79632807f03b402a92cf26a500de0088009005715643a682fc801300dc0a48037002241b436187130a021554507800903ce017c00e83f5001e0544388860d1205002600880370aaa1404023833d0292283c01583f5001207c4024403780be006c0088021006e066427b80a3003a07d4110848b012a0e8c92d880718ce1aac033812b187a00fc023403781aa011c303805f00ce00dc04480f70d6a5a1c241807281ef004400e80a300420da43c1821081ab00dc044805f00220084051801d007e04ac06a83692486084206ac4ff02f613ca01fc1e7066a161c12440378022007402f8011004200dc023806701aa1e0c051874d007e084206ac0470c0e004461e802100220354329822909fe1aac048d5810dc100de02f8011001e15643a6809d187a02449a580371c150356005821e80e7004401080a300e5017e008809b00bd01ce00e822280bf01cc00081170022402c001814b066a079c124805f0b0d01ce8b6801080570074008401ba2220042007c01b001e320418a401181ee0264039808900561ad42a68011000a011c19a92ff000604ac0f3892a802303dc04c8073011200ac35a84f9000600447d488511092575c07f4011802203dc04c80730112008411382d2802303dc04c8073011200ac35a84f901aa00bc010810b02b2004412880fd29360dac91c834903de05148f0800302e6011c12a854b12fa274c0f8831f23a6057c0d886eb05860bb476989190886107444684a51e1a172433187ba81ff1b8402385ff021103f60b8814a81ab01cc044802b09ee33b404c80ff01fa0014023800300e6022401586b50a9a12bc0f3833511ea035423240ff81fa0014023800300e6022401584f719da17fc084809880b70954016805a81fb000c039808900561ad427b8ced01fa3ea442888490dc202642ff86070212011a07ec003005613dc039808919da153401081b701fe011c08485ff01f9042619a809e81ff008401584f700e6022467681b70006153430380fd845a1ad4a4d854b02be0d84a5d82e70c6a05644c3834881ef0e7401540e782b249da039d1bf000600ac07b807300223ea44278fdd29361bf412a809d035a06bc016855711ea261c023800501e2085c08780a501ce008c0ad80fd0386023404782c91b8e0aa4319820b01d103f625786ab0d820beca22958d005e05ca046c525257101ce01584f90042057c07b81a705a60b9c0bd91ab260e05dc3c38271111a1e3c30e86f3005613e416880030a9a02740d788f5011a011c0c891d3065204bc03940f7831e00ac27c854d004200447d4884f1fba46840b5921902d1039e01584f50a9a008407b92190451035e0ad81c8806b42cc044402b804200d40f1802b0042035c116811d031d035e07382d30a0a008448f80892166057c1b6870301ae1502073c505004208b40ac80e723c2526c1a440e781fe11ba015c021006a078c01582d301fa011c0ac85730a0a129cb34836b03fa039ca9e821481fb03f407fc00312b103f648f81b1008e00140da81590ae614142538021045a59a41b5949b01ce0e94a9e908f01fa03fc15881088057011c0028021006a078c0ec80890056089e06b90b302bd035e001854a8057076401081b70572144c977867b06da1b6406b81fd04a60b8c9fa802a83b3157448f81d8842f000c0cf820d815e06fa01ac011004200d40928b4684071bf406f825511ea5992024c049044907ee2ba851283f3125400f411f823e015209ec03d0c91048e09e812326c507de1fa80ab0001065614384570261052e02380059cb634b4002821b1c9902060408c8080bb0eac08b40059cb6083c00281951a5a529c02e85f3044e052c72241959a5a08c4733414b8ba254dc3cd811881cb1a4407280ec802b1f8400a8654808b4f840a5940f032a01120f9c003015e03620f0c5d90339072609d84f0823300bc0b740f181e20722000c1190001045e08b8000815f02bc000410f821e0002052c0a5000102ae0558000836b06d40004037800600da03cc26700f107760eb829883b3000c14441cf822206c20e6c543089103d62a480f483970af406741c3800626aa0dfc003125900d600880348127148c04941bb80060e020dcc1892c9506ce0018a5c835f000c4ce41ad800625220d3c0030829068e00188f08173000c05c419f8006196a0cec3e5078d015620880548337102402a4197881601520cac3b900a9062e1d880548307101c02a417d880a01520bcc61500a905861d9805482bb183c02a41578a06015209dc3dd00a9047e1ed8054822b053407441138006259207ec00f12d101962ab806481bf000c08f40dd841e3a147338239047e) (q (ReplayFast.packedGroup 6 0xec103804680770d4c0ea8029000200c40748047040a09541a381d1059a04f4098403585ca28b2014c5d525ed009e14383c90261006e12a8130802b00040b1401382c60a1c01e808080230e340e04001809600040098015011202642ee8043002240bc0a781d3004e01c435b8029033a156c8b28061006a1a5c34881b10ae21ccc00d906f01a202bc5a8804e806b004c81780010bba010c014819d03a601c4013916500c20054025855b006a00440a784d722a6014401d81b100f61a2400d827d015e113c3e1870101e202cc02c401b8036032c36c906e8077022451580988053004c8178179002600040388035004e012c2ee8043002200540a781d300aa139409d869701ca06c403d8673221600a43e1803b02fd01c632a8000804f000432a8013002a41e436884b721c200042ad804b0bba010c008814f004e4b94028906f00df032c1cc80ae80a315cc29580f1015e1182013c1d300a202bc0548835004e48dc078405183a61f7404380d8803700d400d84608097007400040298fba049c41a401b884a0452000c5dd008600040088013205e006c11f8239259e155410780710b05006e009902f0bba010c1fa8179002617740218011002a02241fa801b1fca026435b83231eb1006e00d817280030004009902f0bba010c1fa92cf095e005404480990022083c35b8085065605e400d80bb0472059c03880511c7a35dc77890e10052012c7a5806f02361d9c3c5809e81773d647f28172810b004c00a808901322764049405180e23e42000c013205e00540448099041e01441918085047208fc038800105061a5a042c6b702da3f94739405180260264817805106560372028c08b1cf5005601b80ba8027002496780130aaa064c0f380470292177402183f502ae074c0b980150186008c12d805104321b8c344868b055201f40434051a94e006a009c05103a600242ee804307ea4b3c0a480d5036a02ec0f3804702b2055c12f814f02e60ba40c983ff0a52039c0d88085190235dc7938013043603e4a9e8e0281ab056408c405183ce052c00492cf0292177402183f502ae02ec0f381d300a217fc08f805509d64b4c0c9852701aa371c07940518112079c02380fd00a20b4c2a5804080a313f4028941e81fb024c27e91f1283d03ee17481a1032503de3a380a301d603bc0888487016903ae04784870129036e363919881b34b0c011403b84fa00ea06ad5dd0efd021e0bf808701950026a4d81e70086279c00480d50152096c0bf40d58bba010c00881d30046056c0b7953702e9002600e80430bba004406a800904be053c07881890f8603640d480ca81b305640c484e706960ba40b940d583ce02bc02189e71259005602185dd0022056c8c9814905ee05ca004c5dd03a6074400486fd0e06079c02189e7003a02b40d886968013149c0f380430bba0674023800900ce464c17b83291ac500260578014800f00240034079801201e2045c0090115034e00482088193002416d40c580120ab2058c00910ad0286004824e813f002409c40958012084a049c009038d02460048aea811f00240e2407580122b02039c009037901960048aee80bf00240d2403b8536032a01ac05f0b4a00dc30683a7006a3f241714035806a117a01bc03b00ca01cc306803680e701940cf803b0b4a1664069817e80cb00ec0cf80030162166400e855f034605343da91af026e050c33f85050cee1a4430685f326f23f24023825319a1017e33b8690807700742af819f0006053401d81bb2332023490080db0fc20a2c0f983bf0bba173c054816101921a44ab0805383ba00fc024c0f11cf500ee0cf814d007601240d980d9084a04b40f0804302c501260cf80490d2219c40cf8049000602c4057855f003a053409686970e2a1a44001814d04aa069c089834f068e2924078812105460a7c1e992e48093000c058803b033e05342e6835121961a2402480a1025a06743f6808e8093067c643404584ba53ea01fc48b03f100ee01f815d026e00ec05081150d3e067c00e8179005e053401b8003016202a4057895b008a05f43bb80f102950116017804704fa1fb40cb813b106a04a40a58167044900fe0cf814d0d2219c40968003007e0954064403f800600fc05880af033e1a5c38a801d0abe0534049802f0cfe03b402a844f09ca04ec29e883502420614078816e807f067c11780ca8077157c0cf937103164a6201bc19f036600d68178162804f488c2964011805e14140ce4009802255a4004809903f60042010c03b190100260018011003a002200dc4ed00a900260088027006e002413287472819002600d8021006e08840048011005600d201bc009002200ac044802700be003c051826b0036008403281f5006e155419e85612d0a3f3436583a11b8e1aac3a395710d22063440b863501d6229c3854037802200240158089006e00fc0248046804f002405685ff002200ac044805f001e01cc022805309f21ad4032809104ca1d1c03a802680cb017c00880a3001200ac0448021225655a409940538022028c010870d04210116004815d015a00dc01f801100be003c180856d094e155402285611f9a1c4407480651b8e1d1c12e8c8100fa1b740294073801202b401b803f0022028c02f800f0602006c010822103ea121c039887f018a01142b0871100ca35b4640807d04f6) (ReplayFast.packedGroup 6 0x1c15982b5008e079c0f580990d6e1aec0448103016e15749b0887e802b1aac00381250006006415a804703ce026435b86bb0112005404840198012049400186ab09fa15d400c835301be095404481b12bf61ad478b809901f60242006c00d2d7100660048007024a0df43f78d7b21ea4a5c132400d8d5615d400c8099024a06b40018007001a03c415b800500d90036004800704aa04c4006802d04be003c06781592226040c1a4853303a2050482a85f91349006635b81ad011100360048019001a3202012c1790211001e0038025004e05e40a540278006009400380ed0002001472d8d2d1cfa391483a8bc0804b000c01380290062000401281408063009c0038e788053001c73c80090b9e07da012c007004a0a8408b4027800e39ec00383f31a590096004802903ed006e20c934c800f001c00180a1004e001c00d8073036a4d8402f40158aba02da003c015000e000c2a5801b0aea06c401288f51316079c32380ab28060cd47d392c100b5009600380890036507c4288849002a000c2a58575036213f412a802d064e011c37385ff0c0e051c07686950002371c0a0829f01c5001e0048015003615d4001809d035a247c47a80011fc2001c19380470af2214442486e70bfe181c076401d909e2054426881d1396565432f83cb0d22066c31a83a10399006e04d801500360c9c0da82d3003a022400191bf123e0194003958323560c6c44682012d6217fc10e8024803b00240da82d302a6006c1aa8327057e448400e854b00c9007639480408037026c0494015802a026c001801b029a009c0188089003a06b2018c0990e121adc0d88f91020e545400085d920f20e7c09f401d8002041a00ac0030132053412a84b5003a0054013c67b00c61b64a65401d84aa06bc04e81ad021e256c000823b253601aa00ac09b000602240d886b7002a3d6c7c880ab02ce173436786a311164bd200dc09b01321a0400e801b0111007633b81af013a06b4348860d1f91006e38486b7074e00f200acf0b1aee3c9c03c8de28013007400180150caa1a5c004801b036100964d68046803719ec00a80031311005600e8009004a06c400d8371004a1a2c0018031003a00240d885570d12005402380271ada019c056815d00f6011401a4031804a1a2c2ab801b0d12007400481b1004e2ec41b8803f015a057403d8c87006900966bb80271f0604147934015802a0cd40a680030c22040c00dc0090112007400d8026802b0024013801d002a022400dc04901e200140238179092a031200acbb10312005400d81d307760fec64180bd0516060432a401b807200dc00a81890ae6006c012869300661914018845908a221b4306857680630074013803f1ab9009600d80370072005400e80270d16009401f8844804b00eca66868b003a00243d381ff03da0b048d88931088d006e01b801d001200c400d802504fa59740d84025803a00dc01c801b0caa002401282868077007400480570002006c0ca802584ba009201cc5d10b9a172c2e78155081e0a2c22f8039039500de2f686850aae00dc2d881d0806f1a2401b85d1006625f201bc6850aae1a246e3897d0372013416382c903fd00960d881e5220d00560bc815d015a062400e8009002a0dac4ee870707de074450f87df037206c41648463006500560bc815d015a1a24342855703a2155c6e3897d03720b2409a8032801703c40624009803a000c0cf8015015200dc4e6800b004e002434895610ce219dc36380db06a2070c145802d00a60582004c003033e005401b89cd0abe002400e819f004e0094021860d015a36e401d80468087067c005803701b616c41a840098012079c13e844108b60a2c0468bfb069d00f60d88f908063195400a40278006195410640238602065a00ac01508bd006e32a86928023006c00083af0021006e008820f00520004018801b004e008c81c83f5094e00f402181d501d2012c02784e900ed013e253820f20ee097c1298c7680971a9434f827905aa12f48c98252808705f40c180010062334c0ed868b0aae0a1c074807b04b6010c27881e50d3e5124392404399a613bc06b80cc807b009c014802307ea02b2011c01b0022083c014800100461e6c6dc865502c602bc01dc03f00ce35b2011c001032a061c013801b002200a4018818302fa00ec05680e90caa058c34980af089e115403d867f007a15cc6698293004500f6278853d03ca1a7c900403b895602b407440278022000401e804302c61a2c0ed401b803a006c008802900021314056868b01820fd200dc001002200a400e801b1f9a40e402181da8037004410780290002006c00e803101d21a2c0b19511044a1584129401b83ae155c013868b1f99004600888fb00220004023801b032a0a5c037401b80020504014803b052e006c065403b828200a4098801b807a012a008c0010086006c01d8047053a000402182910062081c10280290002009c09881d5002201fc0528083004615b42aa8576804703c402e4011805207540748023059a0042025c3f502f1010e01e81310526032a00dc0010062011c103801b04aa00a40ea80e9032a0aac03e83fd1902043c1a3839f0596048c04c401b8002006a01dc03b008e0dac1038029000200c40ea80e912fa000435386a100d2026417f823d1e323dac6b48f671d6e3d941fc81de8077))) (q (ReplayFast.packedGroup 4 0x1784047400b8012001404780930a86105c000802f0006213c40a966906d6095447d80bf122a3b5400e4001800e00140008049247202540048005011e000404980070092215400d40018012001c0018125000a01cc04780a3012a002c3a680010112003403a855520160bc405880d31041003607a96608017002400280a3012a023c0038fcd1e6a03d403a40018012001c00880010d0e004a002c00b011206bc004800f000a011c0068125177a01940018007035a079c0f4809919020cac05c81a705862434169400f977a001c0d380f080170054003800d0016011c15a800f000e011c15a8009000e3c9c07b8f1c801f00240028255000e003c078857306d659a491c8159019e02fc070801f0a661c1400b85fb0f0a00ba00bc009050e00840bf40158012003400380a7056636fc793809701de0afa005c009000e003c12a8019050e193c081800d002a002c013802480171c240068125000e073c00b800a804f04940038065055e028c24180b4802b049400a40198012001c007812503d6079c081801581320cac35b80150a9e1bc408682ae802b0024a3e8264801b0c9c00484fd000e0494006889721ea4a5cad385791f5209941b480890a7e2274001809d035a06fc48f80b706a6080caa1400d89fa4f8c00696b909fa00540d581d30d56) (q (ReplayFast.packedGroup 2 0x22c05180ea80030014003800100060254051810108fe0122001c0090002001c0018125000a01cc047800b0092017c01580c701122bcc32f8011001a55ec1e58022801b001c09280050016017c0008049005602244688072801744440028125001a003c32f800a801f002423381a70191003600480050126) (ReplayFast.packedGroup 0 0x40048005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40060 : (runProg 6 (evenMask 217) (s40060,get4 s40060 0) p40060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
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
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [18, 23] [40] 0 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h27 h30 h60 h64 h68 h76 h78 h87 h88 h91 h93 h94 h104 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s40060 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,(R Z4766 u78 78),Z936,Z936⟩,⟨Z1862,Z5638,Z1862,Z1862⟩,⟨(R u60 Z2636 60),Z7091,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3825,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1131,(R Z5071 u78 78),Z1131,Z1131⟩,⟨Z2048,(R Z6016 u68 68),Z2048,Z2048⟩,⟨(R u87 Z2831 87),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z366,(R Z4154 u78 78),Z366,Z366⟩,⟨(R Z1356 u94 94),Z5203,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2269 107),(R (R Z6588 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3145 109),(R (R (R Z7599 u30 30) u94 94) u104 104),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u45 Z631 45),Z4452,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1657,Z5381,Z1657,Z1657⟩,⟨Z2480,(R (R Z6877 u64 64) u68 68),Z2480,Z2480⟩,⟨Z3390,(R (R (R Z7785 u30 30) u94 94) u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3683,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,Z4793,Z998,Z998⟩,⟨Z1913,Z5767,Z1913,Z1913⟩,⟨(R u49 Z2694 49),(R Z7151 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z271,Z3874,Z271,Z271⟩,⟨(R u87 Z1193 87),(R Z5095 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6156,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2924 113),(R Z7424 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4196,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1414 27),Z5241,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2313 109),(R (R Z6747 u64 64) u68 68),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3207 u94 94),(R (R (R Z7656 u30 30) u88 88) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R Z748 u16 16),Z4570,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1731,Z5407,Z1731,Z1731⟩,⟨(R u113 Z2510 113),(R (R Z6937 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1036 u68 68) u88 88),Z4836,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z1964,Z5809,Z1964,Z1964⟩,⟨(R Z2758 u56 56),(R (R Z7295 u16 16) u88 88),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z304,Z3983,Z304,Z304⟩,⟨(R Z1227 u56 56),(R Z5151 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2201,(R Z6328 u104 104),Z2201,Z2201⟩,⟨Z2979,(R (R Z7458 u30 30) u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z489 76),Z4245,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1507 93),Z5287,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2330 45),(R Z6790 u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u120 Z3292 120),(R (R Z7688 u30 30) u94 94),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u76 Z820 76),Z4624,(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1778,Z5472,Z1778,Z1778⟩,⟨(R u49 Z2528 49),(R Z6974 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3524⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3771,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z4883,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R Z1993 u104 104),Z5862,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2801,(R (R Z7341 u16 16) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u87 Z340 87),Z4031,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1323,(R Z5173 u78 78),Z1323,Z1323⟩,⟨(R u107 Z2233 107),(R Z6456 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z7509 u88 88),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u76 Z592 76),Z4332,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u93 Z1601 93),Z5320,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2381 u78 78),(R (R (R Z6828 u64 64) u68 68) u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3325,(R Z7748 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z906,Z4706,Z906,Z906⟩,⟨(R u107 Z1828 107),Z5502,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),(R (R Z7007 u30 30) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z972,Z4771,Z972,Z972⟩,⟨(R Z1884 u104 104),Z5646,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R Z2651 u56 56),(R (R Z7112 u88 88) u104 104),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),Z3837,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1144 u88 88),(R Z5078 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2054,Z6052,Z2054,Z2054⟩,⟨(R u120 Z2871 120),(R (R Z7386 u16 16) u104 104),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4164 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u27 Z1362 27),Z5212,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R (R Z6600 u30 30) u64 64) u94 94),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3158,(R (R Z7603 u30 30) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4466,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1672 u88 88) u94 94),Z5385,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R Z2485 u104 104),Z6899,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3399,(R (R Z7791 u30 30) u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1002,Z4800,Z1002,Z1002⟩,⟨(R u109 Z1930 109),Z5773,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z283,Z3878,Z283,Z283⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5101 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6236 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2942,(R Z7429 u88 88),Z2942,Z2942⟩⟩,⟨⟨Z455,Z4216,Z455,Z455⟩,⟨(R u60 (R u27 Z1422 27) 60),Z5268,(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u109 Z2317 109),(R (R (R Z6767 u16 16) u68 68) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3211,(R Z7663 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z758,Z4582,Z758,Z758⟩,⟨Z1749,Z5433,Z1749,Z1749⟩,⟨(R u113 Z2514 113),Z6944,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3739,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1041 u68 68) u88 88),Z4861,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z1968,Z5826,Z1968,Z1968⟩,⟨Z2769,(R (R Z7306 u16 16) u64 64),Z2769,Z2769⟩⟩,⟨⟨(R Z321 u23 23),Z4000,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u93 Z1287 93),(R Z5157 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2205,(R Z6348 u64 64),Z2205,Z2205⟩,⟨Z2991,(R Z7467 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z501 76),Z4249,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R u93 Z1514 93) u94 94),Z5293,(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u45 Z2334 45),(R (R (R Z6797 u30 30) u68 68) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u120 Z3299 120),(R (R Z7703 u30 30) u94 94),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R Z827 u78 78),Z4644,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1782,Z5479,Z1782,Z1782⟩,⟨(R u49 Z2532 49),(R Z6978 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3545⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3794,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1099,Z4896,Z1099,Z1099⟩,⟨Z2006,(R Z5960 u68 68),Z2006,Z2006⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z7354 u16 16),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z344,Z4046,Z344,Z344⟩,⟨Z1335,(R Z5181 u78 78),Z1335,Z1335⟩,⟨(R u107 Z2237 107),(R (R Z6470 u88 88) u104 104),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7533 u30 30) u94 94) u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u76 Z604 76),Z4350,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1608,Z5326,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z6848 u30 30) u68 68) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3353,(R (R Z7772 u30 30) u94 94),Z3353,Z3353⟩⟩,⟨⟨Z921,Z4731,Z921,Z921⟩,⟨Z1840,Z5610,Z1840,Z1840⟩,⟨(R u49 Z2588 49),(R Z7021 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z990,Z4779,Z990,Z990⟩,⟨(R (R Z1888 u68 68) u104 104),Z5755,(R (R Z1888 u68 68) u104 104),(R (R Z1888 u68 68) u104 104)⟩,⟨(R u120 Z2667 120),(R Z7131 u104 104),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z258,Z3860,Z258,Z258⟩,⟨(R u87 Z1185 87),(R Z5082 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2062,(R (R Z6068 u30 30) u94 94),Z2062,Z2062⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z7399 u88 88),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4172 u78 78),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u27 Z1371 27),Z5216,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2301 45),(R (R Z6719 u68 68) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R Z7643 u30 30) u88 88) u94 94),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4555,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1677 u88 88) u94 94),Z5391,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R u49 Z2495 49),(R Z6919 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3452,(R (R (R Z7796 u30 30) u64 64) u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1006,Z4808,Z1006,Z1006⟩,⟨Z1943,Z5781,Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R (R Z7237 u64 64) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z292,Z3882,Z292,Z292⟩,⟨Z1213,(R Z5120 u78 78),Z1213,Z1213⟩,⟨Z2175,(R Z6285 u16 16),Z2175,Z2175⟩,⟨Z2952,(R (R Z7444 u30 30) u94 94),Z2952,Z2952⟩⟩,⟨⟨Z476,Z4229,Z476,Z476⟩,⟨Z1450,Z5272,Z1450,Z1450⟩,⟨(R u109 Z2322 109),(R (R Z6774 u16 16) u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3238,(R (R Z7673 u88 88) u104 104),Z3238,Z3238⟩⟩,⟨⟨Z775,Z4587,Z775,Z775⟩,⟨Z1768,Z5441,Z1768,Z1768⟩,⟨(R u113 Z2519 113),Z6952,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1065 u23 23),Z4867,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1979,Z5837,Z1979,Z1979⟩,⟨(R u120 Z2774 120),(R (R Z7319 u16 16) u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z328,Z4012,Z328,Z328⟩,⟨Z1307,(R Z5163 u78 78),Z1307,Z1307⟩,⟨(R u43 Z2223 43),Z6364,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2995 u124 124),(R Z7485 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4274,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u93 Z1518 93),Z5301,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2338 45),(R (R (R Z6809 u30 30) u68 68) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3306,(R (R (R Z7735 u30 30) u94 94) u104 104),Z3306,Z3306⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4656,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1793 43),Z5486,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2552 113),(R Z6995 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3555⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3811,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1107,(R Z5058 u78 78),Z1107,Z1107⟩,⟨Z2020,(R Z5980 u68 68),Z2020,Z2020⟩,⟨(R u120 (R u87 Z2817 87) 120),(R Z7359 u16 16),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z353,(R Z4124 u78 78),Z353,Z353⟩,⟨Z1342,(R Z5192 u78 78),Z1342,Z1342⟩,⟨(R u107 Z2241 107),(R (R Z6492 u64 64) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3113 45),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u76 Z614 76),Z4366,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u87 Z1618 87),Z5350,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z6852 u30 30) u68 68) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3373,(R (R (R Z7776 u30 30) u94 94) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z926,(R Z4753 u78 78),Z926,Z926⟩,⟨Z1849,Z5616,Z1849,Z1849⟩,⟨(R u113 Z2604 113),(R (R Z7026 u64 64) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3677,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z994,Z4786,Z994,Z994⟩,⟨(R u45 Z1898 45),Z5761,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2682 49),(R (R Z7141 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z267,Z3864,Z267,Z267⟩,⟨(R u87 Z1189 87),(R Z5089 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2072 u56 56),(R (R Z6136 u30 30) u94 94),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2893,Z7406,Z2893,Z2893⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R Z4188 u78 78),(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R (R u27 Z1384 27) u59 59),Z5237,(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨(R u45 Z2309 45),(R (R Z6730 u64 64) u68 68),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3198,(R (R (R Z7652 u30 30) u88 88) u94 94),Z3198,Z3198⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4562,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5401,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z6926 u16 16) u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3458,Z7827,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1017,Z4829,Z1017,Z1017⟩,⟨Z1956,Z5801,Z1956,Z1956⟩,⟨Z2754,(R (R Z7261 u30 30) u94 94),Z2754,Z2754⟩⟩,⟨⟨(R Z297 u78 78),Z3886,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5126 u78 78),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2195,Z6312,Z2195,Z2195⟩,⟨(R u60 Z2960 60),(R (R Z7454 u30 30) u94 94),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R Z481 u12 12),Z4233,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R (R Z1461 u91 91) u124 124),Z5280,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2326 109),(R (R Z6781 u68 68) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3260,(R (R Z7681 u64 64) u88 88),Z3260,Z3260⟩⟩,⟨⟨(R u76 Z810 76),Z4600,(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1772,Z5466,Z1772,Z1772⟩,⟨(R u49 Z2523 49),Z6967,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1072 87),Z4875,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1989,Z5846,Z1989,Z1989⟩,⟨Z2779,(R (R Z7333 u16 16) u88 88),Z2779,Z2779⟩⟩,⟨⟨Z333,Z4025,Z333,Z333⟩,⟨Z1316,(R Z5167 u78 78),Z1316,Z1316⟩,⟨(R u107 Z2228 107),(R Z6404 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3037 107),(R Z7505 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4320,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1582,Z5312,Z1582,Z1582⟩,⟨(R u109 Z2358 109),(R (R Z6822 u68 68) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3321,(R (R Z7739 u30 30) u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4676,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1815 107),Z5494,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),(R (R (R Z7003 u30 30) u94 94) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3820,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1119 u30 30),(R Z5065 u78 78),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R Z2043 u104 104),(R (R (R Z5994 u30 30) u68 68) u94 94),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u120 Z2821 120),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z359,(R Z4138 u78 78),Z359,Z359⟩,⟨Z1349,Z5199,Z1349,Z1349⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z6576 u30 30) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u109 Z3137 109),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z618,Z4436,Z618,Z618⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5375,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6862 u64 64) u68 68),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3382,(R (R (R Z7781 u30 30) u64 64) u94 94),Z3382,Z3382⟩⟩,⟨⟨Z931,(R Z4760 u78 78),Z931,Z931⟩,⟨Z1856,Z5630,Z1856,Z1856⟩,⟨(R u113 Z2616 113),(R (R Z7062 u16 16) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z959 u23 23),(R Z4767 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1863,Z5641,Z1863,Z1863⟩,⟨(R u60 Z2637 60),(R Z7094 u64 64),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,(R Z5072 u78 78),Z1140,Z1140⟩,⟨Z2050,(R (R Z6028 u64 64) u68 68),Z2050,Z2050⟩,⟨(R u87 Z2833 87),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z369,(R Z4156 u78 78),Z369,Z369⟩,⟨(R Z1358 u94 94),Z5206,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2270 107),(R (R Z6592 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7600 u30 30) u94 94),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u45 Z633 45),Z4461,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1658,Z5382,Z1658,Z1658⟩,⟨(R Z2482 u104 104),(R Z6878 u68 68),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3392,(R (R (R (R Z7786 u30 30) u64 64) u94 94) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z999,Z4794,Z999,Z999⟩,⟨(R u109 Z1918 109),Z5768,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2708 113),Z7154,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z273,Z3875,Z273,Z273⟩,⟨(R u87 Z1194 87),(R Z5096 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z6168 u64 64),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u113 Z2928 113),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4204,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 (R u27 Z1417 27) 60),Z5242,(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u109 Z2314 109),(R (R (R Z6755 u30 30) u68 68) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3208 u94 94),(R (R (R Z7657 u30 30) u88 88) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z749 u16 16),Z4571,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1742,Z5410,Z1742,Z1742⟩,⟨(R u113 Z2511 113),Z6938,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3724,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1037 u88 88),Z4837,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1965,Z5810,Z1965,Z1965⟩,⟨(R u120 Z2762 120),(R Z7297 u16 16),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z305,Z3984,Z305,Z305⟩,⟨Z1254,(R Z5152 u78 78),Z1254,Z1254⟩,⟨Z2202,Z6332,Z2202,Z2202⟩,⟨Z2982,(R (R Z7459 u30 30) u94 94),Z2982,Z2982⟩⟩,⟨⟨Z495,Z4246,Z495,Z495⟩,⟨(R u93 Z1509 93),Z5290,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2331 45),(R (R Z6792 u64 64) u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3293,(R (R Z7697 u30 30) u94 94),Z3293,Z3293⟩⟩,⟨⟨(R u76 Z821 76),Z4626,(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1779,Z5473,Z1779,Z1779⟩,⟨(R u49 Z2529 49),(R Z6975 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3525⟩⟩,⟨⟨⟨Z148,Z3773,Z148,Z148⟩,⟨Z1095,Z4889,Z1095,Z1095⟩,⟨Z1994,Z5868,Z1994,Z1994⟩,⟨Z2804,(R (R (R Z7342 u16 16) u64 64) u88 88),Z2804,Z2804⟩⟩,⟨⟨Z341,Z4032,Z341,Z341⟩,⟨Z1327,(R Z5176 u78 78),Z1327,Z1327⟩,⟨(R u107 Z2234 107),(R (R (R Z6457 u30 30) u88 88) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R Z7511 u64 64) u88 88),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u76 Z594 76),Z4340,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1602 93),Z5321,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨Z2382,(R (R (R Z6839 u30 30) u68 68) u94 94),Z2382,Z2382⟩,⟨Z3328,(R Z7757 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z907,Z4708,Z907,Z907⟩,⟨Z1833,Z5508,Z1833,Z1833⟩,⟨(R u49 Z2578 49),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z981 87),Z4774,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R (R Z1885 u68 68) u104 104),Z5652,(R (R Z1885 u68 68) u104 104),(R (R Z1885 u68 68) u104 104)⟩,⟨(R u120 Z2660 120),(R Z7114 u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3854,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5079 u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2056,(R Z6056 u88 88),Z2056,Z2056⟩,⟨(R u120 Z2877 120),(R (R Z7391 u16 16) u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4166 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u27 Z1363 27),Z5213,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6648,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R Z3179 u64 64),(R (R (R Z7604 u30 30) u64 64) u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4468,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1673 u88 88) u94 94),Z5388,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R Z2486 u104 104),(R Z6900 u64 64),(R Z2486 u104 104),(R Z2486 u104 104)⟩,⟨Z3413,(R (R Z7792 u30 30) u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3694,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1003,Z4803,Z1003,Z1003⟩,⟨(R u109 Z1931 109),Z5774,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),(R (R Z7193 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z285,Z3879,Z285,Z285⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5117 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6248 u16 16) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2946,(R Z7432 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z459,Z4220,Z459,Z459⟩,⟨(R u60 Z1426 60),Z5269,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2319 109),(R (R Z6769 u16 16) u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3232 u59 59) u64 64),(R (R Z7667 u88 88) u104 104),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨Z772,Z4584,Z772,Z772⟩,⟨Z1754,Z5434,Z1754,Z1754⟩,⟨(R u113 Z2515 113),(R Z6945 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1042,Z4862,Z1042,Z1042⟩,⟨Z1969,Z5827,Z1969,Z1969⟩,⟨(R u120 Z2771 120),(R (R Z7308 u16 16) u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z323 u23 23),Z4009,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1290,(R Z5158 u78 78),Z1290,Z1290⟩,⟨Z2206,Z6352,Z2206,Z2206⟩,⟨Z2992,(R Z7474 u104 104),Z2992,Z2992⟩⟩,⟨⟨Z505,Z4250,Z505,Z505⟩,⟨(R (R u93 Z1515 93) u94 94),Z5296,(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u45 Z2335 45),(R Z6801 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3300,(R (R (R Z7704 u30 30) u64 64) u94 94),Z3300,Z3300⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4646,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1784,Z5480,Z1784,Z1784⟩,⟨(R u113 Z2549 113),(R (R Z6981 u64 64) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3546⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3799,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1101,Z4897,Z1101,Z1101⟩,⟨Z2015,(R (R Z5968 u16 16) u68 68),Z2015,Z2015⟩,⟨(R (R Z2812 u23 23) u56 56),(R (R Z7356 u16 16) u104 104),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z345 87),Z4047,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1336,(R Z5182 u78 78),Z1336,Z1336⟩,⟨(R u107 Z2238 107),(R (R Z6472 u88 88) u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3105,(R (R Z7534 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u76 Z610 76),Z4352,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u93 (R u87 Z1612 87) 93),Z5342,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z6849 u30 30) u68 68) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3357,(R (R Z7773 u30 30) u94 94),Z3357,Z3357⟩⟩,⟨⟨Z922,Z4732,Z922,Z922⟩,⟨Z1843,Z5611,Z1843,Z1843⟩,⟨(R u49 Z2591 49),(R Z7022 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z991,Z4782,Z991,Z991⟩,⟨(R (R Z1889 u68 68) u104 104),Z5756,(R (R Z1889 u68 68) u104 104),(R (R Z1889 u68 68) u104 104)⟩,⟨Z2670,(R (R Z7138 u30 30) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z261,Z3861,Z261,Z261⟩,⟨(R u87 Z1186 87),(R Z5083 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2064,Z6092,Z2064,Z2064⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),Z7401,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4182 u78 78),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u27 Z1377 27),Z5217,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u45 Z2306 45),(R (R (R Z6722 u30 30) u68 68) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7646 u88 88) u104 104),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4556,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1678,Z5392,Z1678,Z1678⟩,⟨(R u49 Z2497 49),(R (R Z6920 u16 16) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3454,(R (R Z7807 u64 64) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1007,Z4811,Z1007,Z1007⟩,⟨Z1946,Z5782,Z1946,Z1946⟩,⟨Z2731,(R (R Z7239 u30 30) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R Z294 u78 78),Z3883,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1215,(R Z5121 u78 78),Z1215,Z1215⟩,⟨Z2176,Z6296,Z2176,Z2176⟩,⟨(R u60 Z2957 60),Z7448,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z477,Z4230,Z477,Z477⟩,⟨(R u76 Z1451 76),Z5275,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2323 109),(R (R Z6777 u16 16) u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3242,(R (R Z7674 u88 88) u104 104),Z3242,Z3242⟩⟩,⟨⟨Z776,Z4588,Z776,Z776⟩,⟨Z1769,Z5442,Z1769,Z1769⟩,⟨(R u113 Z2520 113),Z6954,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3761,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1067 u29 29),Z4868,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z1986,Z5841,Z1986,Z1986⟩,⟨(R u120 Z2775 120),(R (R Z7320 u16 16) u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u87 Z329 87),Z4019,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1309,(R Z5164 u78 78),Z1309,Z1309⟩,⟨(R (R u43 Z2225 43) u59 59),(R (R Z6368 u30 30) u94 94),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨(R Z2996 u124 124),(R Z7488 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4288,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1572,Z5302,Z1572,Z1572⟩,⟨(R u45 Z2339 45),(R (R Z6819 u68 68) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u120 Z3310 120),(R (R Z7736 u30 30) u94 94),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4668,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1801 43),Z5487,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2553 113),(R Z7000 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3557⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3813,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1108,(R Z5060 u78 78),Z1108,Z1108⟩,⟨Z2021,(R (R Z5981 u68 68) u88 88),Z2021,Z2021⟩,⟨(R u120 Z2818 120),(R Z7360 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z354,(R Z4126 u78 78),Z354,Z354⟩,⟨Z1343,Z5193,Z1343,Z1343⟩,⟨Z2242,(R (R Z6536 u30 30) u94 94),Z2242,Z2242⟩,⟨(R u45 Z3117 45),Z7548,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),Z4368,(R u76 (R Z615 u68 68) 76),(R u76 (R Z615 u68 68) 76)⟩,⟨Z1625,Z5351,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z6853 u30 30) u68 68) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3375,(R (R Z7777 u30 30) u94 94),Z3375,Z3375⟩⟩,⟨⟨Z927,(R Z4755 u78 78),Z927,Z927⟩,⟨Z1850,Z5623,Z1850,Z1850⟩,⟨(R u113 Z2605 113),(R Z7033 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3679,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z995,Z4789,Z995,Z995⟩,⟨(R u45 Z1899 45),Z5762,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2688 49),(R (R Z7142 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z268,Z3866,Z268,Z268⟩,⟨(R u87 Z1190 87),(R Z5092 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2073 u56 56),Z6140,(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨(R u49 Z2902 49),(R Z7410 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4193,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u27 Z1385 27) u59 59),Z5238,(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u45 Z2310 45),(R (R Z6732 u16 16) u68 68),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3201,(R (R (R Z7653 u30 30) u88 88) u94 94),Z3201,Z3201⟩⟩,⟨⟨Z724,Z4564,Z724,Z724⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5402,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3460,(R Z7837 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1019,Z4830,Z1019,Z1019⟩,⟨Z1957,Z5802,Z1957,Z1957⟩,⟨(R Z2755 u56 56),(R (R Z7263 u30 30) u94 94),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z298 u78 78),Z3970,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z5148 u78 78),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2198,(R (R Z6314 u30 30) u94 94),Z2198,Z2198⟩,⟨(R u60 Z2962 60),(R (R (R Z7455 u30 30) u94 94) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z483 u12 12),Z4234,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1503 93),Z5283,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2327 109),(R Z6783 u68 68),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3261,(R Z7682 u88 88),Z3261,Z3261⟩⟩,⟨⟨Z811,Z4604,Z811,Z811⟩,⟨Z1774,Z5467,Z1774,Z1774⟩,⟨(R u49 Z2524 49),(R Z6971 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),Z4876,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1990 u104 104),Z5852,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2780,(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),Z2780,Z2780⟩⟩,⟨⟨(R u87 Z334 87),Z4026,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1317,(R Z5170 u78 78),Z1317,Z1317⟩,⟨(R u107 Z2229 107),(R (R Z6414 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3042 107),(R (R Z7506 u88 88) u104 104),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4329,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u27 Z1591 27),Z5314,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 Z2360 109),(R (R Z6824 u68 68) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3322,(R (R (R Z7740 u30 30) u64 64) u94 94),Z3322,Z3322⟩⟩,⟨⟨Z894,Z4688,Z894,Z894⟩,⟨(R u107 Z1818 107),Z5497,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),(R (R Z7004 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3821,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1121 u30 30),(R Z5066 u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R Z2044 u104 104),(R (R (R Z5996 u30 30) u68 68) u94 94),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (R (R (R Z7364 u16 16) u30 30) u94 94) u104 104),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z360,(R Z4140 u78 78),Z360,Z360⟩,⟨Z1353,Z5200,Z1353,Z1353⟩,⟨(R u43 Z2247 43),(R (R (R Z6580 u30 30) u94 94) u104 104),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3139 109),(R (R Z7588 u30 30) u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u45 Z622 45),Z4440,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5376,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6867 u68 68),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3384,(R (R (R Z7782 u30 30) u94 94) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z932,(R Z4761 u78 78),Z932,Z932⟩,⟨Z1858,Z5631,Z1858,Z1858⟩,⟨(R u113 Z2617 113),(R Z7066 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3652,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z968 87),Z4768,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1866,Z5642,Z1866,Z1866⟩,⟨(R u60 Z2642 60),(R (R Z7098 u30 30) u94 94),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u65 Z231 65),Z3833,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5073 u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2051,Z6032,Z2051,Z2051⟩,⟨(R u120 Z2867 120),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z372,(R Z4158 u78 78),Z372,Z372⟩,⟨(R Z1359 u94 94),Z5207,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z6596 u30 30) u94 94),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7601 u30 30) u94 94),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 Z657 109),Z4463,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1661,Z5383,Z1661,Z1661⟩,⟨(R Z2483 u104 104),(R (R Z6892 u30 30) u94 94),(R Z2483 u104 104),(R Z2483 u104 104)⟩,⟨Z3394,(R (R Z7787 u30 30) u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z35,Z3689,Z35,Z35⟩,⟨Z1000,Z4797,Z1000,Z1000⟩,⟨(R u109 Z1924 109),Z5769,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2712 113),(R Z7161 u104 104),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z276,Z3876,Z276,Z276⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5097 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6176,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2934 113),(R Z7426 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4213,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 Z1418 27),Z5245,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 Z2315 109),(R (R Z6763 u64 64) u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3209 u94 94),(R (R (R Z7658 u30 30) u88 88) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z750,Z4572,Z750,Z750⟩,⟨Z1745,Z5411,Z1745,Z1745⟩,⟨(R u113 Z2512 113),(R Z6940 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3467⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3733,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R Z1038 u68 68) u88 88),Z4859,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1966,Z5816,Z1966,Z1966⟩,⟨(R u120 Z2763 120),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z307,Z3986,Z307,Z307⟩,⟨(R Z1279 u29 29),(R Z5155 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2203,Z6340,Z2203,Z2203⟩,⟨Z2989,(R (R (R Z7460 u30 30) u64 64) u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z499 76),Z4247,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1510 93),Z5291,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2332 45),(R (R Z6794 u68 68) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3294,(R (R (R Z7699 u30 30) u94 94) u104 104),Z3294,Z3294⟩⟩,⟨⟨(R u76 Z822 76),Z4628,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1780,Z5475,Z1780,Z1780⟩,⟨(R u49 Z2530 49),(R (R Z6976 u88 88) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3528⟩⟩,⟨⟨⟨Z154,Z3774,Z154,Z154⟩,⟨Z1096,Z4892,Z1096,Z1096⟩,⟨(R Z1995 u104 104),Z5882,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R (R Z7344 u16 16) u30 30) u94 94),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z342 87),Z4043,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1330 u30 30),(R Z5177 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2235 107),(R (R (R Z6458 u30 30) u88 88) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),Z7526,(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u76 Z597 76),Z4344,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u87 Z1606 87),Z5322,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6843 u68 68),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3351,(R (R (R Z7770 u30 30) u94 94) u104 104),Z3351,Z3351⟩⟩,⟨⟨Z908,Z4729,Z908,Z908⟩,⟨Z1837,Z5608,Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z7012,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3660,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z986 u91 91),Z4776,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R (R Z1886 u68 68) u104 104),Z5753,(R (R Z1886 u68 68) u104 104),(R (R Z1886 u68 68) u104 104)⟩,⟨(R u120 Z2661 120),(R (R Z7117 u64 64) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z247,Z3858,Z247,Z247⟩,⟨(R Z1146 u94 94),(R Z5080 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2058,(R (R Z6065 u30 30) u94 94),Z2058,Z2058⟩,⟨(R u120 (R Z2887 u104 104) 120),(R (R Z7396 u16 16) u64 64),(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4168 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u27 Z1365 27),Z5214,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2299 45),Z6696,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7632 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4553,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1675 u88 88) u94 94),Z5389,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u49 Z2490 49),(R (R Z6908 u30 30) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3417,(R (R (R Z7793 u30 30) u64 64) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1004,Z4804,Z1004,Z1004⟩,⟨(R u109 Z1936 109),Z5777,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2719 113),(R (R Z7218 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z286,Z3880,Z286,Z286⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5118 u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 Z2947 60),(R (R Z7433 u64 64) u88 88),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z465,Z4224,Z465,Z465⟩,⟨(R u60 Z1428 60),Z5270,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2320 109),(R (R (R (R Z6770 u16 16) u30 30) u68 68) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3234 u59 59) u64 64),(R Z7668 u88 88),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨Z773,Z4585,Z773,Z773⟩,⟨Z1755,Z5437,Z1755,Z1755⟩,⟨(R u113 Z2517 113),(R Z6947 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1063 u23 23) u29 29),Z4863,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨Z1975,Z5830,Z1975,Z1975⟩,⟨(R u120 Z2772 120),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z324 u23 23),Z4010,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u93 Z1299 93),(R Z5159 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2212 43),(R Z6353 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2993 u124 124),(R Z7482 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z510 u78 78),Z4251,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R u93 Z1516 93) u94 94),Z5297,(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨(R u45 Z2336 45),(R Z6802 u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u120 Z3304 120),(R (R Z7733 u30 30) u94 94),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4648,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1789 43),Z5482,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),(R (R Z6983 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3547⟩⟩,⟨⟨⟨Z164,Z3800,Z164,Z164⟩,⟨Z1102,Z4903,Z1102,Z1102⟩,⟨Z2017,(R Z5972 u68 68),Z2017,Z2017⟩,⟨(R u120 Z2815 120),(R Z7357 u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u87 Z346 87),Z4048,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1337,(R Z5185 u78 78),Z1337,Z1337⟩,⟨(R u107 Z2239 107),(R Z6476 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3108 45),(R (R Z7535 u30 30) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4362,(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨(R u93 (R u87 Z1613 87) 93),Z5346,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R (R Z6850 u30 30) u68 68) u94 94) u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3359,(R (R Z7774 u30 30) u94 94),Z3359,Z3359⟩⟩,⟨⟨Z923,(R Z4751 u78 78),Z923,Z923⟩,⟨Z1844,Z5612,Z1844,Z1844⟩,⟨(R u113 Z2602 113),(R Z7023 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3672,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z992,Z4783,Z992,Z992⟩,⟨Z1890,Z5759,Z1890,Z1890⟩,⟨(R u120 Z2673 120),(R (R (R Z7139 u30 30) u94 94) u104 104),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z262,Z3862,Z262,Z262⟩,⟨(R u87 Z1187 87),(R Z5086 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2067,Z6112,Z2067,Z2067⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R (R Z7402 u30 30) u94 94),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R Z4184 u78 78),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R (R u27 Z1382 27) u59 59),Z5220,(R (R u27 Z1382 27) u59 59),(R (R u27 Z1382 27) u59 59)⟩,⟨(R u45 Z2307 45),(R (R Z6725 u68 68) u104 104),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3185,(R Z7647 u88 88),Z3185,Z3185⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4558,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5396,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2498 49),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3455,(R Z7811 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3712,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1008,Z4812,Z1008,Z1008⟩,⟨Z1949,Z5788,Z1949,Z1949⟩,⟨Z2734,(R (R Z7248 u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R Z295 u78 78),Z3884,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1218,(R Z5122 u78 78),Z1218,Z1218⟩,⟨Z2177,Z6300,Z2177,Z2177⟩,⟨(R u60 Z2958 60),(R Z7452 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z478,Z4231,Z478,Z478⟩,⟨(R u76 Z1453 76),Z5276,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2324 109),(R (R (R Z6778 u16 16) u64 64) u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3255,(R (R (R Z7677 u64 64) u88 88) u104 104),Z3255,Z3255⟩⟩,⟨⟨(R u76 Z808 76),Z4592,(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1770,Z5464,Z1770,Z1770⟩,⟨(R u113 Z2521 113),(R Z6959 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 (R u87 Z1070 87) 93),Z4870,(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨Z1987,Z5842,Z1987,Z1987⟩,⟨(R u120 Z2776 120),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z331,Z4020,Z331,Z331⟩,⟨Z1311,(R Z5165 u78 78),Z1311,Z1311⟩,⟨(R u107 Z2226 107),(R Z6400 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2997,(R Z7502 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4294,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u27 Z1578 27),Z5305,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2356 109),(R (R (R (R Z6820 u30 30) u68 68) u88 88) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3313 u124 124),(R (R Z7737 u30 30) u94 94),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4672,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1802 43),Z5489,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2554 113),(R (R Z7001 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3559⟩⟩,⟨⟨⟨Z194,Z3817,Z194,Z194⟩,⟨Z1111,(R Z5063 u78 78),Z1111,Z1111⟩,⟨Z2022,(R (R Z5984 u68 68) u88 88),Z2022,Z2022⟩,⟨(R u120 Z2819 120),(R (R Z7361 u16 16) u64 64),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z356,(R Z4130 u78 78),Z356,Z356⟩,⟨Z1347,Z5195,Z1347,Z1347⟩,⟨(R u43 Z2243 43),Z6552,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3119 45),(R Z7552 u104 104),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),Z4430,(R u76 (R Z616 u68 68) 76),(R u76 (R Z616 u68 68) 76)⟩,⟨Z1630,Z5373,Z1630,Z1630⟩,⟨Z2435,(R (R (R Z6854 u30 30) u68 68) u94 94),Z2435,Z2435⟩,⟨Z3378,(R (R Z7778 u30 30) u94 94),Z3378,Z3378⟩⟩,⟨⟨Z929,(R Z4758 u78 78),Z929,Z929⟩,⟨Z1852,Z5626,Z1852,Z1852⟩,⟨(R u113 Z2612 113),(R Z7036 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3680,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z996,Z4790,Z996,Z996⟩,⟨(R u45 Z1904 45),Z5763,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2692 49),(R (R Z7143 u30 30) u94 94),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z269,Z3868,Z269,Z269⟩,⟨(R u87 Z1191 87),(R Z5093 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2074 u56 56),Z6144,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R Z2916 u59 59),(R (R Z7414 u30 30) u94 94),(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨(R u1 Z417 1),Z4194,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R (R u27 Z1386 27) u59 59),Z5239,(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,⟨(R u45 Z2311 45),(R (R (R Z6739 u30 30) u68 68) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3205,(R (R (R (R Z7654 u30 30) u88 88) u94 94) u104 104),Z3205,Z3205⟩⟩,⟨⟨(R Z746 u16 16),Z4566,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5403,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),Z6933,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1024,Z4832,Z1024,Z1024⟩,⟨Z1959,Z5805,Z1959,Z1959⟩,⟨(R Z2756 u56 56),(R (R (R Z7264 u30 30) u64 64) u94 94),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z299 u78 78),(R Z3979 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z5149 u78 78),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2199,(R (R Z6316 u30 30) u94 94),Z2199,Z2199⟩,⟨Z2965,(R (R Z7456 u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R Z485 u12 12),Z4235,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1505 93),Z5284,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u109 Z2328 109),(R (R (R Z6784 u30 30) u68 68) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3262,(R (R Z7684 u64 64) u88 88),Z3262,Z3262⟩⟩,⟨⟨Z812,Z4616,Z812,Z812⟩,⟨Z1775,Z5468,Z1775,Z1775⟩,⟨(R u49 Z2525 49),(R Z6972 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),Z4878,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1991 u104 104),Z5855,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2785,(R (R (R Z7337 u16 16) u88 88) u104 104),Z2785,Z2785⟩⟩,⟨⟨Z335,Z4027,Z335,Z335⟩,⟨Z1321,(R Z5171 u78 78),Z1321,Z1321⟩,⟨(R u107 Z2230 107),(R (R Z6416 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3047 u91 91) u124 124),(R Z7507 u88 88),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R u107 Z551 107),Z4330,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1596 u23 23) u29 29),Z5317,(R (R Z1596 u23 23) u29 29),(R (R Z1596 u23 23) u29 29)⟩,⟨(R u109 Z2361 109),(R (R Z6825 u68 68) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3323,(R Z7742 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z904,Z4692,Z904,Z904⟩,⟨(R u107 Z1819 107),Z5498,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),(R (R Z7005 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3823,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1127,(R Z5067 u78 78),Z1127,Z1127⟩,⟨(R Z2046 u104 104),(R Z6004 u68 68),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u120 (R u87 Z2823 87) 120),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z363,(R Z4150 u78 78),Z363,Z363⟩,⟨(R Z1354 u94 94),Z5201,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z6584 u30 30) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7595,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u45 Z625 45),Z4444,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5377,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6868 u64 64) u68 68),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3385,(R (R (R Z7783 u30 30) u94 94) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z933,(R Z4762 u78 78),Z933,Z933⟩,⟨Z1859,Z5632,Z1859,Z1859⟩,⟨Z2626,(R (R Z7073 u30 30) u94 94),Z2626,Z2626⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3653,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z969 87),Z4769,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1877,Z5645,Z1877,Z1877⟩,⟨(R u60 Z2648 60),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3835,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5075 u78 78),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2053,Z6044,Z2053,Z2053⟩,⟨(R u120 Z2868 120),(R Z7381 u16 16),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4160 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u27 Z1361 27),Z5209,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2273 107),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7602 u30 30) u94 94),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 Z659 109),Z4464,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1670,Z5384,Z1670,Z1670⟩,⟨Z2484,(R Z6895 u104 104),Z2484,Z2484⟩,⟨Z3395,(R (R (R Z7790 u30 30) u64 64) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1001,Z4798,Z1001,Z1001⟩,⟨(R u109 Z1925 109),Z5772,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2713 113),Z7167,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z277,Z3877,Z277,Z277⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5100 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6200 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2937 113),(R (R Z7428 u88 88) u104 104),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4214,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u60 (R u27 Z1420 27) 60),Z5246,(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u109 Z2316 109),(R (R Z6764 u16 16) u68 68),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3210 u94 94),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z753,Z4581,Z753,Z753⟩,⟨Z1746,Z5417,Z1746,Z1746⟩,⟨(R u113 Z2513 113),Z6942,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3488⟩⟩,⟨⟨⟨Z88,Z3735,Z88,Z88⟩,⟨(R (R Z1040 u68 68) u88 88),Z4860,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1967,Z5823,Z1967,Z1967⟩,⟨(R u120 Z2764 120),(R Z7302 u16 16),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z309,Z3992,Z309,Z309⟩,⟨(R u93 Z1286 93),(R Z5156 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2204,Z6344,Z2204,Z2204⟩,⟨Z2990,Z7464,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z500 76),Z4248,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R u93 Z1513 93) u94 94),Z5292,(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u45 Z2333 45),(R Z6796 u68 68),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u120 Z3298 120),(R (R Z7701 u30 30) u94 94),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z823,Z4632,Z823,Z823⟩,⟨Z1781,Z5476,Z1781,Z1781⟩,⟨(R u49 Z2531 49),(R Z6977 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3531⟩⟩,⟨⟨⟨Z160,Z3793,Z160,Z160⟩,⟨Z1098,Z4893,Z1098,Z1098⟩,⟨Z1996,(R Z5956 u68 68),Z1996,Z1996⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R (R Z7353 u16 16) u30 30) u94 94),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z343 87),Z4044,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1333 u30 30),(R Z5178 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2236 107),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R Z7532 u30 30) u94 94),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u76 Z603 76),Z4348,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u87 Z1607 87),Z5325,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6847 u64 64) u68 68),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3352,(R (R Z7771 u30 30) u94 94),Z3352,Z3352⟩⟩,⟨⟨Z920,Z4730,Z920,Z920⟩,⟨Z1838,Z5609,Z1838,Z1838⟩,⟨(R u49 Z2587 49),(R Z7016 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,Z4778,Z989,Z989⟩,⟨(R Z1887 u68 68),Z5754,(R Z1887 u68 68),(R Z1887 u68 68)⟩,⟨(R u120 Z2666 120),(R (R Z7128 u30 30) u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z249,Z3859,Z249,Z249⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5081 u78 78),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2060,(R (R Z6066 u30 30) u94 94),Z2060,Z2060⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z7397 u16 16) u64 64),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z381,(R Z4170 u78 78),Z381,Z381⟩,⟨(R u27 Z1366 27),Z5215,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u45 Z2300 45),(R Z6717 u68 68),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7634 u30 30) u88 88) u94 94),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4554,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1676 u88 88),Z5390,(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u49 Z2491 49),(R Z6917 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3451,(R (R (R Z7795 u30 30) u64 64) u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1005,Z4806,Z1005,Z1005⟩,⟨Z1939,Z5778,Z1939,Z1939⟩,⟨(R u113 Z2720 113),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z289,Z3881,Z289,Z289⟩,⟨Z1212,(R Z5119 u78 78),Z1212,Z1212⟩,⟨Z2155,(R (R (R Z6260 u16 16) u30 30) u94 94),Z2155,Z2155⟩,⟨(R u60 Z2949 60),(R (R Z7435 u30 30) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z466,Z4228,Z466,Z466⟩,⟨(R u60 Z1431 60),Z5271,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2321 109),(R (R (R Z6773 u16 16) u68 68) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3236 u59 59) u64 64),(R Z7669 u88 88),(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨Z774,Z4586,Z774,Z774⟩,⟨Z1756,Z5438,Z1756,Z1756⟩,⟨(R u113 Z2518 113),(R (R Z6950 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3759,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1064 u23 23) u29 29),Z4866,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨Z1976,Z5831,Z1976,Z1976⟩,⟨(R u120 Z2773 120),(R Z7317 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z325 u23 23),Z4011,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R Z1304 u91 91),(R Z5160 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2214 43),(R Z6356 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2994 u124 124),Z7484,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z512,Z4252,Z512,Z512⟩,⟨(R (R u93 Z1517 93) u94 94),Z5298,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨(R u45 Z2337 45),(R (R Z6805 u64 64) u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u120 Z3305 120),(R (R Z7734 u30 30) u94 94),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4652,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1792 43),Z5483,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2551 113),(R (R Z6992 u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3550⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3810,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1105,(R Z5057 u78 78),Z1105,Z1105⟩,⟨Z2018,(R Z5976 u68 68),Z2018,Z2018⟩,⟨(R u120 Z2816 120),(R Z7358 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z348,(R Z4122 u78 78),Z348,Z348⟩,⟨Z1341,(R Z5186 u78 78),Z1341,Z1341⟩,⟨(R u107 Z2240 107),(R Z6484 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3111 45),(R (R Z7536 u30 30) u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),Z4364,(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨(R u93 Z1614 93),Z5347,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z6851 u30 30) u68 68) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3372,(R (R (R Z7775 u30 30) u64 64) u94 94),Z3372,Z3372⟩⟩,⟨⟨Z924,(R Z4752 u78 78),Z924,Z924⟩,⟨Z1847,Z5615,Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R Z7025 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z993,Z4784,Z993,Z993⟩,⟨(R u45 Z1892 45),Z5760,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2678 u124 124),(R (R Z7140 u30 30) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z263,Z3863,Z263,Z263⟩,⟨(R u87 Z1188 87),(R Z5087 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2070 u56 56),(R Z6124 u88 88),(R Z2070 u56 56),(R Z2070 u56 56)⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z7405 u104 104),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R Z4186 u78 78),(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R (R u27 Z1383 27) u59 59),Z5221,(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u45 Z2308 45),(R Z6726 u68 68),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3195,(R (R Z7651 u64 64) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R Z696 u30 30),Z4560,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5398,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6925 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3456,(R (R Z7822 u64 64) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1009,Z4828,Z1009,Z1009⟩,⟨Z1955,Z5796,Z1955,Z1955⟩,⟨Z2743,(R (R (R Z7259 u30 30) u94 94) u104 104),Z2743,Z2743⟩⟩,⟨⟨Z296,Z3885,Z296,Z296⟩,⟨(R Z1222 u23 23),(R Z5125 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2178,(R Z6304 u88 88),Z2178,Z2178⟩,⟨(R u60 Z2959 60),(R (R Z7453 u30 30) u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z480 u12 12),Z4232,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u76 Z1456 76),Z5279,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2325 109),(R Z6779 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3258,(R Z7679 u88 88),Z3258,Z3258⟩⟩,⟨⟨(R u76 Z809 76),Z4596,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1771,Z5465,Z1771,Z1771⟩,⟨Z2522,(R (R Z6962 u30 30) u94 94),Z2522,Z2522⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1071 87),Z4871,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1988,Z5845,Z1988,Z1988⟩,⟨Z2778,(R (R Z7331 u16 16) u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u87 Z332 87),Z4024,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1315,(R Z5166 u78 78),Z1315,Z1315⟩,⟨(R u107 Z2227 107),(R Z6401 u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2998 u124 124),(R (R (R Z7503 u30 30) u88 88) u94 94),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4306,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u27 Z1579 27),Z5306,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 Z2357 109),(R (R Z6821 u68 68) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3318,(R (R Z7738 u30 30) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4674,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1807,Z5492,Z1807,Z1807⟩,⟨(R u113 Z2555 113),(R (R Z7002 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3818,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1114,(R Z5064 u78 78),Z1114,Z1114⟩,⟨Z2038,(R Z5992 u68 68),Z2038,Z2038⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z357,(R Z4132 u78 78),Z357,Z357⟩,⟨Z1348,Z5198,Z1348,Z1348⟩,⟨(R u43 Z2244 43),(R (R Z6572 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3134 109),(R Z7553 u104 104),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u76 (R Z617 u68 68) 76),Z4432,(R u76 (R Z617 u68 68) 76),(R u76 (R Z617 u68 68) 76)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5374,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R Z2457 u16 16),(R (R (R (R Z6855 u30 30) u64 64) u68 68) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3380,(R (R Z7779 u30 30) u94 94),Z3380,Z3380⟩⟩,⟨⟨Z930,(R Z4759 u78 78),Z930,Z930⟩,⟨Z1853,Z5627,Z1853,Z1853⟩,⟨(R u113 Z2614 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3682,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z997,Z4791,Z997,Z997⟩,⟨(R u45 Z1905 45),Z5766,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2693 49),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z270,Z3873,Z270,Z270⟩,⟨(R u87 Z1192 87),(R Z5094 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2075 u56 56),(R Z6148 u104 104),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u113 Z2921 113),Z7419,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4195,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1413,Z5240,Z1413,Z1413⟩,⟨(R u45 Z2312 45),(R Z6744 u68 68),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3206 u94 94),(R (R (R Z7655 u30 30) u88 88) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z747 u16 16),Z4568,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5406,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6934 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1030,Z4833,Z1030,Z1030⟩,⟨Z1962,Z5806,Z1962,Z1962⟩,⟨(R Z2757 u56 56),(R Z7294 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z300,(R Z3980 u78 78),Z300,Z300⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5150 u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2200,Z6324,Z2200,Z2200⟩,⟨Z2978,(R (R Z7457 u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u76 Z488 76),Z4236,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1506 93),Z5286,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨Z2329,(R Z6788 u68 68),Z2329,Z2329⟩,⟨Z3263,(R (R Z7687 u64 64) u88 88),Z3263,Z3263⟩⟩,⟨⟨Z813,Z4620,Z813,Z813⟩,⟨Z1776,Z5471,Z1776,Z1776⟩,⟨(R u49 Z2526 49),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3769,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z4882,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R Z1992 u104 104),Z5856,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2787,(R (R Z7338 u16 16) u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z336 87),Z4028,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1322,(R Z5172 u78 78),Z1322,Z1322⟩,⟨(R u107 Z2232 107),Z6440,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u60 Z3067 60),(R Z7508 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u107 Z556 107),Z4331,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 (R u87 Z1600 87) 93),Z5319,(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨(R u109 Z2363 109),(R (R Z6826 u68 68) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3324,(R Z7747 u64 64),Z3324,Z3324⟩⟩,⟨⟨Z905,Z4704,Z905,Z905⟩,⟨(R u107 Z1827 107),Z5501,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2575,(R (R Z7006 u30 30) u94 94),Z2575,Z2575⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3824,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1128,(R Z5068 u78 78),Z1128,Z1128⟩,⟨(R Z2047 u104 104),(R Z6012 u68 68),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u87 Z2828 87),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z365,(R Z4152 u78 78),Z365,Z365⟩,⟨(R Z1355 u94 94),Z5202,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z6586 u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u109 Z3143 109),(R (R Z7598 u30 30) u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u45 Z627 45),Z4448,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5380,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2477,(R (R (R Z6873 u64 64) u68 68) u104 104),Z2477,Z2477⟩,⟨Z3388,(R (R (R Z7784 u30 30) u94 94) u104 104),Z3388,Z3388⟩⟩,⟨⟨Z934,(R Z4763 u78 78),Z934,Z934⟩,⟨Z1861,Z5637,Z1861,Z1861⟩,⟨Z2628,(R (R Z7086 u30 30) u94 94),Z2628,Z2628⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40060 ok40060)
