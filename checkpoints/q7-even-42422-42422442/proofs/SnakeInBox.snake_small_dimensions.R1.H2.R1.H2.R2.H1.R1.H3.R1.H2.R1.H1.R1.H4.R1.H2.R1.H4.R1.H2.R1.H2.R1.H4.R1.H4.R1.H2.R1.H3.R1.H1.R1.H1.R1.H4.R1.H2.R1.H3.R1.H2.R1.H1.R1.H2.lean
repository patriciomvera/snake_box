import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s22781 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9297933715856727310360) (lf 90117) (lf 90117)) (node (lf 29140078370853) (lf 76974940848136) (lf 29140078370853) (lf 29140078370853)) (lf 175926223028272) (lf 16846332147)) (node (node (lf 92919001325701) (lf 116560447045686) (lf 92919001325701) (lf 92919001325701)) (node (lf 129205167022219) (lf 9529851918) (lf 129205167022219) (lf 129205167022219)) (lf 12249124504285601153036) (lf 3350935)) (node (node (lf 1225005488064790536) (lf 7822320301741961707564) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 31339638579237) (lf 828753594659766310) (lf 31339638579237) (lf 31339638579237)) (lf 1728711) (lf 3490145)) (node (node (lf 101715094462601) (lf 1728672) (lf 101715094462601) (lf 101715094462601)) (lf 4362543145) (lf 1135030266232471756) (lf 13423370312))) (node (node (node (lf 1409359877) (lf 9298167903037351002136) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 6789149491433807593480) (lf 1368103) (lf 1368103)) (lf 97926681115943859833552900) (lf 134705544077493)) (node (node (lf 11476770955) (lf 112163608428616) (lf 11476770955) (lf 11476770955)) (node (lf 59926403915789) (lf 9932996628) (lf 59926403915789) (lf 59926403915789)) (lf 1695949) (lf 3440927)) (node (node (lf 12013723795) (lf 9298059833138968330294) (lf 12013723795) (lf 12013723795)) (node (lf 101716973625493) (lf 104465013653546) (lf 101716973625493) (lf 101716973625493)) (lf 729161) (lf 3482023)) (node (node (lf 1269787) (lf 1004396186532397094) (lf 1269787) (lf 1269787)) (lf 833265998702641304) (lf 1925349) (lf 1134999473396146216))) (node (node (node (lf 13221798021) (lf 102265856147496) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 81373255860236) (lf 22542605918217) (lf 22542605918217)) (lf 15503843527) (lf 2056315)) (node (node (lf 112709673787525) (lf 6862945487022662680606) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449485327) (lf 101165807632432) (lf 7449485327) (lf 7449485327)) (lf 1008919579920498832) (lf 3522871)) (node (node (lf 810731505810817156) (lf 1004407179635572744) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091763) (lf 16375513136) (lf 105015777091763) (lf 105015777091763)) (lf 679963) (lf 3383707)) (node (node (lf 105014166282395) (lf 14160822320) (lf 105014166282395) (lf 105014166282395)) (lf 1564735) (lf 7852597349) (lf 109960827043856))) (node (node (node (lf 1122313) (lf 123156845821996) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 101164465455116) (lf 57727649128457) (lf 57727649128457)) (lf 13490495625) (lf 1711436585663037532)) (node (node (lf 113810124972175) (lf 9297978760649094119464) (lf 113810124972175) (lf 113810124972175)) (node (lf 32439284441139) (lf 1310830) (lf 32439284441139) (lf 32439284441139)) (lf 121510330671253) (lf 3391821)) (node (node (lf 12282224791) (lf 14966439950) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651826838) (lf 901228) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1663131) (lf 1135014318682636312)) (node (node (lf 123705863905425) (lf 1728616) (lf 123705863905425) (lf 123705863905425)) (lf 516151) (lf 7047274569) (lf 94568200896536)))) (node (node (node (node (lf 1204357) (lf 8264952076524132401176) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 738678308946083848) (lf 99517413531813) (lf 99517413531813)) (lf 12953575609) (lf 2007157)) (node (node (lf 110512261177481) (lf 109963645616186) (lf 110512261177481) (lf 110512261177481)) (node (lf 8633913990596238000266) (lf 828740403741523982) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 14832738501) (lf 3326221)) (node (node (lf 88520417992841) (lf 7822239241346715402292) (lf 88520417992841) (lf 88520417992841)) (node (lf 64324987412517) (lf 91266713255974) (lf 64324987412517) (lf 64324987412517)) (lf 2023647) (lf 3309923)) (node (node (lf 101715094446217) (lf 14966587496) (lf 101715094446217) (lf 101715094446217)) (lf 106115288719541) (lf 1843297) (lf 13825065027))) (node (node (node (lf 4630618117) (lf 100066161770526) (lf 4630618117) (lf 4630618117)) (node (lf 100616656707719) (lf 9127198728) (lf 100616656707719) (lf 100616656707719)) (lf 125908377247941) (lf 1103514964915290292)) (node (node (lf 11476885643) (lf 138551887888456) (lf 11476885643) (lf 11476885643)) (node (lf 11611226252) (lf 828752502127525924) (lf 11611226252) (lf 11611226252)) (lf 15101190289) (lf 3227941)) (node (node (lf 46730922074117) (lf 8265096213702441074752) (lf 46730922074117) (lf 46730922074117)) (node (lf 828761849185206420) (lf 11409408042) (lf 828761849185206420) (lf 828761849185206420)) (lf 14564368585) (lf 3424633)) (node (node (lf 10671579283) (lf 1004407181648838694) (lf 10671579283) (lf 10671579283)) (lf 11585104751532957909018) (lf 1925351) (lf 954870336271843392))) (node (node (node (lf 4764803079) (lf 113260972589096) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128487) (lf 855771899526365196) (lf 57727649128487) (lf 57727649128487)) (lf 1646665) (lf 1007675)) (node (node (lf 918813498284261508) (lf 7379472335485979164702) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449403407) (lf 10738270256) (lf 7449403407) (lf 7449403407)) (lf 1990867) (lf 3375425)) (node (node (lf 954862087250813060) (lf 122606285062156) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015777091751) (lf 134152364916786) (lf 105015777091751) (lf 105015777091751)) (lf 1827037) (lf 3506559)) (node (node (lf 8191075032088930599054) (lf 116010423009330) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 35738356211743) (lf 7315693637) (lf 123154966773776))) (node (node (node (lf 40133852274697) (lf 105565196386356) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168335525) (lf 9396125708) (lf 101716168335525) (lf 101716168335525)) (lf 5302231115) (lf 25636585582)) (node (node (lf 927820697673220230) (lf 8264979106917989695528) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 92487031319405306755432466) (lf 747687705076613156) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 9003002018649834406036) (lf 3539279)) (node (node (lf 31337759301641) (lf 950349691261059092) (lf 31337759301641) (lf 31337759301641)) (lf 3825655861) (lf 6510321749) (lf 11544059948)) (node (node (lf 1008911880453079192) (lf 1728622) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 106115691405471) (lf 7315742763) (lf 105563317338136)))) (node (node (node (node (lf 1204359) (lf 9297978751853001097240) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 855771899257929736) (lf 125906229469349) (lf 125906229469349)) (lf 565315) (lf 7852564565)) (node (node (lf 7379454313395251101828) (lf 123157785346106) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941055131661) (lf 78072708431886) (lf 26941055131661) (lf 26941055131661)) (lf 1695823) (lf 3178773)) (node (node (lf 9731940489) (lf 7822284277342989189172) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864341) (lf 107763280150566) (lf 64325255864341) (lf 64325255864341)) (lf 9076798002143725928598) (lf 3309929)) (node (node (lf 119309428072601) (lf 122606552743972) (lf 119309428072601) (lf 119309428072601)) (lf 106115288719513) (lf 23623114844) (lf 15033172003))) (node (node (node (lf 10000343173) (lf 112160789856286) (lf 10000343173) (lf 10000343173)) (node (lf 819747502366670982) (lf 9127657480) (lf 819747502366670982) (lf 819747502366670982)) (lf 8412634141899923931268) (lf 135805928259766)) (node (node (lf 9887797105876965343236) (lf 138552156323916) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4228259883) (lf 91270202916902) (lf 4228259883) (lf 4228259883)) (lf 13758963857) (lf 3522857)) (node (node (lf 10182981059645083369476) (lf 1004380791356112904) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1098979476296204436) (lf 12348489776) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 14564270233) (lf 3539321)) (node (node (lf 12550627467) (lf 14966669354) (lf 12550627467) (lf 12550627467)) (lf 138001528610987) (lf 1990891) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 98967589650476) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061861) (lf 91268860657676) (lf 31339370061861) (lf 31339370061861)) (lf 12101532535098123534404) (lf 16846315707)) (node (node (lf 918828891648401540) (lf 9297978755151535980574) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288702993) (lf 12349341752) (lf 3288702993) (lf 3288702993)) (lf 64327135043605) (lf 3506497)) (node (node (lf 3691241495) (lf 14966423564) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841255) (lf 12348915768) (lf 105015642841255) (lf 105015642841255)) (lf 1810587) (lf 13087408144)) (node (node (lf 8191210140077751713934) (lf 122607895380024) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 4362592287) (lf 16443547813) (lf 6862945479326081286160))) (node (node (node (lf 84122371432583) (lf 116560312827956) (lf 84122371432583) (lf 84122371432583)) (node (lf 101166412513444) (lf 738678309348737038) (lf 101166412513444) (lf 101166412513444)) (lf 13758980235) (lf 210014909087806)) (node (node (lf 1187857) (lf 9298023796645367906344) (lf 1187857) (lf 1187857)) (node (lf 102816485367955) (lf 90166933192740) (lf 102816485367955) (lf 102816485367955)) (lf 729111) (lf 3490133)) (node (node (lf 10330573028832560988180) (lf 116008409726996) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 3825655849) (lf 8389369941) (lf 12080144436)) (node (node (lf 303139) (lf 1004410481794383934) (lf 303139) (lf 303139)) (lf 105565935583390) (lf 68726792478797) (lf 116558433779736)))) (node (node (node (node (lf 1597579) (lf 8265042148516679974936) (lf 1597579) (lf 1597579)) (node (lf 8412526040113757855906) (lf 6789140484234552836104) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1663171) (lf 134706483601589)) (node (node (lf 1138699) (lf 113262583201856) (lf 1138699) (lf 1138699)) (node (lf 59926403964941) (lf 9932505108) (lf 59926403964941) (lf 59926403964941)) (lf 1504262753983447054) (lf 3375385)) (node (node (lf 3422724115) (lf 7084387493895012302902) (lf 3422724115) (lf 3422724115)) (node (lf 134702591025331) (lf 91266847965222) (lf 134702591025331) (lf 134702591025331)) (lf 5973385241) (lf 3244397)) (node (node (lf 7969822190145161576596) (lf 1004407181514620964) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973658265) (lf 15101272225) (lf 16912769148))) (node (node (node (lf 11074117765) (lf 138549069316126) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981061849222) (lf 6124958620587021942796) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 98531217785703672605851654) (lf 206715971502136)) (node (node (lf 95117487743115) (lf 123159530176596) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288653839) (lf 91270203424806) (lf 3288653839) (lf 3288653839)) (lf 1843401) (lf 3359031)) (node (node (lf 99516071190661) (lf 122604673695752) (lf 99516071190661) (lf 99516071190661)) (node (lf 11437260579666835947542) (lf 13153894448) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 1007709) (lf 3391869)) (node (node (lf 1288063580369010702) (lf 1728560) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 1126004372998078634) (lf 1990819) (lf 98965710602256))) (node (node (node (lf 13355835527) (lf 109962706092076) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999397) (lf 801717702841729036) (lf 57728185999397) (lf 57728185999397)) (lf 13490512069) (lf 14020088513050675347548)) (node (node (lf 5301739535) (lf 7084360464600666636328) (lf 5301739535) (lf 5301739535)) (node (lf 26941055115281) (lf 12751994942) (lf 26941055115281) (lf 26941055115281)) (lf 134705007239381) (lf 3342661)) (node (node (lf 12282175639) (lf 122605076348942) (lf 12282175639) (lf 12282175639)) (node (lf 7010591510958326464662) (lf 13154222148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1728715) (lf 878294296514854936)) (node (node (lf 106113677910161) (lf 14161526846) (lf 106113677910161) (lf 106113677910161)) (lf 4228341791) (lf 7047274535) (lf 9298077826646756917264))) (node (node (node (lf 110511187370119) (lf 105565330604086) (lf 110511187370119) (lf 110511187370119)) (node (lf 3959791659) (lf 10738581518) (lf 3959791659) (lf 3959791659)) (lf 1679437) (lf 16913268928)) (node (node (lf 26939175837705) (lf 7379508371979579588652) (lf 26939175837705) (lf 26939175837705)) (node (lf 8929043885775664726162) (lf 104464611000356) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1827033) (lf 3375457)) (node (node (lf 88520954929301) (lf 14161281072) (lf 88520954929301) (lf 88520954929301)) (lf 4362543157) (lf 16980386013) (lf 12483584058)) (node (node (lf 1368227) (lf 134154579509356) (lf 1368227) (lf 1368227)) (lf 35738356228145) (lf 909391) (lf 6715389545532692463640))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 6715425574329711493144) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88253503491431971867082756) (lf 630578721601978376) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1441187619047669808) (lf 16443662515)) (node (node (lf 110511187370117) (lf 123157516910646) (lf 110511187370117) (lf 110511187370117)) (node (lf 837764100167843978) (lf 855761998687109134) (lf 837764100167843978) (lf 837764100167843978)) (lf 13758980293) (lf 3293449)) (node (node (lf 79724190736521) (lf 9298059827641410191404) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638579221) (lf 11140464678) (lf 31339638579221) (lf 31339638579221)) (lf 2023635) (lf 3514795)) (node (node (lf 88520954912905) (lf 1826976) (lf 88520954912905) (lf 88520954912905)) (lf 4362543129) (lf 1843423) (lf 13691805772))) (node (node (node (lf 4630585349) (lf 92369580261406) (lf 4630585349) (lf 4630585349)) (node (lf 3691323431) (lf 91268592222216) (lf 3691323431) (lf 3691323431)) (lf 117111747322053) (lf 1135041812513980628)) (node (node (lf 13624254603) (lf 113263120072776) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 134150351650836) (lf 95119232770189) (lf 95119232770189)) (lf 15101190345) (lf 3473695)) (node (node (lf 12013756563) (lf 9298086854736732602422) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025317) (lf 107763548586026) (lf 134702591025317) (lf 134702591025317)) (lf 5973286937) (lf 3252619)) (node (node (lf 2080595987) (lf 122606686961702) (lf 2080595987) (lf 2080595987)) (lf 864792845495894168) (lf 1990885) (lf 878307492667850806))) (node (node (node (lf 7231862348606289805445) (lf 105564391079976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112241189) (lf 87970325856268) (lf 57727112241189) (lf 57727112241189)) (lf 13893165191) (lf 1024123)) (node (node (lf 112711552868493) (lf 7084306415907579953182) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449436199) (lf 1310768) (lf 7449436199) (lf 7449436199)) (lf 696403) (lf 3178809)) (node (node (lf 954846693886673028) (lf 122604674154504) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107957927) (lf 104460987121712) (lf 101717107957927) (lf 101717107957927)) (lf 1007691) (lf 3408255)) (node (node (lf 105014166282391) (lf 14966128688) (lf 105014166282391) (lf 105014166282391)) (lf 35738356244535) (lf 7047258181) (lf 112159850332176))) (node (node (node (lf 13745036271623) (lf 138550008840236) (lf 13745036271623) (lf 13745036271623)) (node (lf 57728185999369) (lf 104463000387596) (lf 57728185999369) (lf 57728185999369)) (lf 119310502109321) (lf 16980599029)) (node (node (lf 113810124955787) (lf 7084387486198430908456) (lf 113810124955787) (lf 113810124955787)) (node (lf 63225878454323) (lf 16375873652) (lf 63225878454323) (lf 63225878454323)) (lf 134704470204565) (lf 3359055)) (node (node (lf 12282159239) (lf 1004407180038225934) (lf 12282159239) (lf 12282159239)) (node (lf 1515577) (lf 16375513196) (lf 1515577) (lf 1515577)) (lf 2056347) (lf 13087522846)) (node (node (lf 123708011454617) (lf 1826920) (lf 123708011454617) (lf 123708011454617)) (lf 4228309023) (lf 7047028777) (lf 98966247473176)))) (node (node (node (node (lf 1335429) (lf 9297969744653746339864) (lf 1335429) (lf 1335429)) (node (lf 95119098552453) (lf 87970057420808) (lf 95119098552453) (lf 95119098552453)) (lf 12953575585) (lf 8389566579)) (node (node (lf 110512261243017) (lf 112162668904506) (lf 110512261243017) (lf 110512261243017)) (node (lf 1053944578863022218) (lf 107761669537806) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 13758931085) (lf 3375377)) (node (node (lf 9731956873) (lf 9297978767246163886132) (lf 9731956873) (lf 9731956873)) (node (lf 64324987412501) (lf 101166210285606) (lf 64324987412501) (lf 64324987412501)) (lf 1826967) (lf 3342691)) (node (node (lf 119307280490633) (lf 14966587500) (lf 119307280490633) (lf 119307280490633)) (lf 101717107974313) (lf 193520556802136) (lf 13826023502))) (node (node (node (lf 4630683653) (lf 102265185058846) (lf 4630683653) (lf 4630683653)) (node (lf 127005875314855) (lf 74773770403848) (lf 127005875314855) (lf 127005875314855)) (lf 117111747289221) (lf 1135041811574325428)) (node (node (lf 13624500363) (lf 113263388508236) (lf 13624500363) (lf 13624500363)) (node (lf 95119165653132) (lf 11007164452) (lf 95119165653132) (lf 95119165653132)) (lf 1695889) (lf 3326245)) (node (node (lf 46732801155093) (lf 9298113881832055013440) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296319140) (lf 134151828045866) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 14564368537) (lf 3449251)) (node (node (lf 10671579275) (lf 122606687420454) (lf 10671579275) (lf 10671579275)) (lf 11585104751532957843482) (lf 1990887) (lf 1135014321366990912))) (node (node (node (lf 4764852231) (lf 116559507521576) (lf 4764852231) (lf 4764852231)) (node (lf 31338833174537) (lf 87970326364172) (lf 31338833174537) (lf 31338833174537)) (lf 57729259987013) (lf 16980599027)) (node (node (lf 7527046280383705464964) (lf 6863008537417445982238) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600015) (lf 10738319408) (lf 7449600015) (lf 7449600015)) (lf 1728659) (lf 3408193)) (node (node (lf 1237015) (lf 1004393985764278284) (lf 1237015) (lf 1237015)) (node (lf 135802505339063) (lf 104465953177656) (lf 135802505339063) (lf 135802505339063)) (lf 1810643) (lf 3539327)) (node (node (lf 8191210140627843104918) (lf 14161477688) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362592311) (lf 7315693605) (lf 138548129792016))) (node (node (node (lf 40134926016521) (lf 109963242962996) (lf 40134926016521) (lf 40134926016521)) (node (lf 92919941079177) (lf 9396142092) (lf 92919941079177) (lf 92919941079177)) (lf 7181279307) (lf 25636585534)) (node (node (lf 927828394321764490) (lf 9297996775047603634216) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 102816619602099) (lf 93469494558756) (lf 102816619602099) (lf 102816619602099)) (lf 9002984002601856041108) (lf 3375445)) (node (node (lf 31337759285257) (lf 116008409235476) (lf 31337759285257) (lf 31337759285257)) (lf 35737953558553) (lf 6510321741) (lf 13087637548)) (node (node (lf 1008911880453079184) (lf 1826926) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 106115691372703) (lf 16846250155) (lf 109961363914776)))) (node (node (node (node (lf 1597575) (lf 7822257240352062128152) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 87970057928712) (lf 99517413499013) (lf 99517413499013)) (lf 581699) (lf 7852433461)) (node (node (lf 7379454317793297612932) (lf 138550948364346) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926672416811) (lf 10738630676) (lf 59926672416811) (lf 59926672416811)) (lf 1504262753983479878) (lf 3277077)) (node (node (lf 10805715085) (lf 9298023803242437673012) (lf 10805715085) (lf 10805715085)) (node (lf 64324987297813) (lf 11140923430) (lf 64324987297813) (lf 64324987297813)) (lf 1777753) (lf 3342697)) (node (node (lf 119309428007049) (lf 1004403882979688484) (lf 119309428007049) (lf 119309428007049)) (lf 101717107875993) (lf 23623114840) (lf 15033720928))) (node (node (node (lf 11074084997) (lf 113260301500446) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981128999074) (lf 9127690248) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 8412670170696942895236) (lf 7852597305)) (node (node (lf 9887797121270329483274) (lf 116562057658446) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3288686607) (lf 828753601639153702) (lf 3288686607) (lf 3288686607)) (lf 1843405) (lf 3162419)) (node (node (lf 99516071190675) (lf 122606285029384) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 855785088431358000) (lf 1499191) (lf 1499191)) (lf 1008925627771322520) (lf 3187075)) (node (node (lf 1302559) (lf 122606955905066) (lf 1302559) (lf 1302559)) (lf 102816351084699) (lf 1925315) (lf 86871082516496))) (node (node (node (lf 13355786375) (lf 100067101294636) (lf 13355786375) (lf 13355786375)) (node (lf 26940786647049) (lf 747674510937079820) (lf 26940786647049) (lf 26940786647049)) (lf 12101460469257547055112) (lf 16846250171)) (node (node (lf 1171471) (lf 7084387480700872769566) (lf 1171471) (lf 1171471)) (node (lf 4362477609) (lf 855785095008075832) (lf 4362477609) (lf 4362477609)) (lf 102762974726248130400632900) (lf 3522881)) (node (node (lf 10268893331) (lf 1098994316951322636) (lf 10268893331) (lf 10268893331)) (node (lf 100617327796375) (lf 12348932152) (lf 100617327796375) (lf 100617327796375)) (lf 1827019) (lf 878294295977984016)) (node (node (lf 88521357598865) (lf 116010825646136) (lf 88521357598865) (lf 88521357598865)) (lf 4228341815) (lf 15369543845) (lf 9297915697060171284496))) (node (node (node (lf 92918464454791) (lf 123157382692916) (lf 92918464454791) (lf 92918464454791)) (node (lf 92919873962120) (lf 747685508603494414) (lf 92919873962120) (lf 92919873962120)) (lf 15772278987) (lf 2072801)) (node (node (lf 9346855575561) (lf 8265060171711282511912) (lf 9346855575561) (lf 9346855575561)) (node (lf 102816619585683) (lf 97867541135396) (lf 102816619585683) (lf 102816619585683)) (lf 581655) (lf 3359063)) (node (node (lf 84628054252196339615170568) (lf 122606553661476) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 3825655833) (lf 8389369933) (lf 13087703092)) (node (node (lf 319523) (lf 122608298033214) (lf 319523) (lf 319523)) (lf 105565935550622) (lf 68726792233005) (lf 123155503644696)))) (node (node (node (node (lf 1597587) (lf 9298059816646293913624) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 90169080578056) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1613893) (lf 139104664461525)) (node (node (lf 1006739467) (lf 116561118134336) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 81371108605972) (lf 26941055082509) (lf 26941055082509)) (lf 12322920480632667160590) (lf 3424537)) (node (node (lf 10134659219) (lf 8264979114614571089974) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 11408900138) (lf 99517816152213) (lf 99517816152213)) (lf 6510288969) (lf 3309933)) (node (node (lf 7969822186296669536392) (lf 122606553202724) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288604825) (lf 1843361) (lf 16913031292))) (node (node (node (lf 13221601413) (lf 94569274638376) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 78074720927756) (lf 1384489) (lf 1384489)) (lf 13893181639) (lf 206715971371064)) (node (node (lf 112709673787531) (lf 138552693194836) (lf 112709673787531) (lf 112709673787531)) (node (lf 7449485351) (lf 93469226172458) (lf 7449485351) (lf 7449485351)) (lf 15101141137) (lf 3408183)) (node (node (lf 117108257235077) (lf 1004403881100640264) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437233557518980268054) (lf 852016) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 761883) (lf 3416479)) (node (node (lf 1288063580368977934) (lf 1826864) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 1126004372998078618) (lf 8929278100447367282850) (lf 100065222246416))) (node (node (node (lf 11208417415) (lf 112161729380396) (lf 11208417415) (lf 11208417415)) (node (lf 57727112224777) (lf 9395634188) (lf 57727112224777) (lf 57727112224777)) (lf 110514274869385) (lf 1711436586065756268)) (node (node (lf 5301854223) (lf 7084369471799921393704) (lf 5301854223) (lf 5301854223)) (node (lf 35737416605713) (lf 13154648132) (lf 35737416605713) (lf 35737416605713)) (lf 134704738771141) (lf 3293511)) (node (node (lf 10671546515) (lf 950360685974847502) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651925158) (lf 13154238532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2056403) (lf 878301993096364056)) (node (node (lf 123705863954577) (lf 14966833214) (lf 123705863954577) (lf 123705863954577)) (lf 516155) (lf 16577781927) (lf 9298113855443775946768))) (node (node (node (lf 110512261111943) (lf 109963377180726) (lf 110512261111943) (lf 110512261111943)) (node (lf 32438613270539) (lf 87970460581902) (lf 32438613270539) (lf 32438613270539)) (lf 59928551661581) (lf 3162371)) (node (node (lf 10035244958226898321416) (lf 7379517379178834346028) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8929061900174174208146) (lf 11006738468) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1777863) (lf 3408225)) (node (node (lf 84122774184073) (lf 14966587440) (lf 84122774184073) (lf 84122774184073)) (lf 31339638497305) (lf 14832804045) (lf 13087752250)) (node (node (lf 1400995) (lf 720652915320127496) (lf 1400995) (lf 1400995)) (lf 1441187619047669808) (lf 7852679219) (lf 7379472332187444281368))))) (node (node (node (node (node (lf 1106053) (lf 7084360455804573614104) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044227608610) (lf 720654014831771656) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 175926222979120) (lf 16846315699)) (node (node (lf 92919001391241) (lf 138550679928886) (lf 92919001391241) (lf 92919001391241)) (node (lf 1053944578930204834) (lf 78072573722638) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13758980237) (lf 3244301)) (node (node (lf 88520417992845) (lf 8265096202707324796972) (lf 88520417992845) (lf 88520417992845)) (node (lf 64325255864371) (lf 855775192826642470) (lf 64325255864371) (lf 64325255864371)) (lf 1728663) (lf 3539297)) (node (node (lf 101715631349909) (lf 116011228725310) (lf 101715631349909) (lf 101715631349909)) (lf 3825541145) (lf 1827023) (lf 13825064995))) (node (node (node (lf 1409392645) (lf 94568603549726) (lf 1409392645) (lf 1409392645)) (node (lf 6912663591) (lf 747672311913824264) (lf 6912663591) (lf 6912663591)) (lf 125908377215173) (lf 1135041812513980596)) (node (node (lf 10403045515) (lf 116561655005256) (lf 10403045515) (lf 10403045515)) (node (lf 95119165653132) (lf 747687708834709540) (lf 95119165653132) (lf 95119165653132)) (lf 1695945) (lf 3490079)) (node (node (lf 7748434236364146507923) (lf 9298113878533520130106) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 11409358890) (lf 134702591025301) (lf 134702591025301)) (lf 729113) (lf 3375481)) (node (node (lf 2080595979) (lf 14161330214) (lf 2080595979) (lf 2080595979)) (lf 864792845361676440) (lf 1876163) (lf 954870335600754742))) (node (node (node (lf 1006706695) (lf 109962437656616) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061863) (lf 828750301762093068) (lf 31339370061863) (lf 31339370061863)) (lf 15503777927) (lf 8389615675)) (node (node (lf 112711552835717) (lf 8264898036627138740254) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449436175) (lf 104464342564912) (lf 7449436175) (lf 7449436175)) (lf 1745107) (lf 3391803)) (node (node (lf 954862087250813074) (lf 1004380791624548364) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 101717107957911) (lf 7382859824) (lf 101717107957911) (lf 101717107957911)) (lf 614427) (lf 3441023)) (node (node (lf 105014166282383) (lf 134154579509296) (lf 105014166282383) (lf 105014166282383)) (lf 4362592315) (lf 7047258149) (lf 113259361976336))) (node (node (node (lf 13745036271621) (lf 100067638165556) (lf 13745036271621) (lf 13745036271621)) (node (lf 89464347826477860678582280) (lf 107761535320076) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14564270217) (lf 16980549853)) (node (node (lf 113810124955783) (lf 7600896320263237877800) (lf 113810124955783) (lf 113810124955783)) (node (lf 92484965266054652776169490) (lf 747687701318516772) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 9003002018649834406084) (lf 3440975)) (node (node (lf 1253401) (lf 122605076807694) (lf 1253401) (lf 1253401)) (lf 31339772813353) (lf 9224371956932425629850) (lf 11275624488)) (node (node (lf 864779649745617040) (lf 1728620) (lf 864779649745617040) (lf 864779649745617040)) (lf 516127) (lf 13282128667113555558440) (lf 100065759117336)))) (node (node (node (node (lf 1597573) (lf 7084369463003828371480) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 828750301493657608) (lf 125905692598437) (lf 125905692598437)) (lf 12953526433) (lf 8389566549)) (node (node (lf 6198790635083801870468) (lf 113262180548666) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1417261) (lf 9530343438) (lf 1417261) (lf 1417261)) (lf 14832738445) (lf 3457297)) (node (node (lf 10805715087) (lf 7527136372163099492404) (lf 10805715087) (lf 10805715087)) (node (lf 31339638464533) (lf 828753597881057318) (lf 31339638464533) (lf 31339638464533)) (lf 1630359) (lf 3178857)) (node (node (lf 101715631349897) (lf 14966587502) (lf 101715631349897) (lf 101715631349897)) (lf 101717107974297) (lf 193520556802136) (lf 14228414548))) (node (node (node (lf 4630814725) (lf 105563719991326) (lf 4630814725) (lf 4630814725)) (node (lf 127004935774343) (lf 101164197019656) (lf 127004935774343) (lf 127004935774343)) (lf 8412670172896167502018) (lf 16577880247)) (node (node (lf 1155085) (lf 116561923440716) (lf 1155085) (lf 1155085)) (node (lf 11611177100) (lf 90170691747876) (lf 11611177100) (lf 11611177100)) (lf 15101173961) (lf 3326247)) (node (node (lf 10182836929063844724740) (lf 8265096218100487585864) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098979476296319124) (lf 11945787440) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 15101272265) (lf 3473785)) (node (node (lf 12550660251) (lf 122606687469606) (lf 12550660251) (lf 12550660251)) (lf 105015911276715) (lf 1892547) (lf 1135017070347386952))) (node (node (node (lf 9597689991) (lf 123156577386536) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999399) (lf 90169349013516) (lf 57728185999399) (lf 57728185999399)) (lf 57729259986953) (lf 16980599019)) (node (node (lf 918828891648401546) (lf 7084369466302363254814) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288703017) (lf 134151156957232) (lf 3288703017) (lf 3288703017)) (lf 1744981) (lf 3440961)) (node (node (lf 2080579607) (lf 950360685840629772) (lf 2080579607) (lf 2080579607)) (node (lf 101717107859607) (lf 107764488110136) (lf 101717107859607) (lf 101717107859607)) (lf 1810635) (lf 878285499884830736)) (node (node (lf 8191210140627843104910) (lf 14966784056) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4362592287) (lf 6778560549) (lf 6198817656675055681552))) (node (node (node (lf 40134926082057) (lf 112162266251316) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168319113) (lf 134149814779916) (lf 101716168319113) (lf 101716168319113)) (lf 13893214411) (lf 210014909087806)) (node (node (lf 927828394321764486) (lf 7527136365566029725736) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 100617462112403) (lf 828752495148138532) (lf 100617462112403) (lf 100617462112403)) (lf 9003002017000365523092) (lf 3391829)) (node (node (lf 10330428896601853558792) (lf 14161182740) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 4362543159) (lf 8389402717) (lf 12080021539)) (node (node (lf 8265006124671624741008) (lf 16376291444) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 105015911309471) (lf 15772246187) (lf 112160387203096)))) (node (node (node (node (lf 1204363) (lf 7822284261949826400280) (lf 1204363) (lf 1204363)) (node (lf 125906229502117) (lf 6125057697579801018376) (lf 125906229502117) (lf 125906229502117)) (lf 1614019) (lf 68727329169461)) (node (node (lf 7379454317793767399558) (lf 109964048269376) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 24741897609229) (lf 90169885884436) (lf 24741897609229) (lf 24741897609229)) (lf 1504245711217672206) (lf 3293461)) (node (node (lf 10805715081) (lf 9298077846437966217268) (lf 10805715081) (lf 10805715081)) (node (lf 101716973740197) (lf 11140956198) (lf 101716973740197) (lf 101716973740197)) (lf 6510288981) (lf 3178861)) (node (node (lf 6789122479188201341064) (lf 14161313828) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288703145) (lf 15101305049) (lf 15033172035))) (node (node (node (lf 13221568645) (lf 116558836432926) (lf 13221568645) (lf 13221568645)) (node (lf 1035920284480454790) (lf 9127706632) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 8412670172895966150788) (lf 7047159865)) (node (node (lf 9887797121270128132100) (lf 123159127523406) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7449485355) (lf 11141382182) (lf 7449485355) (lf 7449485355)) (lf 15101173905) (lf 3309875)) (node (node (lf 117108257235091) (lf 1004392885984198664) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638441930803) (lf 101162049536048) (lf 34638441930803) (lf 34638441930803)) (lf 761939) (lf 3219847)) (node (node (lf 1288046537603203086) (lf 116010825220144) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 138001260109995) (lf 1925283) (lf 92368640737296))) (node (node (node (lf 10134610055) (lf 102266124582956) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128485) (lf 747674511339733004) (lf 57727649128485) (lf 57727649128485)) (lf 12101532535098123534344) (lf 1135045111048913082)) (node (node (lf 2080514063) (lf 8264979101420431556638) (lf 2080514063) (lf 2080514063)) (node (lf 3288670225) (lf 882806692772347960) (lf 3288670225) (lf 3288670225)) (lf 102762089264516544363790356) (lf 3547567)) (node (node (lf 10671562903) (lf 122606285078542) (lf 10671562903) (lf 10671562903)) (node (lf 105015642742935) (lf 134152767569976) (lf 105015642742935) (lf 105015642742935)) (lf 2056415) (lf 1135014318145765392)) (node (node (lf 106113677910169) (lf 116010825662520) (lf 106113677910169) (lf 106113677910169)) (lf 34638576148511) (lf 7449944167) (lf 9297978747454954586128))) (node (node (node (lf 110510650499207) (lf 138550545711156) (lf 110510650499207) (lf 110510650499207)) (node (lf 101166412513416) (lf 87970460073998) (lf 101166412513416) (lf 101166412513416)) (lf 13893197963) (lf 2072769)) (node (node (lf 26939175854093) (lf 9298113868637915480104) (lf 26939175854093) (lf 26939175854093)) (node (lf 133603213631667) (lf 101166076067876) (lf 133603213631667) (lf 133603213631667)) (lf 1540279456575832086) (lf 3424599)) (node (node (lf 10330573028832560988168) (lf 122606687879206) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 35737953542185) (lf 15101305045) (lf 12215148598)) (node (node (lf 417827) (lf 122608298082366) (lf 417827) (lf 417827)) (lf 105015844192414) (lf 13429788191944845590572) (lf 138548666662936)))) (node (node (node (node (lf 7158066364012550996100) (lf 8265096191712208519192) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 738665112659066888) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 46734412161093) (lf 139104664461493)) (node (node (lf 9597722763) (lf 123158187999296) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416805) (lf 97866467393556) (lf 59926672416805) (lf 59926672416805)) (lf 999912930287337614) (lf 3490073)) (node (node (lf 10403094675) (lf 7527136373262611120182) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573477) (lf 855777391849898026) (lf 134702322573477) (lf 134702322573477)) (lf 794713) (lf 3342701)) (node (node (lf 7969822190145161576584) (lf 116009483468836) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 864792845495992488) (lf 106994141370981130044981282) (lf 900827139132686376))) (node (node (node (lf 11074183301) (lf 98967321215016) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663461) (lf 639588120282644492) (lf 26940786663461) (lf 26940786663461)) (lf 15503794375) (lf 206715166064696)) (node (node (lf 112711552835723) (lf 138553498501216) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228259855) (lf 11409817642) (lf 4228259855) (lf 4228259855)) (lf 1646737) (lf 3424567)) (node (node (lf 117110136316053) (lf 14161084424) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437260579666835849238) (lf 884784) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 680011) (lf 3506557)) (node (node (lf 88521357615255) (lf 116011227922480) (lf 88521357615255) (lf 88521357615255)) (lf 1126004372998013082) (lf 1876069) (lf 102264245534736))) (node (node (node (lf 13356032135) (lf 113261241024556) (lf 13356032135) (lf 13356032135)) (node (lf 31339370061833) (lf 76972793659404) (lf 31339370061833) (lf 31339370061833)) (lf 13490512009) (lf 1711436586065756252)) (node (node (lf 87420906365067) (lf 7822239234749645635624) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416572945) (lf 1310824) (lf 35737416572945) (lf 35737416572945)) (lf 119311307415701) (lf 3424585)) (node (node (lf 12282159251) (lf 1004403881503293454) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 884840) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1728667) (lf 878307490654584856)) (node (node (lf 123708011454623) (lf 14161576004) (lf 123708011454623) (lf 123708011454623)) (lf 4228341791) (lf 15503777959) (lf 86871619387416))) (node (node (node (lf 84122371432581) (lf 112162400469046) (lf 84122371432581) (lf 84122371432581)) (node (lf 102815948431499) (lf 747675610717143054) (lf 102815948431499) (lf 102815948431499)) (lf 12249124504285601153092) (lf 3260675)) (node (node (lf 1224988445433233416) (lf 7379535393577343860780) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8929061901273685835922) (lf 134151425392676) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 2023641) (lf 3440993)) (node (node (lf 88520954929289) (lf 122607493185586) (lf 88520954929289) (lf 88520954929289)) (lf 3825639465) (lf 16980353237) (lf 12886237248)) (node (node (lf 1466531) (lf 6124949611188743929864) (lf 1466531) (lf 1466531)) (lf 1441187619047669808) (lf 8255332403) (lf 7822194189957278826520))))) (node (node (node (node (node (lf 1138821) (lf 7822230218754297856024) (lf 1138821) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 78074452492296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691389089) (lf 9224480056519836713138)) (node (node (lf 110511187435657) (lf 105565599039546) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053936882281627786) (lf 101164599672846) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 112713566560397) (lf 3293453)) (node (node (lf 9731956877) (lf 7084369478396991160372) (lf 9731956877) (lf 9731956877)) (node (lf 29140480991253) (lf 91266444820518) (lf 29140480991253) (lf 29140480991253)) (lf 1827015) (lf 3162467)) (node (node (lf 119307817394325) (lf 122608298491966) (lf 119307817394325) (lf 119307817394325)) (lf 94298575369917379513745432) (lf 1826975) (lf 13825761358))) (node (node (node (lf 2483134469) (lf 98966650126366) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 828737101985349640) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 117111478853765) (lf 1135041812513849524)) (node (node (lf 11476787339) (lf 123158724870216) (lf 11476787339) (lf 11476787339)) (node (lf 11611226276) (lf 90170691289124) (lf 11611226276) (lf 11611226276)) (lf 1843407) (lf 3522847)) (node (node (lf 1220629) (lf 7822338327135587500096) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 11409391658) (lf 134702322458773) (lf 134702322458773)) (lf 15101272277) (lf 3408249)) (node (node (lf 3959676955) (lf 14966636582) (lf 3959676955) (lf 3959676955)) (lf 1531963) (lf 1876131) (lf 1135014320695902262))) (node (node (node (lf 2617319431) (lf 112161460944936) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663433) (lf 10738565132) (lf 26940786663433) (lf 26940786663433)) (lf 8486430125394151096454) (lf 1007731)) (node (node (lf 774698310208405636) (lf 9297915704756752678942) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449600039) (lf 107762877497392) (lf 7449600039) (lf 7449600039)) (lf 1728707) (lf 3350935)) (node (node (lf 954862087049461892) (lf 950340894631034892) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802102669491) (lf 101167015591986) (lf 135802102669491) (lf 135802102669491)) (lf 1007643) (lf 3473791)) (node (node (lf 105014032031887) (lf 14161428530) (lf 105014032031887) (lf 105014032031887)) (lf 4362592311) (lf 7852630117) (lf 116557896908816))) (node (node (node (lf 22541666230281) (lf 102266661453876) (lf 22541666230281) (lf 22541666230281)) (node (lf 89464347826477860678565896) (lf 9396092940) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 972888033719779464) (lf 139105000128732)) (node (node (lf 711647915559436422) (lf 7822257249148155150376) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 92487031301390908245950482) (lf 6789149506826970382372) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 8117540287063797563540) (lf 3457359)) (node (node (lf 31337759301653) (lf 122605076856846) (lf 31337759301653) (lf 31337759301653)) (lf 31339772813337) (lf 1810525) (lf 13087604776)) (node (node (lf 1008894837821472912) (lf 1826924) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 106115691405495) (lf 7449976939) (lf 102264782405656)))) (node (node (node (node (lf 1138823) (lf 7822239225953552613400) (lf 1138823) (lf 1138823)) (node (lf 99517145063557) (lf 10738532360) (lf 99517145063557) (lf 99517145063557)) (lf 106115624272032) (lf 8389566517)) (node (node (lf 7379382255801213173892) (lf 116560715481146) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055131685) (lf 9530359822) (lf 26941055131685) (lf 26941055131685)) (lf 990904631520952460) (lf 3522833)) (node (node (lf 88520417976457) (lf 7600923348458071916596) (lf 88520417976457) (lf 88520417976457)) (node (lf 64325255864357) (lf 104464745218086) (lf 64325255864357) (lf 64325255864357)) (lf 2023575) (lf 3211625)) (node (node (lf 119307817394313) (lf 1004393987374891044) (lf 119307817394313) (lf 119307817394313)) (lf 106115288719529) (lf 193520556802136) (lf 14228676692))) (node (node (node (lf 9463472261) (lf 109961766567966) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298439) (lf 828737105206640648) (lf 127005875298439) (lf 127005875298439)) (lf 7822338331541218279556) (lf 16577781943)) (node (node (lf 42334217707533) (lf 123158993305676) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288686631) (lf 765703206855852070) (lf 3288686631) (lf 3288686631)) (lf 1679561) (lf 3457321)) (node (node (lf 83418980840614172431630340) (lf 9298167936022699835476) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1098977826827436180) (lf 97863783039024) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15101272217) (lf 3506553)) (node (node (lf 12550627475) (lf 14161362986) (lf 12550627475) (lf 12550627475)) (lf 105015911211163) (lf 1892515) (lf 1135023667417153620))) (node (node (node (lf 10134560903) (lf 138549740404776) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241161) (lf 747674507178983436) (lf 57727112241161) (lf 57727112241161)) (lf 57729259970569) (lf 16980598971)) (node (node (lf 918828891447050372) (lf 8264961087021922041886) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362477613) (lf 11946688562) (lf 4362477613) (lf 4362477613)) (lf 51132995510293) (lf 3473729)) (node (node (lf 3691192343) (lf 14161117196) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669479) (lf 12348883000) (lf 135802102669479) (lf 135802102669479)) (lf 2056413) (lf 10939924496)) (node (node (lf 8191210140627843072142) (lf 1004407182856798264) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 532543) (lf 16443547845) (lf 6715371526736136437776))) (node (node (node (lf 79791760605864921497911300) (lf 113261777895476) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 828755251310133384) (lf 76973062553612) (lf 828755251310133384) (lf 828755251310133384)) (lf 15772262603) (lf 25636487230)) (node (node (lf 927828394254614662) (lf 7822284270745919422504) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 133602945179827) (lf 11006246948) (lf 133602945179827) (lf 133602945179827)) (lf 729159) (lf 3473749)) (node (node (lf 10330573011789929414664) (lf 14966489108) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 31339772715033) (lf 6241820749) (lf 12080930868)) (node (node (lf 1008911880453030032) (lf 16376389748) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 105565935583414) (lf 137454725709994) (lf 113259898847256)))) (node (node (node (node (lf 1335435) (lf 7822320290746845429784) (lf 1335435) (lf 1335435)) (node (lf 6641602578041397330052) (lf 738665108900970504) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1630403) (lf 139104664576213)) (node (node (lf 7379454317793767399556) (lf 112163071557696) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926403964965) (lf 93468420816916) (lf 59926403964965) (lf 59926403964965)) (lf 1504262753983479822) (lf 3326229)) (node (node (lf 720655664502898824) (lf 9298113875234985246772) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101716973740181) (lf 11140972582) (lf 101716973740181) (lf 101716973740181)) (lf 729173) (lf 3195245)) (node (node (lf 7969714099905612644488) (lf 14966620196) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288703129) (lf 1843417) (lf 15033983072))) (node (node (node (lf 10000375941) (lf 123155906297886) (lf 10000375941) (lf 10000375941)) (node (lf 8486322021408760414342) (lf 720654015100207116) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5302198343) (lf 206715971502168)) (node (node (lf 9887797121270329483268) (lf 138552290541646) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4228259879) (lf 91270203375654) (lf 4228259879) (lf 4228259879)) (lf 1679505) (lf 3326259)) (node (node (lf 117110136283283) (lf 1004393985495842824) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772796967) (lf 12751192112) (lf 31339772796967) (lf 31339772796967)) (lf 761931) (lf 3375485)) (node (node (lf 1288063580369010710) (lf 122607894986800) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 855786745484361882) (lf 1990851) (lf 94567664025616))) (node (node (node (lf 11208351879) (lf 105564659515436) (lf 11208351879) (lf 11208351879)) (node (lf 31338833158153) (lf 93467883945996) (lf 31338833158153) (lf 31338833158153)) (lf 12101532535098123517960) (lf 2072701)) (node (node (lf 43432789811215) (lf 7822284265248361283614) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362477585) (lf 101165808025656) (lf 4362477585) (lf 4362477585)) (lf 102762974726248130400632852) (lf 3227973)) (node (node (lf 10268893319) (lf 1004396184921784334) (lf 10268893319) (lf 10268893319)) (node (lf 135802505322663) (lf 12751568958) (lf 135802505322663) (lf 135802505322663)) (lf 1826971) (lf 13087473688)) (node (node (lf 123705863954585) (lf 122607895429176) (lf 123705863954585) (lf 123705863954585)) (lf 4228341815) (lf 7047274567) (lf 9298059812248247402512))) (node (node (node (lf 92919001325703) (lf 102266795671606) (lf 92919001325703) (lf 92919001325703)) (node (lf 101166412497032) (lf 828750301896310798) (lf 101166412497032) (lf 101166412497032)) (lf 8634004080183119200394) (lf 1843393)) (node (node (lf 26939175854089) (lf 9298167911833444024360) (lf 26939175854089) (lf 26939175854089)) (node (lf 8929061901273753084066) (lf 828752498369429540) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1777875) (lf 3318163)) (node (node (lf 10330573028832560971784) (lf 122606956314666) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 35737953542169) (lf 15101305037) (lf 13087719478)) (node (node (lf 1351843) (lf 14966177896) (lf 1351843) (lf 1351843)) (lf 1581121) (lf 13429720636300764741676) (lf 9297915701458217795608)))) (node (node (node (node (lf 872488965) (lf 9298113859841822457880) (lf 872488965) (lf 872488965)) (node (lf 8412526040113556504708) (lf 747672308155727880) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 97926681079912863791333380) (lf 139104664330421)) (node (node (lf 10403029131) (lf 138551351017536) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416781) (lf 101165002326036) (lf 59926672416781) (lf 59926672416781)) (lf 13893214409) (lf 3359007)) (node (node (lf 12013707411) (lf 7822284278442500816950) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 101166478721066) (lf 134702322573461) (lf 134702322573461)) (lf 6510288921) (lf 3285391)) (node (node (lf 7969822190145161560200) (lf 122606553251876) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 864792845495992472) (lf 1892581) (lf 954855485616971816))) (node (node (node (lf 13221666949) (lf 100066832859176) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174565) (lf 666609713886167052) (lf 31338833174565) (lf 31338833174565)) (lf 13490512007) (lf 1693417238545760312)) (node (node (lf 95117487743109) (lf 6715371534432717832222) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449600049) (lf 93469226680362) (lf 7449600049) (lf 7449600049)) (lf 1843345) (lf 3506487)) (node (node (lf 117110136283269) (lf 855758701561626632) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437260579116744491030) (lf 901168) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1007699) (lf 3359103)) (node (node (lf 88521357615247) (lf 122608297689136) (lf 88521357615247) (lf 88521357615247)) (lf 1126002723126591642) (lf 7315726437) (lf 105562780467216))) (node (node (node (lf 7305658333200028598407) (lf 116559775957036) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57728186064937) (lf 97865930522636) (lf 57728186064937) (lf 57728186064937)) (lf 14564270277) (lf 1711436586065690716)) (node (node (lf 87420906365063) (lf 8264961092519480180776) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466419) (lf 1310828) (lf 1466419) (lf 1466419)) (lf 134704738771093) (lf 3457353)) (node (node (lf 10671546503) (lf 14161133582) (lf 10671546503) (lf 10671546503)) (node (lf 9076626847213796245654) (lf 901224) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2056395) (lf 954870333587488792)) (node (node (lf 106113677861009) (lf 14966882372) (lf 106113677861009) (lf 106113677861009)) (lf 4228309023) (lf 135255433986214) (lf 92369177608216))) (node (node (node (lf 92918464454789) (lf 113261912113206) (lf 92918464454789) (lf 92918464454789)) (node (lf 129205167038635) (lf 93468018163726) (lf 129205167038635) (lf 129205167038635)) (lf 12249052438445024641036) (lf 3318163)) (node (node (lf 1225005488064806920) (lf 7527172396562072010796) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 1482805) (lf 93469628776486) (lf 1482805) (lf 1482805)) (lf 1777815) (lf 3473761)) (node (node (lf 101715631349911) (lf 122607895838776) (lf 101715631349911) (lf 101715631349911)) (lf 3825639449) (lf 16980353229) (lf 13087801408)) (node (node (lf 1351717) (lf 630578717843881992) (lf 1351717) (lf 1351717)) (lf 175926223028280) (lf 16577896691) (lf 8264916047727113371672))))))
set_option maxRecDepth 524288 in
private def p22781 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3366060801c89ab130c26a4c7398e61ca265fc38108051a7e1e88381029a149465f869e98cb187c6324cd7829a05c2274c4c50afa13a266ac7010e061b441c08cc099a7019c0ba4cd18986049c26b47418a3a163a378c7030de11a3e36a868e8dc71d043714ccf8c9e30aa666c02f018d05de1f68c2a82db05dc278816c99970f8465e4cc98d721b22663c4f1067930f62628c3c97cb13145f244e58bc61484035843708a90fee1e383fa884b10942724bc5898a15f430f8bc498cb13142be8c64998b05542c381d3039206740cc80dd19892e165838263170933160998c8299871c0438186d119830b4c2024cbb870232ea65fc7410d921c9434c84030c7a09840ba4cbd84460cf265dc2d3080532e62bf8666996f13146324cb58c860f3c6054cb38c760d6e1ad873898730b5c06a8c39080132c61ee8c968d3b149434e4c85990a18ea657c643195132b609f8137003932ae2c38161035a0742654c60f17f1329e32483db0cd532962be8666994711b42b24ca18ac2123a64fc51d16e6184c5fa473f8ada190c611469f8d3e1cfc0db8c9d8a8e19aa34ec1710d3a18ea1adc73b0e4d0d661ac850f06b5326e3228c998c1e197264bc3b9036d32560ac8c938a560662648c389081d323e2a7855107753236261860d09ad303e2c38c0e99170f146054bef836e2fbc2014c898c9219aa612c5510a923092643c087172532165c78726990701f4038801c99030de463fc6130c75317e1c8819d033200c462f4c7d8c1a2fea5fcc51d0ada2fe235dc33907521aec362c73b0d891ae63a086b897932f2435c4c7b98321c92379c7410de613d263cc2df067131de2a38c1089d314ac2744c758c1218ea639c72b0dfa163a369c6d50da531c63a386e78e421b9a637c06902e931761f18c5c98db0f7c5b74c6b8c1e18ea5bcc36916f131a632483d71845319e60d858e87870f0c1ff4c65827a13a2631cb6b003931863218c1098b3161c62c4c5f8b0e0fac62f804d039d317e2c383eb184e2f9c0d4801c98bb190c627cc4f16dd316e28d858c98b30fa45bd4c318d921b443a087030d3e1c0461881b697b713145ed4c578b16053462ac705036e1a9e36a86a698a70f8433546bd8e561af2628c6fd0d371cac34d4c4f833e30425f8cbf1036d31363218c08989713d434c87410de5312636486d10e821c0c34f8701036e311e29d858e98130f2c6048c1497db2fb439f4c2998521a7a622c037028200540674c43858a2cfa620c4c50af613a261fc4c509d130f621184e498772b2c55d82c3156130e636886a5037130de26284e4812f1c0c3804095812a001404b4c3585ae1002619c0d5037530c6278858e985f0bac1db4c2d8c8a1972615c2eb07750d9e1b3833898531d0437c4c278b0e0fac612c1610395308e2c78c218df2307e3a0873f0cd530760d580dd03911b0636a86c097fb1c0438186d08ddb2ff43764c1b8df230663a0873e982f0bac1ae4c15879619aa609c6f916e530461f1866a981f0fb40b08b7a981b0f445fd4c0b8cd6302639f8741180f1b241ff4c058e761ce2601c6f10e061cf432e4c018986145426b8bff97222dca5fec73b0e852fee3218beb0e721cec3a1866a97f319742c78b8d971a1ce25fbc15903311a9638186a497eb18ec5f9c7010e061cba5f8c3ff17df1a7c5f6c7410d912fae321865c97d305545bd4be78356072a103c02d040d2f962bd842309cd2f8e1c1852502e917762ee85db0a212f660fc839d069e14442ee8bd897c300dc067469d8e5e1c0c34e40d18142031a066c0cd000e03425eec1fd17b92f7e2e7862497bb047c18f8bb097b715d42744bd980ba08d25ebc0a7050d2f56208847b08412f4e0fe83190c060be25e8c1fd0b5216c411c801105f92f3e0fe800f002a08e42d582fc8beb179c2fa4bcd8a5214425cbc03f172d2f2e0d881af00392f263a087248cf719ec0014bc78bd615925e2c52909d11c562f385d50bea167438a87330e0d10d620a8434978701742884bc180ae08d238ec2310466003c2d4828a8d031a0438e4bbf83ee01042e9821c8e171674340870a977b16ec00e822f0b760074317816306c12eee00a827d05f52ee60fb85d10c06087c00482f88d87001400382350b520a1a172c11905c91ace35987330d852ede20a80410ba610c234ac4150082174c219467f825e19fc34a4bb589fe0d82391c71b0d0f1bdc34346858d0a1b5e39186d697671c542fb4bb18c060bea5d7c1f70082174c10d46a98e321c8c3544bad8bda02ac14440ed8e821a7a075c0eb001e03b25d5c603063a18a25d4c0ab0ac92e9e31e8ba588061ca439586cc97471cb436fc7210dbd2e862c184c50a4e14425cfc249047a28725cec5eb050d2e6e32986510b752dfe5bf81d1173306ac00e4b97882a138c2e78434972b14c40cd4b938a6206725c8c6fb171f1cec3764b8d8e761bea5c5c37907f511fe234847e88eb11d424e4b89873204f40cd4b878c9e199a5c2ca1f144e09345154b83834e19245c0c1b9077319ac0cfc6a50e061d220cac19f09fe06521dbc3b90ac60eda5bfc15b035207425bec37907fd2dee0d681ca96f30b8419c4b778a4a0dcc31d4b7587922dba5b9c51516e315a42c74b6f82a206da5b6c56b0b17147c2c54b6b813e028c2b245b58b6a168401e821e96d3047c17c4b6783e2081a5b2c0370191) (q (ReplayFast.packedGroup 6 0x3716045839302b22e4a619c3e705d6323a0a4c151186505160a480090289370e306863a9b83001c0474dbf81aa1c5a6dec039018d36ee053801c9b730f6c39f4db787d61c3a07ec8570cee215c33a80fc9b6b0dfc64f4db38c0618a269ac22104e9334e1c28cd298ef18243708b768a3331dc37c416b8d721a620b3c4190ac903f628c87e110be218443184c30ad2190c5b986f90df61bf43828b8f180a1b84347860d1a6a135c32c863b0c6e059c0b586f30896216425284af097a217442d87b708f603f26d8c5d10c4536be5f98b729b5b0f8c39f4dab8df2316a6d4c14d0773190c1dc4da78c86314a619c3df186536962b283bd1b4717b40558286982f13fc27e83e7182d0f661ec81b898db1afc35e86a50e8a31b2667c1ad199d368601c821e9aef2fcc5bb490581ae35dc24b47ff81ae06d23fec6fd0d361be435c814f02e205d40938061065a09d416f82210675146628c87fd0a3e241228cc5190a2a1ffa5bfc06716fd367e36c86aa9a3f054468f4d9186c636426cec5ab0c4911c6238848e9b37025c2c74d998c0218926cbc09d018d36561b4863a9b271b8431d4d9180c206726c7c1590339363660e87209b1701dc0ab81968903150c2404d89835615926c3c4fd0a1e065a5cfc437173d13562b48515083a135266dc5e319b536166b68666976716745d94d83810a06526c0c0850339181e17a86069aff174c21a4d7d8dce1bfa6bdc155033935e61ea81a716dd35de2a281b49aeb01441384d738836182461b4d718abe199a6aacd550e8d3526291860909da106c22b8d4908a535be27981749adb157c2474d6b845635a631785de9acf166c0f740fd81b203f268fc1a71a3d359600881409ac7190c69c4d6199d21592668c60919a1357e1bf863a9abb00dc0634d598dc630646ac4d5b8c5a0bbc3034d598926355e2a1866898ef03b460c8c6d98ee31b2095c37f0c2604ac34e470f835a0bac65583bb076e194c5eb46f58dea1c3a6aac6e7092d354e32186689aa30ed42b243b981aa0f941dc81ba9a9f304463d8b769a9b06b40e84d4b802a0502692c5ab0c45342e0ae8d248dcb1a843728d0a9a730f8c69c8c109a9313cc31981749a8f17e43374cf18c1233c26a2c3730c79350e20e8d349a83053c1b981749a7f10dc24a4d3d806a10ba69dc46f0ac91ca60b187289a731d2469bc6a5037534d62b4860d17232dcc5c884d29a6731c42494d31893234be638866c89ab13545c786fb0b1934b60ad801c9a57190c3354d29839e349e0e481ad07dd349617681248c57173c21846278c56168c3134d238c1a15c4690cc8509ad347e32483d5192d347623484949a3715a4306858d1722135a68cc15b0249345e2768bb7066134262948c3e980330040ba4ced8082174c10f4c018d361bf42c94bd581da2eee37c8592973f11a42494b8985d60d625c1c03f08612dfe1b78d088e7700c401a84e68e6b014c28847338c12049c275472b807a13aa394c15d00391c862958cec8cbb15b432e471f8b0e2dfa38ec56918011c5e1ee8b82840f1734103471383f61c722fac5bf0be91c262e48bd48e0f091c5cf46f7802e2eea172c1f505c91b0e0fd86c28dab14ac5c442e783ea0b9a174c1f505d1107e208841e88431044210420583e2081226bc4c309ad134e26184d2840707c410146b18daa1ac237ac7350e2d1a36390868c8d5f1c8435744f58e5613d2370c72b0e511b6e39d86e08d8f1b1c38946d98d8e1b6221cc6f708711a0e37b86828d271c7c349459d8e66167233dc7330cf51676383859c8cfb1c242ce44f58dea13d221cc6db0871000e33e8002996319240d38cb0844f07cc1134d15802a0bea689c3190c0604841a282f8987b14a42bd8c3c884b15f42124be78b0e2f9a5f4c58717d12f5e0fd8bd6978307e45e04bab8ba22eaa5d8c1fd17612ee618e8bb8973b07ec5ce44758b0a11d210fc1f7043d08760fb821c885b10542164433882a10ca303c4c90c0d04962658124843307dc10c421b83ee086a10bc1f7042d08de0fc8236847307e411c428383f60a0a11ac1f9046908ce0fc8232846307e411844ed898a13b2273c4c509cd13ae26284ea88ef106423b442f882a10ba218c4150861111e20b8446851707ec145428583f60a12144c1fb05110a1e0fd8286893b161424e42fb83fa0bea17ec1fd05f90be60fe82f885ef07f417b4b6983fa2da20e7c587039d07262c381c896f7161c5bd41cb8b0e072a0e6c587039932ae1f68caa975b07ec5d64d1182a6065a687c035011907462c381d09a1b10f42884d0b836a151424a4d09829e341e28f81750b1731442c54d05983a0072681cc7b0c7534062b686430cb933fe0a7833c884b131430d84248877161421d851099fb0f8439f4cfb86220c4c57a4ced8332067409a8c82983b161c60e470387da05841ae46f18de21cf2380c58b0e021c0c3978cec99f3037406f801c99db14941c28cec8cbb147432e4cf78c8a2fe239cc1d7181d1c9e2c181d717d1197631d87270e761ce432e4cf58b1219e2679c38d027a32520dbc14d036d33c60938c3e99df049c0cc43fd97da0ff2676c5e30c7933ae364840099d3193432585ba99cf15442b186668dbb1cac36e4c8b8c92322a672c63d183e1c92671cbf30c79338632483d70cd5337e28e8cdd8c920f746114cdb86e218f2632c52b18c9) (ReplayFast.packedGroup 6 0x239647283f091bf161c6f047d187120d82158c2b1054625423e7c5830cf10ac615889508f9b066c0f442b1856226ea38bc5910b2614dc47442b1929208244d982b111be1f3447587cf0e2e239408987d091cb155c2aa88e491d7372c3e648e989de12523e6c58702261f323e7c1130f9d237e104858310990ac64d989b11c561c5c15848dd8a3a164a158c2090aae15542c18549056223a41df82eb063a237c33381511ac623da158c20905622372472c2eb077d237646e88e511d62f562b68b718c86239e610859091cb161447285550a92199c30f88e70a3a15a45ea88f58a8e308a46ec5570aaa152427c83bf05d60c6c18e8667187e237447088f502a214545b88c2903752376321873f09e2145469c88dc9c57161c104882293670acc4d8494992920a8c4bb897b056a26324b3c5850b0e38aa15ec5850b0e0ac415e89b312ce38ae053805701dd31b671589d1136e09544c9433f82a20f8c636833e9c5b0c3457e4e2b9c56270c12c89909c57094412f899a9c53095412d8a2696cf0cac2718328816300a420f868501611aa62e58b670d5217da5b3c02716cd389e2308bb697ab035c5ea81b89c4b17e43364e238c060be22f8c02f020617c26b0c57f1ac1029608e80a50039388628d8e109c3f146c2c947158b7e1c526acc51b086e17e42c98d590df1315627784f318aa163270ec16107d607640e74e1b9afa124a70cc7470e921b9c04b849309de163270bc52b00fa04ec0cb4e1594b62bbc1508b3c9c270a1414580a10559287e1518039019d28562be857f086910e621c82550492098450a44398872096c1218a1e887310e450b4d338ba20c8c3144c538012032257cc331023e0bf2485c007002a050a405c0050022050a3b8c019001a033a3b7cb3715f20a745ab476d8ba20862348c039042d19ee01083a08c170204235c077003910e61278ae48677088c55941cd802a051a098cb6b19f2031a04cc037028d0086010839b072a19d440586430cee34cc2b6838f100614741f08c2280cb125c29b858c804310e420d8415081a19dc699851f121604ac2668395071e0d8c11d8021104e1dbc3b8876d0f7221942eb814f18a621ac37c86fb0dfa14a45f284270d721b8434d8cf110da2ddc6a28d4102e215442b3857d00ca018c43a860b08d60cec19e8119078204c470081cd03961a4402a867b0132007221cc6771a66147c0958395071e0d8c21c88650bae053c629886b0dfa14a4370869b16ee1ccc0b84ce38cc61592628c56b0b191c4607280e300391c3601d85f1813a03222cec0a1019111ae36d85c10bb211ac2f2847d0e1a17c42ce45d78a3e01a42c98c511a8110e61ca80210f71104e20985d708721c442f24c538a3e164a29ac03d09d9113601e804109cd0126671858c80430e541c788650cee34cc28f839506c608ec226802100923502226c14f0a3e3834024c69b00910086078851f06c60124370863d0a3e0d8c01085350b1e1be460c8c5280931bf42c7856d0cea21d2010c021029e147c37084f50c76175c024844d0b8237f26e7c6c70bc9314e29f8c529b97054428e83e31b9e146628c858e922b15b42b5891499e31b8434d8cf097cb14a461e8be50c12049c6e541f383e607d419d490b8cee34cc28e8395071e384c33a890b07ca1cfa709c67510ea14746d64e118ada1632707c6a30dce1a8406b843709ea14f424a4e0d8a4a05c2678c52516ee33c40b84df3986e37cc61f4e0b835a079a6f9c03f028136be2a78551077931ee25e8bb69897190c31d8c7b0cd124fe0a78525086e01a46f9893f189534ce1ca887299f300dc01d84e6973317e421b84691a6619c2484ce0119f2201e70081cf039a057c5cc412b825619dc1ca880710e519f604e80e88cb31964057848088d714f4234846b0de619f40248438900f0e540958daf0cea245c403838f1212382628f8cfc9b5f201c28f836316e61bf43708dc30cea04ac1ca88749013179436386aa900f0e5433a812b0cee0e6c1b18809100e202c40e860d1b5e18ea703c649184538161f481ad0775380e0d681cc825704ac7018363193d2b3e5678a93060e2aaa701c6751c05372667086c11b91380e1cd8677103a04ac1b188bb0c1e15b46394e018352056c0e54d19835234626ffc15b18b10d6e31d835b0cc104ae33b839b0fe619dc1c788b90256053c4414dfd8bca01bc341c6830e2137ee01780c89bf311a424b4b7996f21afc6bc4df78c9e0eea696c15f1a59205e28b8521102d37d63068c849be714940348d40990b32142694b7982a22de235fc6a50d7d33de3078cf696f30f545bc4df18ada28da6f7c5710c1a300e60184d69bdb17cc32f4a378c1e28da6f4c60f1a010a566f48ded052a2c6a6f6c28f0536295a14ac29514b537a65778de915d537ae147829d164d0a5e14b8b3c9bd30a445264de78b5618a26f2c03d1bc7174410f4de187c20f941ed88ca903b147440e4ddf8a72163a6eecc670cdd207628b8525103937466e88ae29bb7161c1fa4dd9829e05c2378c6f117d5353e321860f1a9d375e3078d038c86340c3354c7398e618ea6eac3bb173a0eda6e9c007050d374656783091555373e29d8539192d373613f85ba8d831b043a54d238a2e348a6e5c14f0d3937261eb8b789b8f2ddc63d8ce0946f32cc64d4a05946e281407c8a7498930f240a88c4907fd))) (q (ReplayFast.packedGroup 6 0x1aa615086a8984314946694c178a36350a60ac1511a71300e1e68c38979b0e544b74a1f84b238a24fbc3111c590a5e147829693e714946a249ef8a4a3502271c5cf09c5278e3218c1493bf028450f48178a4a205a4edc0a70505275e1c48c16840f0fb466741f183e2081a384c0290e11270e0aa89c28cc3149c33049d1864e3792212c5290849273632483c50cd525561758211041e25524e1c1d518b126ee2628bcc892710dc24949b799662faa4d6c15901161b5218cc319066126a60d685870c9e15fc2b249a7835a07224d1c1d302aa067460e8c82933f2d44530847b1699185630a8c02933714546f74999872e103a4cbc5270aea30da4c9c4150b6e169429584e7186e04f4312470782f6144221cc5691845090621c82410e0e2ba41298a249323003400c80c7096e033a1d7c3af0ac9263e3188510930f384c153497b8c9e1592120c43914562bc41208b0692df082413b4961870638324aac359045208ac5e58b9b077524de104832a8cc315d427344e389c610ca32dc65b0a721982478c51d1a35235e2c1858703cd230e29c854718ad1f364bd89550582263218cc3290c06188a077c0ef0632215c49c85830b0e235c4c18c2111ae260c47888c30f9924a62d9828691e30c9c4b048d789f203bc5d7854911e20c8427383230632160c2c3898303d20e3446b896f13de13444ef48d78b06161c49488d71b96247a478c0ef126e086c01e80330f9a260a477c8ef0c1a23c249ac283050a001c49a431993060fdc4d98113063125de4bd8955056625da4aec051011925662d482868f9f155c2aa85870f9e0eea4a8c939107525062018bed0cdd24ee0fd82890b66007249cc9e713760a744cb49378ba2258249ac5a1043523ae4ae89da91bf028414147cf86920fca174c5fb05d10c661fb85830cf21f3c4c183f711d6155c2aa85830b0e15240f4838d11be0eec18c866691bf237c4ed48eb8b06161c47548e5801e0a1a461c5830b0e23940f547cf8f9e260a3e6c5830a16161c27c87cc8f9f25441fb87cf1366160c285858709f204544618960926300cc10d47cf87ee26cc0778931022a1f3c13b883a9263265c15089e692330bac1f948e5810a07a2461c3270f99230641c88bd1b9622123e8c88107ae223a3e7c7cf0fa2264412b89388fa3097412889348f9f26dc4c982531275101e46089b7134609344e142bd86360d7a0f6c3dd123103be077823b0b0e26ec0f684070fa208c415e80510f9e25023e8c40703da26ec07785870f9e1f444d4824913e51f4615b89a6857b0afc15e47cf88120fca0f6c9bb01de07b41c487d112620b043e747d181de26ec0f6838912b21f423e7c9f704be275a0f6c407071a07b2203c7cf01dd07b620381ed0aae155418a8349077637844b24407880e1424285836106be2684472440783da15542c185490646230a0f6c9bb01de261c0f6823d133d07b607789bb18da101c1c68389130e24dc2c1858712ea07b408782ac880f03bc4dd89870b0e263c11e89ad080e0fcc4cc4407937603bc4c3898f047a26b42038999857e26a24c7c0ef1376261c4cf4407880e31b24c3c23b130e08c4028898f1336098449a498f8476095412989e2930f31b41c48349185625744cc825513e525964c3895d87b6263a4acc40b12ea09144bf47d18a12142c3e848c1918227324a1c057046124c611d85850b0e24c44ac80eb00ae08c41c489c3136e098c49c810912f524c64a189650476097c130895d12620e244d54943847616142c380eb00ae08c41c489430212262412f897e9287274471589429283250413089f293a3098412e89d0931f0f3c2c383e511a524de49b823d048e24d249bc93704a6263a715c25f04c224ea6f0c5830b0e07a2615c5570aaa30aa6b1c0510469101e203897b12e608ec11e825504a625d44f1c23100a2250a4d5c0510461230612289a68f9f26ec4e6825f13c50ac615887cf131e09544d547cf849208f44cd42b19322270c12189a281df1f3c46080ef1ac60ac44c682c112f50ac63e7840b118103be15880ad11821f3c20585850b0e25ec6f080ef00ae25d415d898c9bc3029c154499f931e0aec4cf4d6388162552460c2b1015a230447bc209055923062ab855511820eec17588f713b527d66e5882291ef161c45fc3e507c222fa460cd63118223dc4fa48c187ca161c1ed88c09ac70ac405682a8937f03c40f347cf8f9e0ac405682ac9343161c1d683f091ef268415f88f6934326844df4c21873207a24f5c56d19bd232e1e883cb078a232a4d9c5830b0e07aa4d8c58707e5230e33386788f9f15542a488c30f9d259e11a80130b7525862aa85490f9f199c3e748c39186155c2aa85090a16161c191831d077e0eec1f9835f12ce27ac4dd82c112c108be117835e91870824461894913b5238e2b48cde9187161c4718587078a0f7446149a185820aec4b189671351252e2d0828a9293161c1f848eb91d60fca404c5850b0e25222e2c0f101d50ac64f589bb0562171415d82c112c216142c380eb020a259c4ba45c59376252c15842058b8a1754404820492af17542f2494b8b0a161c15a82bb058226844ab8057013a03ba4a2c0f101910ac64dd82b1054a0aec160894b12ce2512472c58711ca0fca4a4c10301d523de16389a312ce0b2c4ac48e391c60f4446048eb871a07a2474c38d0339) (q (ReplayFast.packedGroup 6 0x2384001884f1dbe1f4c1e8800305a6100c5f78ba70d9205442f18c19124219bc25185f91245206e6ef866a8fef06bc71547d38006315c3e983d1000612d42018bef174e1b2436884f1029a306404b866b0a72163c3fb838d15811fde41087f70bc612e440d47d380061f4c62bc381109d2dd660c8c9d058219ba3e9cedf00060b4c76284bf0fa523861c0836d11c119fe04282768897020409c819488530b4c42743c983660fc20f9c2e5023219fa015c42909d9000e76f84b505fe3b840b2852f1d7a1d0c3a28b8f0dc212cc01584c30a2e15c43068c8d09a6000c31b863b024e0d8c1c08bf70332052c27a883f0896315c43d402b805612e42978575027a3a3c39d8197032a052c1b18e38805722b425f84a70f8e3b0445940038c1a15c428b84c306da0f240a88ebb1bea348c3928411005603b435c86f316ea06ec0f9800297ef0e345fb46b584fa0efa33fc67f0d693b8677883831dc13bc625984bf094e1fb43d88ec10fdd3bbe3f082090fbd3bb602b80e6884f33e40644043884e1cec67c844d008538d628e83d1029a38d44618eeb8df2311c64b44b587ee12d433c4d938a3a384225ac4b51b2612cc4364ee98ae2323225ac3f7096a19e2766c5e30c7112d62598ecd096a0de46c98ec50fb112d625a8ecd1b2622c270dcbcb0ac931ce2a184371c352fc628e8c728d97183c1bc83ff0d9a1b8476c86cb0a762fc276cc4f10c753ade645889297bf139c5ef8c3e9b27364c76c85731d6e3ba2240c5f3015e12046f64eb79d6e364c76c84a70f723b044374ee990e614742c78ee59dca1be275bc3f7097e19e26c9ced9079a183c1bc8d931d6d3b6676c8875117a0de425f8ec50f953b9e36983cd08053b9660c8ebc9dc70b4c5d349b786f226da770c3d10c86302a766c3790c1e3b3276fc3f70cf1200e1b683790706200a76ec36d0706204276dc38105ba100a76cc3f719e9312628e836d18913b5620e8ed49daf0e6474e4ed58a2e15bc2694d0d8c5e3432065c2a301953b4e06a83e519393b4639d819a9d9f05641c9819a9d9b0f4471c8d9387fe13c46c94ecb8726360a6f6c5731bd93b263048ba488a314842b7841d09a618cc2284d939b261b32763c37919153b161e882d701aa100c64e86c89d87054471c4ba5974a18ea760c0d708d20f4475e87470e921b9c352849509e606ea75fc5ed08ed3af61e88d2a9d3f0bac49b43fd85ae0ff21a2c3450a212f6e2938bda9ae708241d14693859e100a31fc37f06e6241a0d2c52719f23a3a0d1c6e10dba18fc6b98450825b1b34201404b870614941e88e9e8007012c0d181a500061a4c0964ebb86da18ea72cc5731cb124661df891907793ae61f28d2a9c7b0f44392873101da3064369866f0cd6100c1608e3c9d6f15cc3654eb58c36199a759c0391cd136762cf8d9c9d63178c56b4eaf95ea2d1c1838a9e8c4b16942db86249c5f16b42db86311c5d3ab62d682349a43145c6904eab82b20d82754c04d01cd3a9e1b083590c5a0bea752cc190cdd35fe0208d7e9d470c84750c03d04393a7e31d8725036f03b460c81b69d3b08241984af995f20caa74dc09d01cd3a662d085a30ca93a5e08f82fa9d2b35d403d82769d272edc4cb4e91846208cc02d85dc9d1f149c5ed862b0cc13a3611a805b06b93a2e055828a9d1310fc4dd4e8780e608a413742a583ee07ec1524e8583fa0bcc5de4d178c3e345a741c4fd09fe0d7a740c11f062e0be273fc11f0775323628b8c8c9cc713f427f835c8d3b0dcc34e4e0d89fe13f41af8e0d1cc539f62d085b10c4939ee06b84949cf301340464e778bf2312a724c2711c9209da73ac4f90ac939ce3018e4c9ce311a42fc8e190cdd39be1b48dd6819702840654e3f87ca38fa736c27d077939ae1f28dd69cd3174410e4e6786e61b8435e8b770672182416f832c9ccb1a3407d4e6384520072730c3f5081d397e3078bf49aeb35d413b4e5d8a3a15ac3098b909c97392c39b4e5b87b6308a72cc6451bd92ed627e8bb49caf2f341048d759aea023a72ac3dd1911394e1ca840e9ca3167c11c4e4f80a202425c8c41d172139362e886249c9730646954d17987e14a468b4e4980a208e232ccc050db615cc2f986589c8f30646534e4583ee0ca2721c369193d390603082749c7f230c335458b8b16335a71ec547037132c639d8196993305346584c03834e300a365c3ff17e21b2c2a38c0519310ff61e783fd1a552e9e1e88bef09e22e9a664c40319920ce2603c3d1180e38d60768c191c6938ee5f180f7037538e61e88bf10a8e302a240c5390901301e1c18c06974318bc2208ba097df0f442018bef0d9238de2a38c1e9c6b0f440dbc66b0a8e06da719c3c507fa2732718c59b158532760768c19193a06e2495c525070618f2489c9130c1e183448849139226184c4954e2f882e131c2884e2d817202fc00e4d118a5604d46884e2b85e204960a981249c53055c02f4e0d83fa07e41af4def96722d042688a989bcb10fc02f4de1809a00bc0484c7f8a2e31fa6a2c78d0f1e00723bac7770eea00726a1c13d199d23a60ac88e89a8315cc3078bfa9a7319bc68dcc711bf1334e0ac808507260672667c3991b0532ce0ab8079032d3216290856f083a184c6424c5781160e640ca4c39878a15bc63e49b78c1e26da29fcc190de614fc335496783f2259a102c2550409) (ReplayFast.packedGroup 6 0x35460a4c1f983e1b22526c29f149918562b685150c293b3637c85909d9700f410f4ec5881a2bb2015cde30056087a742c2f51d09197e321865e9a6f132c26482f8999738943a480db1a6d12566be849486df0dbc665480580ce2012406c51f029a0f8c28c88c30a76325a2c5c51f0b1520161b781748c7f18fc402836910192ff65fe85929037147440d4ec39186053428e81b71dd52fce1cc8bf2819700e40654ec184120ca2738c38b04ed326e1e68cba98ab15b464d445198aa11420b3c4c702cd2b4e56987489c8b060c13a4db19b620ca2721cb6316560a4c5a04e3d80ee3b3a71cc56d17d5377e26486289b230bcc0924ca383fa39125cac0791729318e0a68960980319142b68e11171b2e3432f44d38ad2134a5f9c08b17292b4e04b8592924f0dfc6f4491d8b0a328a488c42b09cd243e0348c00920b035c48284f309310f660d383d8921b01a407f49078c263b5246dc6a301da1b9c37c806487b303541ec48118c262dcc5f9880088970e6422541a3896e068a22bc50502ae318a1bac4410a21068e4088375034619cc44e41a386ea068c22b88db120e24747218926920f236c0d18ddf06ea2b4a46dc457034616246ef88db0a3a0dd44868911120e15ac26181510b1a1be448786f288af0dd444b837519b6162446d8ddf0346115c569ce5d113523662f1837d0c79115e28e890d122215ac26a841d0b1a049c37e8ecb0dc21b7446c85e315a6115a0d1c375112e068c1ba856b0a3a146443c41a386ea225c2b5837519b616246ef81590a56334c46d81a31b220df44214d918a3a163437e86e11c7218f20d1c8110afa336c1ba88d90bc6068c487c4370956243a0d1c51d0ad6163437e86dd0a56068c6c884549c5718246ca4ccf8ad639c246dc375113a377c1ba889719b6204446d83750a4215ac2c686fd0dba02140308c651136107471c845691b70dd446d8896923f178c3248ce491b7148466d881118ca0dd42b5858d0dfa1b8446d83c9108638ac66748db8a4215ac2c686fd0dc2336c4088c6506ea247c26a8127032a0d8c1c6863d0bc6333c46d491f923e0e34715819495a7018456981949c73178c4214e2b824e225c26a889a9beb0dc44104ddf86ea12f444a4dc396d6033a66dc4b719b532363048c8c99b70dd444b8cdb0fd1366e61f84ed0a522eda66dc8110ce622745b686f9183238fa66ac03d028d138e01f84e280bf08a402f4b758da2246604b8e1e91c70db41c187e486eb238c5ba836319aa360c093837906da20443398375123221944398cd30a5621c426a8991896e21b248cc81111c62dd41b68cd50ce606cc6cd864f13221e5c48c88829323238c5ba88111b36336c3278cd518ca0dd41b683631b06049c0d989911232220426a871d10fa1824684c57f170d26463c78d0909aa264406187829b372dd40d98cdb07e22b62684c085022e034c70f8c9d0df13356408867316ea0e0c1ba87f31ab212ac3f749198fee0e64225808519a60bac70681b11232029c050811696eb238c68488110ce633545ba8ec311052dd63398cd30a562dd443988b91c7a31fa6adc63b10371c9440d872e9a1320443398cd51a112dd61c58ad091d3139c3158c3e91c720441ba88e311d20f34339884d16ea0de470f86f90df61bf460c8b8f0dba19ac2a3853918aa20f4632884b08a212dc4234b75879a19cc4268ceb0806387c5ba86f899ab0f34661cceb07fd33066cd86d0980f00f410b48e3902219cc47148e986ea178c1c08ee291c7238c60387df0fe60f446758cc091c70e041c187de86eb20443398374903314e460f47f782661fda1bac4bd06e9010e298813b00850dd6453881911c602144088375114a211466a8b7286eb319428e884510d60f441ba88e891c7238c6e5887a91c7238c66188a510d6348e1bc8c9e998720640ac852b19a606741b1851d108a0f44474ccc30b1e14e460548e390320564471881118ca23a41c682eb09fa0d741e088a516e61be464e80db0956228a471c4bd11c6348c1bc886a91c720644088c651112238c4534d2399162222471c8e31149206640886731031345e3048bda9a13301c3f94cf58c2e181a675c51d0d921b4440dcc19012e206a40cc4bd1031336e1fc8ac2997b08a46f24ca583fa07ec1db4c8d8afa342262bc61f19492b562be8d1690332b546038818974f15f430f8b8695ab38d43f5492192420f22569c3630c79248639283711241248e1f281b88cff082433f49218d722082470cc191d7120860a883df19791ba601b8142836b1ba435381b486773a4419d481199ea12fc001889c8fb31f64397480186fa3b323edcd2b0dda3ba23ecc0971b251f5e30c8d5a8b1715b42c547d3809a007225ac5171b85128e1c0836d107d0f262908cda80070f2400184a306da2212251c4b50fa60fdc251839907920f440d983f315a51f4e1e480031dba38e40a6815110210f262518003096a0e2c1e48cf30896371476f852f19a612cc21787d90fa60f443eb47d38fa62b1a3ecc2d70fa62b6a3ebc0d5193a33aa1e4c3c90706000c3fa43c9894612d41c587d707922b023ebc3f7094612d41c58679000633cc297844b1b8a334c259842f15aa3b143e9c7db0fae10743ec43c9894612d41c5800307920bac71c814d1c7a0b3c76c88010c1224da1e4c3f7094612d41c583d107922b4a251c0030fa6)))) (q (q (ReplayFast.packedGroup 6 0x14ac27341678b0e06b40b34beb8c1e2faa723c575132523fe29588fe8e6f391c39b4f738ab615542884f718afa30da754c1c51d513dbe1368eec93f703d44fd4f6d86e6340a649c13d19253dae32488e68d3b053c34e4f698bc633927b3c3e11bad3d962bf891c9ec7214c60783db10a9383e25b8e0e86cf0f5c1b38ce09cb70f846674e0f98c6383c430885310b61474607856b10aa192472d4e0f98c6218442d83e1199e345e255885c98df147463446998e8e1b9c5cf412d829e04b20bac3cb029e31bc29f8698825b01a4291836b025a05d266bc23f166931fe0cf8f2c98c719cc4314c138a4a335c68b863a9207049c63143678d82053c1708366920318b417a835c91ff04f427548fd9b3e304a47dc67710ad1fee25c87fa91f319cc00148c986f231fa0e5c15507de072a3fdc67710ae1fec33989030006232425988ff11f20f041e28be911f923e62b98d4118fa2fec47c89010c123a923fdc4b90ff619dc42b8383191623f4339890300063c4c4648c0f11f51ffe1c48dea8a83383c27a85410ffd3d862268de2956f0714075431f8c060c7a552cab704b22a921b7c14f06dd3d7e2d5862f05f60d727aec09d16c936060ef8d809eb702140f54f59961a09545804f5784460f4c5874805829e201235fc8210d7e052237fc233128608c42d68005100d1a2e3b68535042d019628f806705aa036407f868b0d1a1b8c37f80649eab18cc5644f538a5630da55ecabd05262b0a113c0470bb2093c1134f51801e031a174c11905d13d3e199816507453d363f680af0f613d2e3dc860f0f953d263e380af11593d1e14680cc9e8b11240474f4383c2068a7a0cbaf09d53cfe0ed8c0e9e7b0b5c5d24ea5827a2f6a678c14f19e1367e1e88ea483e3367c0f84535808214d279dcd2d0a213ce60428116893310dc24c4d318bf234c271bc5f91c6e2dca48bc5690ada245a79bc2d71e6b0db478acceb08052dd65ba84029aef145c681c60d1a05355e6bb87408927316c2fc86f90dc630646ab849299b707a466d4d519e2a1d026a4c1d9081d05be1d98d5082db00bc047800f019105a66a4812702da05bc31981689e6715f42b24f3182aa074c4d34f2f8102066a796c0d512453cae1e78cce97df05341c18bee825b1a6c0964f2987b6375a338c3db0bf219243384d858afe3612793c48b0e1929362e88a4c9e4b07f40fc83589e4721041f283e11046303c41f40498702178c0244c7d8ae231f273dc38516612e4e0458b929bd70f9c2074d5f8c1e357a57dc09f01912bae26482fa94872e8c27246f382aa072229ec1511b2a1c9437186f30a7a39ea342ca4301e6282a05ac6850169117622e8053088d115e0a98456852f2bac6f5829716352bae5778afb05262baa70ec0e11c3933ee0d581c8953f2a7c67d8b5486130c24182830f15e50c2657a8309168d3c8603c80831e3f00745e58e6c9e3b06440bf851097b32f647484d558bf203646aa86689e37147c39f4f198102083c13b4f1787ca3b0a470cd9311c21be21b2c36510413c5672386f89b7314746dc4c0b8c86302a789c643181134ee69d85ba9e23017411a43c386da0f0a71bc4970df1319e28e8c67139930c63648e37186105c60a7837302e130261b58c0898170e0c6054bfd86ee147c5fe83fe9e1f0e0c645473b8e7623a2786c5750e763a3a693c0bd018a00725ecc34d17b10fce69383f29e173c2c16082c915613c2e53a8a73857629ca5a4c00f000e024257ecb49152a2bf41858af296932d2454e830915452d261898307169104be08c812e85cf17ec1734dd986d63762637c52318dd3c26026867c9e0f06a40e44f0587120bac5c4835d0bb62f0206fc15703a6037c0e4431f863e2da2781c47309393c062b4856b11593bfe0fd81f7054d3bf60fb81f9073609ba77dc2a70cce2e1c326828a809314740244ee98d7a1d1475c4e159dd23852052c19d0332013401880a49df3132c26281468873192421c4cb18a5604ec6584ea18c060bda526c3271d411156053828a85430a8452641698a4613cc0b48454996f14ac65b461987ce255417583b706b20ca4195822b045232b43108619050216ea4aac3e712a93bde2f582889deb2d2457e830116a93bce46e8c1b9836273260fc64307a2307c20044978dc6306424b4ef18a4a0e0c31d4d17824e345a776c3231cd13bae5768af704922b9a70acaa71552097c55642a18542385414d8a6885430a8414e8a5a949b2bec5268e149dd33ba412a825115ad3ba6564825915813b662f582849a5f15ac2c84cc5823a050233dc67b073d125e6ab849692830e4464349058bf20f3c16b89408a8b1be460c87050da61ae41c1814f07960cf4337849b8576100a0dac9050df23b640da41b9837606e427985450a8e34bc24d49a3998a06a44d14df18a3a37c2669c1df19a535e66bc8c291b2536c66d8832c9d1b18345fc4e8b86b216ac3168e8c993b0f4464e4de1837606e42788c46920b1b8c076890491b71a8c46d86e709de12620dac5910b2614dc0da4d91835e3642269c51509a5181e31686069967040c6f04bd18a6232ca2f6c5ed1d152f3e1a883ad179e2f441454cf186e633c24aac1f712a904c626281309abf14946af4be586e62f92771c46f0bdd3b8676986f89dbf306472a4edd814e3bb20dac4f103693b6629d8590836b035c0da8496982b) (q (ReplayFast.packedGroup 6 0x26bc0fd84c9098e132c28085030a0a13dc1b18687033601dc135801d0bbe26942dd885305020cdc17e82bb13911a1e49e8209098a1a1c07e493d853e27923fcc9d50582256a38dc9e1139618cc4f6468787060db43fc401f93ca24f44f489dd053e03e400f85c908f6295438d8687016d292e525824913c1292e52589a494ab179c23d85f69497292c4ca825513c1292e525826113c1292e49e86d9135e00cc26384cb03f6014400e80a712be28f616089e89473001c14542b992be0ae44d2496984e208f441d4027804e00944b44a2584d6358a510c59b0cf11b6615a89e88d131b6434480b6942735fc257869480df13142658cd4808b011407b806e8fa700bc26384cb013a1f4a4cec4f71ce90a6659e8a5b05322c6a14dc29b053e2672073c0130032039a4fbcee116e525ee61483d88cdb100c5f6866c861f2a7c4fb8a95061e2a8a1d8c011002a039a1d7c3b1075d050e08f81428deb183476a45e58b7e17542fa86f50bc924fe1e88c30921f148c48741718a4a05c2491c0a71d5124462b58b7e91eb077c79c48178a4e3c323d7c3691be117362b58b90805b173401642e986160ba23d6c1071e4d1dd6328877480f7058c03d40038cae000a3d5c0331edd02ae0558ebe8f53128404747a785ae0b4442b47a5978216a45eb47a3829e399a3cecf2517791e3e0028e94805715ec015478b8a4223623bac62d19e901ee03d8cbc834b15d40d244218afa3ad2016c02d084119a6334876798e212623b0c1551c2e24223afc02f1b2d181e32886068ebb00bc0508111018d09662bd89108497092c12c8b8504be097451242598496288458082611619092e1258259048e092451742598496289c1278b3484970914126824b145508f612c823d1dd609141268af084b31d747ac825104b22c1a3aecae715ca097c574423d847a090c66b475b8432085c2d080070511020e2988083032d1d563aa8b19058229f23aac2bb05722a423a9c29f0ea60aec15c8a3c8ea729541608a388e9b2c245a282c915091a9e0b08ea68b6f16dc17d46258c4a2ae415a8aae8c4b0aec1578abe8b4b1124223459987d20384701452d828e00740ab8720896b1a9c3a58eb8864b0e440ac852b1b01070e1cb85b30b6e00642d685a507ce2e2461982eb13260edc311896705d624dc143419f87ca332a085c4150c12183c306877311fe1e3a047c10b0f36067c3cb88e1011d067e33b877f033e042c7c8808f001a16dc00d80190b4a004c3cd879703861dac1e88ebd0d961d143b9832506c60e0c1b683810eae1dd43b38e4705d60824311832a864b1e6c370869b096a1e3c7238c130ead070e3cd82cf183d067e085851d011e1e6c3bf8ee51c21042e08586750efd042e339808f0f2e14741e8810b0a7623d2085c78b011e248c0cf8f8c811f3e4408587630032004c0478c0f0ebe32aa047c08f0cee1dfa047c78b0ec61e7429684ff038606b44bd84bf0b5a12cc3ae878b082a003400c801309720324074808f0b3219844cb85750c4a1ccc1928e151c921d4c50645998eaa0f040068013011e205c2fc87af149629ec50987a301e61d320e1c1ad12f6076c0e185990eab1d543b0875b06da31323aac7550f47003400d801900263c4c3ba4755801a004c3aa87a7079612e4047893f0f591d7e0ed80e88ebb0e0c1b6875a8a5b1d8c0d6897b0f3a161c71785130a4e14b42cc8c5916f61d743d587a30f520f047b6459983ba1dfa296c7630b0e38bc2cc87630b0e38bc293852d0a2606b44bd879d0f162dec1e087af0ebe1e943ad83831a051d7e1e0836d1a063c4c3af47af8ec21ebc3d387ad0986053c2fc843709ea1d14337479d8ec6161c0aa8f91021614bc39c8e2e82171e5c3b1879d02163e2a5e9c36319dd042e08589c30ef5042e085878b1ab21e02399cc37064e139a276c31b063a13b234ec14109d9042e7c8869d07d207647018c5909fe105420b810b08cd1a763ab869d0c123e4428e8415001a006c00c80131f062f4c2948c370ace163437e86e10d361ccc3ba4bd38d3a003400d8019002635143068f808d3b3e446ab81670a5218943ab852907d2105400d869d181e3e4c7ca84e7191e2f4c2074f95864a103a7c9c41509d630dc6478317081d1a76294851d082a003400d8019002607647c1869d1f26139a34ec1270d3a1dda7c9c5670b1e1bf43708b770ee9189620a800d0036050431284ea9aaf3e443ab8d5703b21e3c5b986fd1f061b845bb87769aaf303c3c785691aae1dda7c8c79d0ef53e2e3b1879d1f161dea0b3c57d02cd3e3e1e78bd49f1716247c586789f1b17e41e7866e9f171dfc20c84c713521e0c795878a8e672ddc39981709f13190c5fc4759879e31f23a9c7590ea525ee2c18419098e15e44bd4f87892e3b3250bc25f04b2285a77ace1f1b3e1be270cc51b173e1b8c77a48db8ad611a470c86688373036c2fc83e511b606e2491c0db12453e162688aa09f07006400980e919553dfe37c88dc8f3b3dfc3cb879d1aa215b47c0c6750f353dfe33b879d8f3a1dfc77984b90f2d3df61048272990f074c0aa8c86973315a4633479d8efe1e2c7be878109661e0c32483c517311d663ce87589efb1dfc77987969ef714ac2be84e69ef319844e889968f3b01a4033879c972314545c84ef58df23142184c3091de9059e32781669eef190c1e7866a9eeb) (ReplayFast.packedGroup 6 0x32aa096c2d70a4a0e0c1e3814f025a100c3548ba50d921b3435c86e10d360cf44958dd9100a08942e086b705d11b662fc86d88d6f373c35b46d99a36354a24cc0d9093119f60d981e50005078e55f892503c620d44e1888f0cfa22b42b986450db219dc3e888b88db324940f1883508e707541c883eb081d078e33a81e2853711cc2f741e38db21f1c45d81e30f4222020f1caf71176249432181e315ce21c433b860f0535078e45d83e503c52bde44788bb07ba19dc57b46d98cee22e445d84bd0db222944478e210df21bec60c8c05160e31844404b07924a077c33e88ad0ae62b9c5f588708db322ec58386d911012c1e45d8645124a19f4456857305ce22941ee85210cee308c45c41e3924a078c57bcbd5117129a6316835c9027204c5c3459d8b3a0a9a4fec15703391c6e09c871a925f3b8469749258cee19d445d87f11172147c49289fd125e33f4440492f8a3e19f4497887115ee29a24fec9fd11712bde37e86e11abe22ea574c1e7081d2a965ea82bf1aa524be60781d902c232ac1f48db705d60e247828209154a0ca22afc55f0ac20eea0b5c80502d60dba492cae9125e19d44924abf8cea22ea497cabf125d2bc62b58d5095d7076456c492f95d219d44974ae9911e22e433e88ad0ae63542338c6710ecf17e406c8766896b12d47964ae7872e37aa572cb51053a2bd233ec67708f219f445c4ad987d6324256bc40b166d19f633e8abf1de6226a55fc6751b7222ea3e8c51d0fa2308a559c0f915812abe2068ad88cfb22b433e888f155e226c55984b70f8e0b5c55f8835079e33ac5ea840311760de41038870957f226c3e3858903660f340f58ed319d61be476d8e1f109637144524ab983a6303a559caaf113622041e38f37096e1f1a557c9c30cea20d447088ba901f1274047467d915a203c44787f10cfa226c1c18aa3879e330a33ec7f10a3e19d445d89fd1c221bf43708c0f03b232ac0b083e71abe21c41c48db717123c145518229094219f24fec9fd1069204e5d582a6901f204c40740bb81763362407c881101e382445d481f89160ab2407c80f103d2a7e0ec8e528b3307642cc480f8b1220744074815881a2b0a407ccfd101d204e45686751026226c44083ff86d60ffa409c80f102620542bf8589170e2074304836d0796356a1ffc3cb0a3e0ffc54f8c08955b0f846a34aa59b6e0f9c617827d16ca2a8e1f382eb0a0a30ac4eb8b8902c232ac2ee88f717812a7e29c8cc0952302ac1d74a8591be0a8253fcbb70e651a9e60786a683e30f9406d8d30805b07c40164a7d83ee07ec14b82a70ed129a6780858e94bb14ac0c4873a94af14ac2628cf91b8529562ff863094a7077c1cd8d828bb3001400780ce808f011c2ec8dfc949f13ec27e85de94972ca41608a7e947b193c1df4a139662298414f8b509407193c76c49d581422752147caf5163e0a3c59849ff8956023a4fecf170fe123561ed88d4848f27f41248247140527f64fe826114a527a64ff8a4f049e297214ccb3115320c0c5964291853227a4509829114d1284e59389e9853e0a4c52b49d5805e033a383c4c51e65062e0c58ef90e0d27260088005028d23561f288d4934b3c9470e808f121109e613c83db163925ee295857d19da3d847b8495b82b2066c27e835c92833d8461b491d9d861f8a479c0150012031a0e6c007039923b614f89b48513345414448d38ba23682282c5050a060d72466c033042d232e2cf8d2484870c8c3b6423f847e2a94559423f84862b5c11f8aac8487090c1268aa88ff317746b147d9802a314a3d0c64318291e7e1f288c48d4f38040b081cf0d4e3d7c5e0471b83be01f40ca471982ae2e52129c25304ae09745784253966a094c57b470b87c22f52384c823108221346bc883e8db3069c62e46d787ce0e440ef840e8c170e6c30581948d570f2c61146a985ae0f1c66446978d361e8c09381708d0f05140a1832a87bf0a1c6d18285036215920f6c8cb03da0f4c1ef88d283db07b4466452387323cba229c5230dba1a6c6b784528d031724014841e8c6b029c07445fd8af624722fac621187d17960028d648bab08ac1b045cb800e352a2e3ce4d1d25037e06f8d04899f147430787d91b29131e1c787de885b25ec6c942fd99ee1fca173c1df02b2250214dcbf911710a062958bde840b0284150420396060b2459f412f89962baa08cc38d0335009e0e2810d03d5007e4f28a4b0232007c05682ad05fe009c09782030d561a0436c89af147a0bfc2e584c513d227844af85e714aa081435489dd089211e421685a117ad04be00f899482330a6c00fc93d13ca292c00f854b05fe156c14083150646199c4b689ed13d2271c4f085fb023207d42f385c7004a13142ea82fd0c1a1e7c38586970d6e260409782e7081a3d3a17ec7a10e290a06525801f1076085414084c509920bf2140c28113950cde2b48bf08503152c2ad8a4b003e199c18e8657015a156426289e912da27844e385e50bea18d40fa84490e321a5436b848f13ba1c24208847b099e1c542fe86730cea23cc47683f91845007e140838b127a08242ad85030a0a152c19b88630cce0c741af826b003d0cde140838b04221324262865705fb188c38d4281841e1b644d781fb098e132c14080a7003a013400fc4c51426007a140c2810ff209a415c4281927a082410782110db2))) (q (q (ReplayFast.packedGroup 6 0x13142fe4d73865e35cc1964109821207ba534cbb705591c3e1f6870e85df0bbc53444ed975e13b2032c5f900c9367e10482a711ee02842578dfb179933fe2d58e48971b182409383308ffb0dcc3fe49e98ada2e322a0c52b0a81255e0ec8d9e90070dcc67f463f900618fa022c2610089194e2df895680bf058c02f429b8ca60a6a4d2c1d913491c26135870892f731944bd422f83f608ba296c52d028105d61b681748b2315ac2c84047849e011a0c5c03103151b6606c86d8848f091c4f449a587d626926e9c1610dfe32aa118c9430462057c6a6445388a61bf26e7c36d10a520661e888189af335e44444ca183c624fe3218e8c8357276c0d582828aa3154465048198d92206449f4dc18fea326441c4da1983a27fc6414d9f87d60e3438d89a49b2f077c6794d838a2a33f2649c15519251ac625b85d88d5f1ac4398426586e20f242f1806b0e5a1abc1324cdb8366336a6c0c90d111135e60348168971b2e346c94d758b3e379a39dc2d310811b963218649112515060c1873a825b1fd4096888481af10dc292814d01ae15043724bc58ae22f12566c15907260662559cf551599292641383691051291643a8369110928465628a4901f22842506ca0d15662912564c3dd07c621da33ec3f70cf90d6e307835a958f0f8c7374a0b94162b1c2278ac8978b15cc45644d78a2e18342b884d68cfb1fd433e87dc95633b4c3648ab0816b0d3405a4b23826e2f12081c1031e112a5e5918a9709a22caa0adc15b1e0d35be0078dc0803f007c4dc4d6d948229942688a6c848b09141248b4e838b04140e24a4b8bfe39323d0ca4b0f41071602b81c51d3528c65188b3b1662098c5144d65838a3b72472c59f0b42239411a4a079dda01041918a4d140d356e0028f5081eb0a3414340f381ea03ca6abc10f1bf523ce01c88f3028200aa547c0a1054636f239aca8f1585013e02787349a970a340634af3977e187c6bf4a9d8432085c2d08dd2952b153c6b6430d861a2bcc1818a94861b0c041868a9c9a9308cc118859f000a086a4acc2310466003c4ac4d47909e088c44240f381e6296a51cce6914720ba20bec18f02fa144269fc00f000e024a69dcd3b05ae0b4c3da4d3b90860b543df4d338b0e3cea682cd2d03a12a3e5478a7892bb341413b47098066257205bc709109d02ce01c8041091d00060598001016d007e00f894e940f34cc7bd83a481eb34ec50080f5140d34ee07b80f914752a3e07b8a0e94632a3c518825d169d2a3e130825f1459292e52582b505662a3a491caab053a2b7a344c92315bd1a0e2248430808b113c022441f82262b7a1a7c0570c69011601185c3008a1a0c4ab40b5869e1442014c029016a107a340c029053e11ec34486809a73036444c4d1b879e346a22ac5eb08a934c66bb884e9a4b35dc4584d2199321fca68dc3db110d2f1e2f68bc69a2b0a345c386671dee0a5a689c141198a39fa55ecabd15bd34160178d7499eb078c0e68283052e274467a4d03919a085c01e819499eb184c721476d8eda1cac10b4c6d87d63522378cc6d0de133be0ec8c0e99b314ac0f14cd78a5633b47b08f5299ab047c04c4c5f83aa055462f4cc98cea218a557caaf19912f265e4878a955f10245574cd183be37aa665cbcb003a2e6c7364cc995a2102c5a54c4f87c6313a5bdc4c516f5330662c8dff09fe344c6f94cbd881a303a64ac6c106dd2fae5cd8bea99230fac0ec86a692370f6c1f0891a98ff0fa42074a4387d23522381c11b1be518b631682f50e0520065218800932717e406c8d38850314ac0ac8281187e18b4301835c814b14ac4c980a48bab18bc2ea4c71845209ca62ec57b091d314e1b6863c989b0bac4024c43841a0ab2573c3930a562b9c64a4c31844209c2079ca2901e62a020d5c1ab03a130a63b682170a561caa60fc633167504c6066857b026108fe0c1823e982706147224c0998fe19aa5fcc609024e34825f6c7451f192fae6e683bc86eb11b41ba8d6097bf0f3c6a0476183a61d824aac38b12a92bde0e98af6978315fc2474bbd820a365a38dc3970e351a0623d86808ebf040c3af4ba5863a39ca491c1091245226e0f1889a84b314ac12c41698a4205a25cacca51e412e461cc8f188c330e2c30c4a05872a395a4fdc3cf1e6d115e28584568dff0f9c78241f983f21bfa342ca050d0a03dc4fd4b858aea149c15682a7084f02842134b7b96d6109a3ebc6510fad05d629281748233056408c4b658dc231d25a2cced1ef11a662fc86991f190bc61788d18966b04d46c844998bf2126214dc27f05350dd62c2862f06e92c662fc8f868b2317e42c841f388d234fa012c02503e5203e20b8419101d2a1e5a98b1f058a2a1a586c16304520d7a4dac9b51939096609d825896131c143698ab0960f2e6c69d45919bf235f42c8472b99da1caa57bc399010a35ea577c38b1d3d1f463e8832a92cf0bac61783591cc6141413f85dd12cd08be13f827d0b760074317822e95cf3d6c7674abf8a9615642474ab1879e30d24dac2c11b3d24de0708f30924b26d47488b00900b082449b87d199a20ca2378c5110bba3c421e3c3c7186909be0fc81f704dd1ad60b1872917961ad226bc6f109ad148e09c85228f432a046218b1a8407080c54046b795622b241278a0a8d531214246856485d30a9c75982a884af095c577422581c2) (ReplayFast.packedGroup 6 0x841cd86750cee0d8c26385250c8a32f41708a368c8b21dc7b3889287431e5c3bd87770f5e1e6a170c6450cee14ec2b68883029e0b8448d86ba816f19dc33a80b686cf1f7c64c8822816f250c1d0839707120f6c0fc80b70fea213c4428c95191107e6611884c816f04ac4a183db0ada02dc0fc84c6816f15b44a183a107120f6c1cb80b70fca07e62928e06816f0e841c4894306ce02dc0ec840903f23d5a05bc3a107120e5c4a1812b016e247c3fa88bd110a203441c491f87120e5c61183890ada247c1b78cdf1051247e1cb88e10fb90e864a1836706c6247c1d08de91c3a37c445e88730fe622d430785251ced37c66f888b707b6333c25b88b09be315b46f8886f092612f44354de9923e250c6f488bd10e61fcc41b8d5f1dbe1c926f4cdc10ada33dc66f8826923f250c1b3812b06c60e4425e891f110637a4432491f87220f6c7228363123e22f42788872923f14746fc891f115137e628e86450f5e3da44354de99be222124a1c12b1082250c1cb83891bf1250e09588910256224c095886706c637a21b3c67706ce250c724884d071e220a724c367025639241c7802110ee33dc33a88849c930d9c4a1812b107e21041c4883d19ee19d442743679c92250c0958e53109a00841b388909ca719d472980211c9204ac1b384cf1125394e72489430cea04ac420884f07ae3c6a724c675128604ac263c4c7072a0e5c3ef4e478f961f246f887bc898f131c72287f50fe61f8c3f387af0fc939161cd8841109e20f442687af107d131e1c884c69c5f0b5451549438cea250a70bc8371a3e220a6ffc89110ee372c415471384761c4a4a1c677128537e63f3889306de21da6e4c3dd07ae20a2278c3d71b9213c46eb4df58fce249c4334cbd910a21d41b387f4968721943f1851f18d12c164498877099e219a4a1c94302562c146fa87c8963b224c6f48866960b0e241b18b051bea0f6c6fc4b059bea1ef2389c2d504461c4a4a1c12b197a08ec3e488831236088c16a84090e272c143898943163a2d0c1628a82997b102465e8dff072e0b542ccc5990f6137fe70183e11bfd380e16a87ba9bff0d8c16a8df98f962f243dc4cbd825632f46d4c8851b7221da65ec3e1081a2b12611c8bd11060dbc3f94c21907a21344238e5d108930461908d9a825719d409549f593ea2132587c7b5104636a4427482187ca209a2ccc7cb06de1eea095c6771042166409589c30fe622f4426836f197a220a2ccc82107d204ac6088389046216646a3888507c22c3a2ccc40d0256208460883891846147c70886fd0d360e9c62c8dff029630842cc4c2393861c2c3f24599871204ac28f86430ada0e9c2cc8f23184516662b6836f0f76166425e887f092621ea67fc56d0fc6147472f87409823270c65e83a08d7f30ec426436586ca22fc60843658d7e12f41b24aaf8a3a2b1a410c12b10422abc426836318760e246fc4aaf881a04ac1d38dff10423304557838911c21f74414836f86de0f8435e87451a55330667f8838955f0d8c4708de9104d2086660812b097a20841c88363155d3046427883d179314746eb4821872230ec1c8839706c60d961b288271bd220e21b2c82110ea22144548bc906c92086321882110ca1474735482198221d1435e8820998304ac660884d198204ac20683a71bff3c8c6f9cbd5109d33060958cc11be60e2461d812b198237cc1c4851d02d637f66c986f918323ae467e882882d722143e5816b0fe937ce1b18df31bf31fcc4398837117a14947354df585aa20526f9cdf30fba209c49388389be7238467fcf170fe933061b1839707223304557c8bf155d27d64fa883e99831afc61dc837117a3ba467f47d5987614643ea46bf8a3a330435f8de7905233f441c46bf8a3a313c37e86e10c763d2c30786bf1109313e28e858f1b2614ec29c8c4f1109366600c800f000e00543ce4cff910637d441b4cc190ca209c35f87b8825719dc0958cff035a0fa46cc857d0c9e33026ccc39b00420e3c1b18d9911061fcc45e8dd98a4a3d9a6ccc39b00420e3c6cc8885124e1f926ccc3631a9f0f845574cff8cea0e6c010838f06c633fc3ee8829106e20e428f8f6699ff34d428e8cff101a249c4424d3591061fcc6a788bc99ff1f9456387f499830eec206839b072a330409546b5994a08341058ba51496366435a835c85eb0bd47454ca385f20c2213fcca505520ab413e827f041616ec39485d483870e5c09e8ca30a560bac61981c302320ca42fa86191261259e3048f888c430cc4310832c8f3b329478f462186363d022c5c3850b150d661f38389194a04dc10ac9ff0c3104de1758359026e004c7564137985e09fc13e82eb0fae084c194832b027e04dc310879c842730bc13e8c2b194a084c10a872912cd31360458d3498773b842c747ff83ce1ffa5e6ca25170e0c9c08c492987120bac3e883e7185e31344aa8019125100c601980310661050e0a183309633022c5e6452385363762235c52b0daa148c23540df82aa074c06f42ef82aa0fb41c682eb05de36c2390c0d9163116762ce82ac8397074c0e545b985aa0dc4560419980e214ac39081990b5e16e422386310315189667f862315f1182e3128c3a8a5b0014008852c8b6f182c2db8e629b43075456c495783aa0fac70083911e4a05544ab8da1134a1a9c0ca803d04ed376610685ba8bfb)) (q (ReplayFast.packedGroup 6 0x368458c82e10d761d0437c8c1907a6329c41542e1841202dc4cc8cf30782078c17083190fb50eae77f80b705d62bbc7608609024e1c740f1813d0c3204fc04784a514090ea603280a5041202dc1d484f10756224444187f307ae33840a783731b8e1d1430486bd18f20caa1d5c3ab09e30ea403280a50b3237fc70b83a900ca02942cc856d09e1166610480b703aa324c170862489e337fc6e48f6a875302941d484f11106190c3f980b70e0113c61d483ab814a01942b680b70faa25bc0308bd50e821be43828c190d1e354c16582bf01fd0ea61d487c91106190c4e18c15106d0ea64e181a18a3a37f2052c1a100ca02dc05287970f921e4c43981cf11060ea444883ab0fe6149425ac37f1e510eae1f5816103aa317c5f38e010a5612d40f1812709ad0ea60e7888307d602dc0b085d50c1e1e4c3cb862d195606b44e18beb01a61fcc106852506fe357c15682771bae312c39680ad00c20afc73241cf86d213c444889c31bb21fca052c1a10ada0eac05281d50b3102961d580b7075206841f581610ada019461381cf17ce309470080a50b3335446fa45239c963152052cf25014a078c32184b5024e266a25acf250b6e2b321d5c3a9034215b465589c301a605ac6c98caf0df21c143f18c190d1e1c84552886f121a129443543a98342019405b83a9096a07541d544b58ada2c1467b8b42875715b40aa8b930756219463788668757183c6808e3906d21cf443d80971c410ea64e182e397aa0b8c1f0886485c7364c26786fd0fca1b846af41a1851a148c41b87910f2a21cc321860f034222441ee81a71caa1d0c3a286c5180a1b841d483ab185a196c17185e90ae622bc25788a70a4218dc2df85e11765068629188730f261f243cb88370ffa019405b8deb07ce079c0ac82810baa083435a860717d6068425a45238a4610b6463842d0b31148e3fe80b71bd6079c03280b71bd63bfc1f3856d123e23840ac85d50ec6209c390828110661ad43038522850324943138b3504ee020403b81830f3a153c1404925861e060c13b491f91c21eca3fec065016e1ff4468c883106e21cc63083e3158e34d41b487450a421af44538c4d198d233e5248bc88ffb1ff447088288ffb15b4267851d0a32209a3eec331023e0caa3eac7bb0f6214946c9870b8dfa31dc3fe46ff910620dc4488b7910e510b621683e50fa90996652820d0416332a032c065109e19dc03286ff04ca213438581d50fbe147c70886fd0dc215b46a88d5f1082374c41e470b80ca213447088228dff19dc37f470187c219ac34b87448dff019441f83e106751afe51c898682d705ac3e546bb918e07543d842fd8b3207543f187e705fa1fd22ccc8371072209c1f4ccf71055019633b80648427387c69788a9095e22c20b5c7c90f62249c3dc409582660bb4194406582d6099405b821303ce0fa435d85990fea019c16a8065070a289c45b84a501291aee3f982d51cf51666132821302d6079c2b6859907d21c8435d4319824e0c6235dc56d0d4e3544380888d094a2222353cd510fcd16660f383e91956374c06985b90a3e3844382868f00ce0b5407f43e98f961f243d8856d1b26354437e87bd0dc2374c6af87b88427084c0b543d38ada337c4448ed31b55084e13281d5042620dc3b188390ada364c28e8d510df61bf44158b8f0dc204dc17a8826842709940ea821302b20f4c45e8ed3125e1be44588e1f095e22a21e9c3d307ca36fc3ea43d3816e0f9c47083e505aa03545998a8306fa1bfc43942f586fa31aa109c7b30f9623843e44137816e0f9c17a813705d6084c3e881e282d719dc0b5423197ca078a0b5c26507a6079c0fc816b0b32380c3f28da90a3e384437c8c19016e0fa41188bd5070a354c1638b008b330f4c0fc870b02d71fd428f816a87a709940ea8c3b0a3a1afc6f34265816e0f4c2cc8265081e0fac58787de8b3319dc1e980b70b320fac56c86a68b3316643ee80b7118e0e1435d48c78f7a1ecc3e589eb0f9116662cc83d28fbb0f4c13287f50fe615b42cc87e719be1f7456c85b98fc60df467f4599816e37aa1e9c67707a621341e982650fbe213c704883e87a7231c1e98265016e16e42cc48c7816e09940fc840f07820fa45ea8cc0867737cc42642658cee099405b833b07d6368435347138e262242462c37d1bad1f564488bd511250cee19d87d5101b20e46df87ca8fab1f546dc88368fab069c4f584b50f910cee19d889110562384449471390ce0df458e42658cee0cec132884d109e36e44204265867609941e9c877110636e4442426586e21f5405b83d310721f2c6a3858705aa099440688a887a702dc19d87d5118a0dc446783d30782376c16a8223124a14ac46343d387a61c4a467c7b31c8e1ee41e98c93118f35dc0f148c586e21ef441582d50446161c1328889101b14c449247d5867602dc0d98e608f5f0df41b888648d770b54560433b816e37ac4e180b70cee103c1e086bf0676231c5ea88c4867702dc4e186770d7e103c1e0833b11a22f54467433b816e1aec29584c506e225fc19d46bf8d7e313c37c8c191b963ae444246bb816e37ac35d81e3138602dc20783c10cee20e44fa8d7706e220a235dc9c3016e19dc20783c103c6145c35f8bd50ad21f52322c46d0939131e2b58bf085c31684106898682570b5413240b7825602dc11d838f072a) (ReplayFast.packedGroup 6 0xea21eac64313d10ea603280cd05410e8632b858903ce08c40b585b9070a0b6456043678af60f4c032835984b2034615080d1052d0bd65428296854b2ebc39941f9974a07e2118c7df124e20f20fcc5350d3906de6478ba509d61cac68941a799da25020ccc851124e1f8209bc85519be2092052c51f0a361faa03fc13b1da101960cc86750cee22f40cc8677014a190c032807f15d620dc09b88911a42066433b80a500ca01fc57588370c8604dc44883dd19121d0c5c781df097a33cc45384b703c61bd44574137833219dc03282a500fe2bac41b87970dae1fcc1ac83e5029a06dc64b81e30dd614ec4948136814b066403f86770cea02dc44181a70832246c69587450d7a02943f981f904120ea2052c199034e106433b80650cea02dc03f891b1106076469587450dc2321c2cc8c93014a21320d3c677033220dc441807f00ca02dc1f18d2b0e8a1b8435e81a7114e0f244268209075219fc3f9419980fe019433a819903b22b6420c83650462224c28e8c890e92025c25b8c51116108c60cc841900ca076403f8ad906ca2f520d3c4bd00c906660cc80650cea0bd44498839034e01fc1188e5507ba1d2420b80970fea077c6798b7303c508c60cc867505ea20e4449807f016e22141ea823107ae1fd217ac06503320bd40ef836685eb02dc0cc8deb06ce08c6032867500fe02dc0cc84bd0cfe213c41c8885124222a20ccc199039f11045ea41a18a2a1cfa0ccc56d00fe19dc03280b703421b5c175835903c620745b986fb171e20144ff813681f70f941f0882880ff19dc03f887300fe03ec33b8675117903ee0cc80fb083201fc33b82a5096a22420ccc06501f601fc33b819912ae1fca0ccc0fb00fe19dc0e7888281f719dc03f80fb054a20dc1f2823081f703ec03f86770fe503ee07d819900ca294c093807f0cee135c37f8cd919a503ee0cc8065016e01fc33b86750dae234203fc67500fe21d42b6807f01f6219c1ed8b7081f701fc20c88e1104d01fe0328675074201fc37284ab116e12dc2fc88db116101fe03283a1033202dc17a83e901f6269403f820b04ed03ee07d83a106ca14742918dd706fe1f9a17ac3a101f6183c2b683e51d860bd21d0c0fb195e0d9e20c8675198103ee33a836710ea019433a81df01f60f041b384b7122a2dc21b3c0650cea0d9c0cc81df016e021425e8efd096e0e8444988a911621e6c28e856b1cba078c66e82e310710e86032819914a6049c32183a119a614ac30a81e2874319d41b38677074211d41b280650cea06640ef80b7010a3bf452981270b6e1f6c17181e288eb190c2b68ac911cd0d9e1b380650cea1b5c25b88851162396c25588b686cf15b403281df01f60f045b842f58fce1cdc61642e382aa36320ccc677033219d445e884d10e60df41528dd707b60f944488419106d0a960328521097a229a0e7c675039e22f20ccc065016e0b8c64882f50cea066466083670e2611d4152436786ce2102152c52305490bd633a819908320bd419d83e510450bd633a84191982364c37c8c1905ea0c664138e3f0fc50bd66c986fd0dc2147417a42e38cea066427882e3063113c633a819908320b8c660447587b61c4a1b2c3db07c221da0ccc4f106ca01940ef80b7081e0f0425e867508ea078c29585b70b0e12ac0aa89ff1af630740cc45b79072233c41344f180ca077c05b840f07ce0f0425e86750dca19ac3a4809709e221d4710886a89e31b94278884f0a462102278c51d06fa231467285e3115111d603281df016e103c1e084b7097a19d4610847510ea21ac60b886c88eb14544628613115217344584365836619d41b28a450f5e20f4557883e88830f941ed882a88731f8c4138c9910cd0b2e16582a48833019405b8a42882f05344618c9687b315ec7a943d78a3a1a5c35086fd188e2dba152c827123a21ca00bc0d501b220ca005c0170016032415243d38a562efc2268e691ea50eae2268cf905590ea6618880280cb19d4032426581aa0f94541423186fe375a109ced5171a135207dc0b7081d02961b883c91aee24b2032c677014a22f40328893194e1d2404b821280cb19dc05282650fea1f2c07d8065016e22f411883ab110908c629285d70e1622a45b68b73046222c2132c67701f6029403288bd07560ea207dc677014a03ec13287f5112621d41e980b7101a0fac1bf83db1695099607d83d3014a22f4449879b0f3214744068c5f0a56078c1ed843881f70f4c07d8065016e37ac70581e70c5a0f9c79281610baa02943cd8beb041a32ac13282a704ee1e3c31a84a10be103ee1e980a5117a0f9c03280b7138637ac052879b0f9621d441c80fb13ee078a1e9c0a5110a29146a743a9814a270c4604319997a224a170cbc705150b2e43283e3104d029633b80a4850301dc4fe427f888211d2073c4170832023c073849c84cb310c13f40fb8a562cd40ac85d5050209941148c131c79029603280a5041202dc07d88f71b3e257207dc2e100ca029477f83a90f2e1f2407d8891194e1d243528da107b220da07dc209016e0bac30c8ec103c6049c2b88517100a1f6c37586ef18321a3473888f71aa6018405682bf059603ea170c3a900ca02942b683ab05c21a9c2928e110e0a1a3c37c8c19075615b45ea83191aa2354c5ea82cb154a367c6c0431987b61ef2170c065014a0ea41d5856d02ca))))) (q (q (q (ReplayFast.packedGroup 6 0x25a414b83ad0511029631785dd04561bc44a8404382b214ac2628391008617741a483430aaa155c1dd88ea80870e4c03f897b008624e4158883a80870e4c03f897b0c5e010c0ac852b0afa13146868511088a0294150883b0482024425b8a5c814b010c03f8393098a14ac0ac8d0d0c5e144422280a50cc6010c03f84c50a5605643178511088a16bc2d6857d16d6295c00e81350916139a052c97b0b3e15f42748f53026a06245c18241107616bc2d682a10176034203fc62f0b5e16b42d5859f02b214ac632857d098a01fc5c384e91ea6199c09a8e970aaa3dcc68685dd088a2e0c1af8d2707263a8c156407f98ca029403f80b10686141c6b440b1872618bc05885070bbd02c603285a90f9e1afa03fc0a50b0e019431785ad0b56167c021815918ca01fc1ae835f04560fc41748b35045d01fe05285550b5a16a42cf804318ca01fc11583510d7e3664742407f8c5e05641b080b1014a01942c38c6513420ba413a8809010a01fc4bb40b1814a01942be862f02b2319415682a907a608ac2ea89a106bd029602184c50a5605643178511088a16bc2d685a9014a0ab415380a1003a2cd470940a5898a14ac0ac862f0a2211142ee85af0b5a16ac632857d07a60e4c1af8275010a029405881351d2e349c3278b7a81630564262852b0c5e14442228d0d0b5e16b4021857d09ce23a42438d270246338a052c52b02b213142ee83930c5e0d7c2ea85ab0b52319415483ad0dee0a2a021c52b0afa33e422682ad008501fe33981ea808715f402181590a5601fc1c98391089a33e412c86730542215c41d886110b621642b5804880db0f944164067814a019c1c78675109e205403282cd10c5019e33a80af014a0194449806707d631b43e5858710c60b441ed8d5104f226f42b38bad05063b646c4406780ce02940578dc11125019e23980af014a20e44498067101a395417383250e9222a40f180970ad2316a033c0af014a019c0f185691aa2224a033c0af014a224c033806d016202bc052889318da3702058c0af014a224c033806d0fea213c3e5806510c60b6473d406d814a1e6c3cc852b1b2e317c4064067909e224c032886310ea080407587f506f62bd45d7875b119a085c10c8b4d163e28b401c85bd04f6019c0368a61133e02c2075c06510c621d442782010a561db41be8af4819b233410b80390199030620683d6815f19d405280af19de030466040cd8522045c3d286b7048e0a7c56f40c18dae02be0328589015e36dc06087ff07ce0e241758505186630ac5c489d718ca05640f185dd0a2a15a45b986fb171e2f343e840c1815e01946db858901d61ffa057c675014a01942c4886310ea02bc1c780eb0fea04dc70581e70b0e32ac6da837f03c603040668a12818313141c78065051e03041504137814a04da075c0a50f96019443183e7138620e449782d104ca22c425080ea815f029443a87cb00ca218c427820105b202bc3fa806706f604fc76288cd081a289a09fc0a5015e04de6078cc0815f019405288630f96213c16c887504020e44057806506fa327c7628c2903c502be032886310ea213c1008d0306fa2aa203fc52b00fd029665080a5071202bc0b58c6d026e0f9c6528215027d04de032856d026d04fe0578065107602940b5838918da365c1f382eb186604fc1948127104a162c3f0416b815e02942b6806502d636dc6a8885482d702bc052856d0cae01942c48137071201941f381c315d102be0528389015e31b405280af00ca36dc6d0856d1aa2364c37d8c051c72182437e869b0dba15b43de87e70cbe17cc445857b187a35e209fc2a509da398a057c0a5015e073a098c967066102be1f38ca5015e18644ff80e6815f0f9c61982eb185630bc1c4865700ca070c4eb84c5054a0ca409f80af096e04c41028b9c8263370c15040af87ce0e242c48ae8814b019405280af10aa33dc42840af814a02bc03288e1104902be03289c3033102962b6865700ca162405280af19da06dc1c7816b03660fac636840f03aa0bf46fa851f0b1e1bec6028e59019a0a440988bad18b9033647980cc82d706dc052816b064a190c654843882d7195c0b541b780ca02bc05282170eb600e4148416b8b1210b2057c06505ea029632b80650b120f9c0528cef138632ac0b5823119da0bcc1c781b703f2144c5da8a8f069e38442508a130df6301409885f3015e19643198a6e826304c443642f380ca303c1f3876d042e0864002859f046a10345da4231814a32ac0d68cef0b0e131403282a1052e0306066857b014e368c5ce8564814b16241ac80c103ce12f40528e110df21bec60c8c05063204c63078e3881830d6403280c119da0f9c118838f0cae05642958cd319ae24042a4854f1c9a04c427581830b6a247c6d78bd701e50306118838f05e616241ac81e71d0e0f9c792865700ca24e4150876f052e27fc0508da3173a0a1c0608e7d188a0c3c410435984620e3c6f542f386b208c20dbcced034e153c0db41f9876e36bc17981f8818313142bd80c11c350d662958cd300ca0a841ac80cc84630d9c11843d7924620521b3c40d102a15b403283670eda085c28980391c221bec602865f07530a7c5234367902a2aac14e83d484630d9c03282310b720e141d482170072284a1d4c367046216e41c283a195ca2cc21b3ccd100ca0e8429583670eda) (q (ReplayFast.packedGroup 6 0x19dc04f81df097a078c0d0899918410686066867503c619dc04f83c1109e068442640cd8cee19d404f80cd072e0d8c0328063109e2134423883d0ada17cc28e835a819b003433b8675013e077c3b284bd109e2134171884500ce208c28d8dad107d027e066839102b219dc33a823b03be01940e384b70372103c38d8d97036e160410d89350b3e3a640b885d9019e08d404f80a3080e26742b28bf70a060af20e3c6d7019b08ec0ef8065019a266438d8397036e086c2d081c704760a146a481710222092a0e3c00d03be03344cc823b072e06dc0fb87f700ca1c6c10d8d490496320c04380710ba22ebc47f8677038e028465987a0838f101c33a806502e212dc0858da30b020ebc15c89b8819b071c0668166838f033411d806501cd033611d81df00ca018c066806500c60a8411d806512b2044412041b98476077c0328d030371070e03282f500c506e620781b780ca06e40db83e711be059a0dbc1b900ca059c05082870b5206da0dcc0650542018a0dbc233047902be45f80af0f3d068e03288de833306643be419f8ada14744db4167854e059a0ccc1fb03ee01940b3c29700c5042e00681fb1b75039e10b803902e100661cd808504de004e0ef80650736294c042801304ea006413b408f97ba3a5c3028666803339447654013801a003c296400d93fe0034009808f0b660064145816701cd003600680190f5203240b8408f811e067c33c408f8f52023c03287710f2e004c20a8f790331023e3cd80670eee1ea43c1856d0a3a0194031808f094a12ac2c687810ea21bec2eb865902161d5a009c013033f129c047401b8dda1bd2009c7970036004c3bf8f8f0f35006e3cb801b00ce078c6c1877680371e6c009c673033e003400d8019002635143b187970cea27dc3a881a3021a203a0cfc675033e19cc3cb419f801a006c00c80131a8a15a428e877f011e2dcc63386fd0e0a1dec37086d319021dcc103877706da0f2c2a284030eae24dc16b8750833316cc00c8287029105c614882a900c505a660f8b3082930aac14a806280d3147c0348e1f0dfa1b8436e869b02d218ea09fc37f0c1e197207ec49d09563b72031c06310ae0f3c07e406381fa018c09f882503b23d8c1f080fc827f0f9407e41378f46200c09382211c8205ca07ec0fd0cee218433a814881fb018c07e84bf10c103f642b8063026e04fc41281710fc22f5407e41718a3e164c37c87050d723064369866f02e2214c3878c8910a905c60a7836b09360cf20a4cbd510c504fe03181b91a2d04de42b8851026e209428e88190b261be44da8b8a826f2f5403180fd17fa1f8207ec1d31c1d018e3db813f10c203f4429806710ae018c0f5813710be2c245b940fd80c604fc430851d0f6e03f441281eb029203b437c8e11199103f609f886100c604dc42f8b730e0a1b4c3db83c701f9018e09f88610a3a05c424887b70332216c2b58c510df21bf460c86e10d36067c42b806710a633846e58855104a270c62c87e10296175c5bf8b7713e627bc2e0806307c2104c29f419f827e21843db819910b6147462886f91de621540cf8ed31049067e09f88610f6e303c4fd8852833312840b8413f91f6066442a83c518c631f409f419983322094631813f0a2e15c44db8851079e1c3c6e78d7683332ac43db40fd90ae075409b80fc82e321743db80d90bf205c443084971efd05c663186430f6e05c43f081990ff6075c41281f109e6067a0ccc7b70bf20364334417181b217e40da886102e220940cc86690ff6077442b87a7079e0e0c33641b58a3e125c5dd41998a72190c631872110c105c62fc81b5029a21840cf864318c505ae39085390a6e355206fc1d301be071c484415180d2114c70f413790c21edc09b815103de3194431856d1b261bec602816b02e21824616870f10a905c61c6813d0a5623fc62083310c4226b45db416b90c204dc3db815103de31944318d930df2306442b89e310a5054617f851d03aa019c0b587e110a6216c5b6891110760084385413790c214743db8851026e216c69786fd0dc21a6c0a881d500ce1f844298171099e175c6ca812710c6323442c415190c21edc09b885b1a5e1c14369885110ae06dc0cc885710b615ac28e8151136e218a0a8c3ed035a161c262857d02a106de428885706f2214c3d383fa826f21443db886102d6215c0f7813703333b1c42a413784b21edc0b5885706f21da43b5819910a632ac59a80d30e2221743d381370809066628e84c5099e218c4d485930dfa1b846ca860909060f620b5c1d500ce1f8442985d717ca21620a8c64f1b4904fe42f84bf027e1eda025cebd00961d14304869b12062f6a09fc13f104a054447d81d70ff61484224857502aa32c463185270966216c4748573027a26dc42841518fc2318c33b885707060ff209fc8fb027e300c42a413f98c63af43a2869b0e921a9409f83d10e961b4c76d883b0e8e1b9c36581b302d6052c0a880f118c6195c29385750b0613143b4867d0ed6214442987f7027a26b436a87d708d617d440b8859093206c45838ba110b905ae1dc8c62827f0f440a68e3b17dd04de36486d10dc6025c38b40eb85262c945958633163d02ee22d84630a2102d61a58347076d02c602e80b4814b07ec6e6407f877a0d0451e40438c5e16ac2d481590a563194262807f12f6010c052836106be) (ReplayFast.packedGroup 6 0x2fec3a188710c1230145ed89971bda04ec096c4b309722edc1fd41298096037c5ef84bf0f71037e33980df0ce60f3c0258047932604b2018c6730062011c25f87cb0706053a018c04b0ae6011c018867307ee14941c189b7097e1242023c031009619cc3fa8bdf0fc500c625f83cf008e00c409487b10966076c695874b0da63b6c777838683b71ec47a6817585b63d1c52d41738a4e15d425984bf097229fc0b38387084e0a82094c3cf1816011e01886730fea011c33982d701bf12fc3e540478ce60e0c293857517de114c7198893035a0f3c20186c90d9a3064678866b110a19040bb4031809619cc1e7804701be15bc09487f5070600c4427869f08a610a415388931e7e1f2c0a7c905025b129c45b40318fea0e0c0968893139a1d143a586e10da63bc43048693006104b61c1812d07c2125a096c06317f20dea094c75901bf011c1e7804b0ce622ec3f88d2b0c861d0c3a2874b180a1b843698ded1de218240188cbb08e500c6104838b1ce20cc40188686808f0f3c025867307ee011c45d87f11102238c69586430a4a053c06f87430e8a33941108c050dc21a6c35e8ded1de20ce430482df07d2049c0b98061049e0e3c4254047879e19cc0ba88e31d6e19cc3fa8885074e011c09687ca808f011c25488b6808f03c45f6814f0a2e130c370869b0d7a13d4778892b12c22f8c40184370c2204a40234175879e238c6bb404b8ce612cc02588ad11622f140ba87ed07060f3c69241759162145c4db886d0c1a14bc0ba81d7181a20c20bac4d7024e000c5fb883110fa05541e5846a809712e429385750ce612cc45888a10096000c25384bf106222ac3e1843703b61fb41c18175191621f4607888a83b7000c41888a10a42055465888e9027a21b41bc8dd707820f145f4888a809712cc45085210ce622c42938575009615040eb883107a23af4365874510da1b8409e8ea50232182475d887c809712cc3f68383009620c40ed83fd0f85125e22982cf17dd0ef61de813e852726bc4dc829313c911d6062847489231ee443483fd10e90a764ca89e5053a26e2243c41d1135006e00d8d2a813f027c45244738fbe0e0c239447584160aaa239cd31109511ae6bb8bd30fb5115e5198a29053a286a172c0a705e60b921dfc1df077d0bf617e856486df253447689d285d709b41b7406385d6018a229c383196a20e2076c0ed0df21a8c3738c5109de3472180c97312fe0c044be44418a563d4c5c18c3e81271124049442d830607ba128c2511455096e129842d04b62bb221cc4f90a16065a216c26104a5106609a801c882f019c165441596ae2c841498b3685e30bc468583ee83e316a423781f0851b170c2278046850b2ffc26940c7851a031a121c28d0485018e142806288270a3450140e7851a039a203c28d0d2106ae14681aa880b0a3434542a5851a0a921d5c3ab00c500360068062834f0a340d340d1851a0342005c00b00c509e613c806287f7167403143f5851a13b21f5c81f00c50196032806287d335cc03143e794d2018a1f0c28d0e1d0f7e1468ccc87b70a3454e43d7851a23921e3c28d13a90ef61468d5a87730a3449843af851a301a1cdc28d1d950e5e1468d5c85370a6c0314391851a2d121c7cf7d00c50e2676b8062870f2e14031437b95de018a1bac81300c50ba6174806286df0a344664367851a234a1b0c28d1b790d7e14683de86b70a343af43599d3a018a1a8c28d11bd0d261468bbc867b0a343ae4325851a33b210cc21900c50c6677d806285fb0a346d1402b851a00aa17ac28d1bc50bce1468dd48403080403142e7851a24ea172c28d13b50b8e14689d0859b0a345f042bd851a2eba15cc6f700c50ac614686c2855b0a345dc420b8416018a10fc28d043d0a8e1518062818b031403140bd817a018a104c20900c5086e146821a819f0a3406742ab855a018a106c20d00c502e605c8062817f02fc031427d84fa018a061c0c300c50aa623c8018854f0e04719428780ca018c2758286818f356c06381df01420ef214bccfb00390a562bc8666852337bc54b82931f0a2d62147c33505ca1acc1c3428996a218cc5ae42878506078a0b4c1691c850a16104838b06510a0e6f78d6d053e2a845ac84d116c509ee0328063014b2b7c555829d1585003600680a484f30034693426f801a1c42132c00d1a65091e0068d04846b00345834233801a0dd2118c00d0ec108be0068d2c843300345ca4217801a115a10ac00d12a908160068e0c8403003471641f9801a1ca20f8c00d1ac1077e0068bca839f003440341c7801a33a20dcc00d195906de00689a2834300345cd413f801a1c7a09bc00d0b750076006801c803312dc00c40df9a561b0440140199162006433b88ae8033037c321813f10da019c321813f0a4a21f40a7836f07c2369c42387450042006206fc0130fd9027e6bb88a880331af434d8373026d004e00681df013e0e6c0428efd14a6019420781b70032019c1fa801302aa1c6c0998c1d01be007435888f48033027c1cd81df081e0f0433a86770032294c09388730342350c0f141b78cea027c0428efd0736077c20783e70026350c52981270cee0f040f181a10ad2145447884ab1bba17e445b41a18fb622f2066c06710e5006617f80cd0032027a066c09f0736077c20782ff14a60194031832507ce33d204fc4b7019a))) (q (ReplayFast.packedGroup 6 0x3640da436f872609c21b4ca2f143e286219cc677112219d4033851d11260d9439f42238a3a387c1bc8bf480d312dc3de84b30af614a429588890fce22442eb806910ee0e0c03388868277088c421411d82761062000c5c908f617dc39180008133047404c432986f20dfc3f4432186f20da443c4223844621e218cc2c1151902a60548ba8862f2b6c5708a0f15ba2b0c0228a78861b186c30b8043026d0c2e1348a4c860f18241c442eb96620c14596408f970e023a0f2c1e50652006216dc0430c510b2e331865485670e7411c8ca300310aae2228e28854f3e3c3e542a586e221e2150c32b003109f605080ce84c7242c6d841e5861a3aba04fc9c7132a0c1c4b6409b879e3cd2014c0770039007e2628029003d01be0f284bb03d100a62578d7e803f26e4037801f0642272c014825f13c100a6153806f04fa0824032801f064e13141528449095e01bc00f832104fa27944e583f913ba26044ec85c9013e098c4a780290d02026c078895f094a2ada04fc9810546027c15089ae854f156c037801f064e152c33342a591de27b213ec27d050f253c49e89b884fb12bc28084f70526032c0888466803f26e400f827d135e07dc28084f70566257c3e9846684fb12bc4ef401f803e01ba131c94f08f62772037c4f7054a01bc165803304c60bd4175827d050e076a13ec36f05560a9c4a3831112a5098e26484c504c617443144263854a01bc2a58065059600cc0fb855b098a132c0b8866705b601e400e827d04c50b6e03282cb130204546b342cb89ee1404233426393da244c26584c905f6098a155c36f12e20c444fc42a7853e0dbc4b583111389098e13180d4854b140427b8467022212bc06589af03ee1f4c4dc82a18566257a131c96d13da0c2c4e34259898a377a127c3111481090e44283730fe908e606687dd023e0c2400c4233862e3a5a118c32f15fa00620f8c13d1ee9039e1318a16819b0cc41878018809f013c046401983b619dc00c402181e2352a00cc24f046608c406681db00ca19d412c832501ce08e41db8daf055a00640f888728033076c010840f046226fc00c41f19ea607c211cc1db046601942058abc8467076c11c80210466019415283250486101c1d782a0854b0a940ed8065046220843b742a583b6102411c428d8736168c5b4423983b6019412c83250466033400c83db05a20a3417a821f0b3e168407a800f014208e413a82a103062b0a150c06505063364143428d83b6019412c83db046603340028007010203d42d4823904e90966119823103b6019400c80f10cea21cc0f880311e8e0964068424f8462033443388271a3e21920f8c0cd03b6078c48b851503e108ce118801901e2079c0ed806500320b445614231819a21cc43281db0cea21d428e82310ada1f8c63489c310cd08c606688650a3e076c33a8cfd10e903360ed8677019a076a0dac5f90369075e1f281d6803300640edc0d510d100663dc81db003107c6413851910c9076e0ec867710e6004c20b40198f7219dc33a8013003221cc033867b18fe0b2a00cc01300ca1f8c43a886710e6149400c85f31801075e76986f90e8214ec29c8c08837718245c341a78156059a076c469079a036c07681bb1bc213cc24a40d583b6069c41381d701aa1ee406d84ab10dd075e0d3882707a2327437c87410a7614e45c041a783ae219400188730796069c0f887e30a3e3c6c43a864f0a8a206c2c78ebb0ad608c20f8c1a7000621cc0f8893710de3cac4c841a78466069c3f1423383ae219400183ff10e5069e0eb886510ce33840f881a70ac61d2404b87450dc2000c43981d710ca0fdc28e8ebb0cf23144118c609197221b20f8c7b903ae219400189fb10e5075e0eb81db800621ca0ebc1f110de05ac3dc81d710ce32ac06985911321075e32483c503e221bc0eb87e30a3e072a0ebc1f110de076c0eb8a7d157208c443383cf10e215a47b541f1800621cc25587b9094a21ac5848e1e83af075c43581f1094a21ba0f8c3ed10ce19240eb886b000621cc2fc88db095e21b20edc16b0f71075e00188731c3e0fb460d886683972b4c71241099956042460741b78b4207c203fc64f00fd01b61e7806c834f004c0e541a58cea281a0a7ce1302cd008e011828c825b0a940d3412987ea101206fc0651361027e0828f5c80b31614119404b9a2a0c62023c8ad11662e7c452403185420aaa001c00302e612fc339803100961f2c1e780468063000c018852f009601640eb8155079e34ac63e87450f1a1b8406f87f70e72269c440809f10962bdc22587c704de1b64459409f86da19cc1e484b9013d037e1e78d2b0e961b4c63e888f01be0f0c44040df809600c40018059079e31f43c6852f071a06dc3e386d9094e22ca02cc3cf0c86000c018804b07ee12cc69587430e9630143698ded18fa20d47a187c71db6212c1048b9107f5000e018804b01be15cc0a7800300b2183428b89b710ce04a46068826825314bc0eb81550e4e0f0423540598ae621c4447860f1a8230341e087271069000e09480f101be00c4297804b0ce612cc2c184c50aea166c00184a70972069409d824f025a0e1c4cb85c71496367430081db16f60554288845d088e0164342424f872203420d2c5750cc206947478bb705420eaa0edcbdf104d053e09480f10096037c2b98643006230e41e289cd1a82) (q (ReplayFast.packedGroup 6 0x1601e80050cee068c003803904ae0b3c05780b70056019c14683b7191e19d400980650b42168c1eb80f50496098c69f8529025900f601c867701f600aa01cc0050226095a015c257000a044c0184007861200160328005016e030400340259aea0aac08e400783ca00c401b80d0800b19dc0d18065004a19d415f802b0ba22e9410d8007000a06b41794005804a019401585d10436001433b81a3057e19d45d28c8f07720b8c01e80b704ae0af40f381f112b6232c4fa8237049500ae0128677007a0afc05b81a303ee019401580390a9e323c063828c807319dc012803d057e068c12b8065057a00e409488ff186e0edc70581e709fe0b940e8403d80ca101c033403983c60afc05b867700ca009415e802b043600f406780390505033e12b81d503460094032831b03060edc06783d71711033e0128a3113e900f601280650056086c2d185a10cea00f4146817104c603d201ec06500732a3c075402b807200f4146832c804b0afc0128677034500960328025151e0edc0158215055a019405b80ea8057009401c8065064a0d9c54783611e8e390c0da802b0522078a012c67700ce08440d180fd0ca20a3417f83a70cea06ac12b823b00ca06841718623099a079c0b28257016e01941fb8a13059e033c0e681b7165e009454d41cd94b20a3c51f41b7860a296c54c8025866a0092067c06507ee033c14f8305051e29020d0c0670422068c0fb80fd03420a342aa855b0356095c05b832d03ce05e60c38c1302f217720d5c25703ba03ee0338211034607dc07e81a1051a0edc032856305ca17ac07a827f00ce08440d181f701fa06841ca81ab00ca284c10a81b70a1a143c2ef826b039a2a7c07d41cd80ce0e5420782cf00ca284c0d1828d076e03f42b182e5042a01140798305066a1eea0dbc0670422068c07e8395081e06ac14683b700ca158c172855f191e083c6a681cd036e09ac10141cd83460a341db806501fa158c1728d4d00ce0e54509821103ee06842aa855b081e085407d81e7098207345f985dd182503ee33a801301f507360e681e6836f12dc24784af03ce1b5421940fd80ce0e54207806503460a341dd83b70356284c647855d0aae0d7c2d885a9041e07dc0ef8e050abe085433a863101fa03ec03b81570daa36c40c3851100ba09d207dc2430bf203ec5ea88b481fb110c78180fd036d06ae0d58b60851b019c18a806514260c7414e82db019d093e25784328357019459f829f14d5019e33a824f0356019c45e80650cea00645d2860f053906ae067824f00ca02dc50982ad051a006414e831103560a7c54c424f80ca02dc50980cf060a0064164830305c62a6414f8a4083870a7c02241ab849e0a720d1c2bf038601940d181ab05d5068e12b82bf05d6070c0d182cf00ce235216dc63303b3299c14f8b3a83870bac03381c314fa0afc12b806502e200e416d8065069207640b083bc85d7019417582bf06ca1052175c06506a20baa182ca5f053e2cb2175c257057e0d9416742db91aa10520d5c16103550b3e03280cf15ae0a7c53142c994260a741758305053e297a15fc40b04ad0ade2cf85ab05b50aa6222851100b6177a0f6c3c1076e07b2153c67700061efa152c4a30549073629884c080531fdc01441c5859e1efa081c2a70f9101165b08b3d05520adc5198b3d020603dc5468adf008a07140e64103820601143da80cf057e01143df42bf967a0afc5a883f916ae2b7c15b804504ea0c640e2c1c51aca05c215fcb3d057e0b2413482a88593040c02287b4856f2cf415b82b5164d0ade16482b716290b2615f8033167a01144f289e704d601443848e4f0a620b04546810b02a61fe215bcb3d056e0b245ab86891519040e1c7810314660dfc59e4103857e0e44022809d0476013401980910206127c6fd4391857e011411d80331cf20134048853113ca279c59e81710216054c3fc8b1504922d7215fcb3d00620e3c15482bf16ae071456f438f951a0b0459e43858892138a022c38f16b20e145198b5d167a2d840228a8d021a2b7a1c7c41f096e12f45db8030870b045456f437f84c22d72154c2bb1629073615f8b56819f095c2058b57016e2d4433a867700ca0dfc0e680c102ce00c40f280a1006e0aa4067437f8cee19d459e837f00ca0f5416887c886ff019416887ca839b076400981cd117a019c12141cd8c8627a40e688370fe60f8c1bf83851106006410a884c853b0a745b141db96fa076a184c1d904ad0a8618482a086d314ac67c821684b7096c1b443899afa387a117c22f134d0e1e2ff862886f712dc0f74371912e241c44d43398b56168c0e38cb8854b0a9442142fd830a062450842cd84da0ee2101c2cd0ea6080a166c7550e990a765a0829f14d90a2630b861b026d09ee2ca84d90cca16020b4ce83159903ae0b48e4301d60a2212bc67504f6019412b829d01420d8415489de853b2af4032425780ca07f656f83a9158506de0268274818300c413d840b081a03040328f47021e09dc22b81d90cee06dc3b741cd906e0f7419c41b780ca070c0e680ae8183030430181fd00ca059c49c829d0142095c1da83b301ea11bc0db42578346059a0dbc5a10aca06dc2bd862281830194060816703860ecc1da80310142019414e8939019a00dc1cb82cd00261a1c2bd82fc839b0e8412e8256836b172c1ec81cc81b3) (ReplayFast.packedGroup 6 0x17e445941e1892622aa093c4d50b9a049c30481e0802715e400940af822a02ba0f0c57d0afe00c46bf828283a3049c18341b783a2000c032415b83c201220a6c15b036e091459d40d7829a05941468049121e035c1c180fa80f710fc03d8e290421093653a8abb058a2b2a0eccaa7141203dc53841cd8a62019a073c277016e096c073825304a228720e2c111006104ee138813a8103147428b88b88053020401440f3958609345074023838a03cc057802309163d1a0e2c0af05a20122079c0f30272019a079c023015e12bc7a340af896e12f401180af00762edc0e240af8046041c08983168047008c022829f039a03cc03384b7000e02bc53241cd804612f401881cd176d03ce25e802382e2076402480f309420d3c01141d9806205c4022804904aa03cc01181d9069e1294137429783d607f2137c067176e04e422780f914c9095614f804481b712bc03340cb8046032c25e84b704aa09cc5db811301b5032e06581d481b7019c5078add089e2b6a065c0230196122c257806701b604e651481391675036e0658023091612bc03380db0576040a065c023019609bc5818b17056a2bfa137c26f055e0aec59440238062008c02480f3052e0a9c1588b3f158638c41638027166d0ac607c82bb14d50a9e51482bb1469008e07884b7097a2edc03380db0206008c15d8a2880470aec59d802316710a7e514829f14010a5e5118b0301f2294213ec0c103f909be58d82c3167d098e1918c10822f045c342804882af055c1984255822609540888a0e84ab2b0c05b824d84c22b72122c2451625071613e8166836f097c1268b0282b72d3c59882491615055e1a3832e8273113c59c41299556095456e4103946a2d6c2278b5e81b7288c588844f1625035625e8066819f056c14b409b8ab60b82041c1d704120842024c2a702060ac43e4851d05e603541e780490f62030471a80cf0f66159c607858f0a8a1eea024c2b1079e1f2428e82f30e9e31943e3856901b61eec624836d0f660bfc3e280490136206c13181c51d760e641048609025101260aa87f7134e09bc09c844b010602dc024806681b70ac43e48c650f8e15a41e782f30c9e055c3d981eb16e633ac47e8c9b0df21bec37e85f9016e30644da8b8f0dba1f146e2866b007a1284033854708a21f0a06ac2f305621f2406a81b70f6236d43e3857d01b506de15880d506f20bfc3e282f30c9e1f2425084a50f86019c64284c70f8e18242be81b685ff0ac43e4851d05e6193c7958f8d0f861d145b28cb885e70ac417980d51d8e1ef2179c7bd05621f241798b990f8d0bce1588c651e1e1ec2178c4b7069d046609e811885d700cc51287f90b3e03bc10e42e581020fea082c5e302090016002894885b700141b841c5800a07120f6c00503d90b3e002837a854b001415242c9800a259215fc00506510af6002832080df001403742b3800a0aca158c0050f7d04260028108855b001469c42ab800a10b2148c00505e10a3e00289b280db0014036428d800a336a13fc0050c7d098e0028d3a84af001468d424b800a2b9a013c005004d090e0028a20846f00145ec4225800a0fca077c00501dd085600287ce83d700140f541e9800a07a2108c005073d083e002888683e3001444e41ef800a21e20f3c0050fd1078e00283a483bb00141f841db800a20b20ebc005074504160358e2e8193041406441d5848209cc05b41d1800a227a081c00502061efa0e6c005039a158c259848b006212bc19285d3008210cc62b8678839b001424584b3039a0c9400f80ef0912120c2b28171000a104c33c41cd891600c200fc4c5003e1a520e5cae315560c4c54941bb8072121c03341b7884211020d9c0051a5106ae04380668347092c05b41a18116019a0bbc51b039631cc2c94157835a05da09dc23d016d04b6104827681fb001447180fc8257011416d8a12825309dc0c180cc81fb21e41b987e881f7001444c40f5800a02dc09d812a818f00141f7406780ce000c033800501ea031c44488a9078a27343a586d303b622244e68749012e229c78787eb18ca2dcc45240f5818e229c2b68c671111036e1e780ce81a30f3c16b8f14818f031c0d980d0818f20bc45380c70f820f3c4fd82d719d62f54201887b11520de410380d481a3031c453882f03ae1f02063c4ab018d033e40d81bb1de1031e45388a3096e3cac45040c1800a07ba05bc0b7109a031c41180c103ae1ed2060c0c1018e208c05b884d01a2211c07680ce81a30304063882301a21be464e80db019d034605b884d0962387c42240c7818202dc42680c7107e27ec3da84b7108e3cac067c4ab1091031e00280b7109a030406387df079e0e0c67584031a7612dc423856b199e3dac42482251081031e00280c1079e02dc42680cf19d6031c4208ab9040e34ec5c5883c818f030405b884d1aa23b1c2b480c6819f03041e780b70675031e4258c6501a903060028842816f00140018842815f113c533402f805e00cc0184067800a2252032c0050cf100f61e888190805001e14f8b3b006212f45db8b39000e22842278a29022a07f2003c03108f231ec0034039800a225a015c1571785004e25e8005113a229c25b84ab115e1a6445a4005857e0012003c47b053e2ce2002c03904ae0b3c05b86770346001c015803d051a0edc03280af000a086c1dc82b10495)))) (q (q (ReplayFast.packedGroup 6 0x112404840a9889214ca052c44908650276224842e80cf1294033409b88c2019a046c42300cd022e22c80668113117c033408788ca019a042ca7d026d016653e80588107001c1ba407f840e0bba03dcad100f309b403ac269019501ce02180070c9e1dd4210829b026d01be25c8066809f021402440478c8619cc0db402f895a019a009c4ab0091002e02080471afe174c50a8263177e00bc5db81f7000e020c0058775002602d403f85570362077c0fc8e888027001c039800c801719cc0238007005e020c1998d7f0082174c50a8263177e09a411d8bb70892002c009858703d225d44c48933044e1ab44c5898d0d8e194a009c673008e001c01780831afe01042e98a1504c62efc1348bb7003e07dc0058075038e01bc0098de51d121eb41a584bd0092030412b8a108027002c0fb8041003e35fc5db85d3142a00bc0238007010619cc03a81c700261164294804f097a01245bd80c10d0a00d468c83b080df058c03740759afe01042e98a15008e098c5df8bb700e710f46b540139afe01042e98a15008e098c0178bb70a52007c0fb8b970026343402ac1c70ccd011e005804715e609d43318d7f0c3e07dc2e98041142a2edc294802f003e001c22c805500e609fc1158229051201bc288843b0aa617bc25e82a3069e012446b868480df142c0fc815d02c22dac037803480e7198c2948673097a03044bf804901822dec506405584ea142433186730a52129425e80c116f6045c1a78170808f07dc2e98041142a002c0238667038e176c13a81a2808f35fc02085d3142a2edc017801f0016366c0fb8529000e199c2aa81c7087a26ec08d8047054619cc25e80491eba004c0608209016e093450780f704c209745444047887a26ec023859b022e015401a40478a5212f415480c1006900be0058041003e35fc5db85d3142a00bc6cd852903ee01d40cd87190a16054c00e804700e605c203ac075176e01e425e828e80f3002c0fb80410ba6007c6bf8bb7142a31941e9802f1b3601d4134807902fe14a476784591e3a29542d481710cc602a42cd84a5097a11dc38381eb015e06fc6f2407980f20274064407982fe31941e982691b3607dc6f2807902261f6203cc007003a080457d80a3051e198c3834075801601046bf8bb70ba6285401785291b3607dc5e88d11032e00d4039c66306d100d60b8810b022d00be0178d7f172e319402085d3142a0f4c02085d3142a007c0fb86670aaa05e40e3402f9afe2e5c63280410ba628541e98bb70a52002c017828104d201ec3d686670a520a04632807b0c9e11540b8402f9afe07dc0058007023a00bc05c870d0e6a0122017c117014e05c2005c035001600bc2e98d7f176e2854632808b07a500be01a802f08c218aa017c02f0a96156c333402f801600bc039818102f60cc2039c00b006a00bc632842f011602dc21a85a30b3e03bc05d86311ac60e3411f8156805f29f40058035005e01cc04380791bf600740a484cb00ea199c50a808b0b46252c15982390312364203acce70a9e155432782e080e7002c69e857d14ba01cc274402f800e00bc05c8030805f002c003802f05ca2d22017c035002a002c0178147031215f4039c08f054100be0038035002a002c27484350b4600641878afd05f60be41a0864f0431002e01a80071c4e002c0178435085e168c2e7814500e605140b382b9046101ce03980751aae00c203ac089011901ce6fd814900e603040e5801880e7339c2c18579052a2e1c04d402f8016389c017807300ea043c046c0b703c6385203ace27006101ce01780b70016389c687805103c608f2017ce27006a001c01783fa808f198c054402f8afa002c53e8e27006a001c0448073086218ac1f382010b462e1c08780190472374411981ca8017389c01a80ef001610c43158d3d0842339c262857d0c9e07140b68d6f05c20522014c28b02cd002e0778e27006a001c231845b0016152c2be8a150c3a00bc01481d7009e0cbc40581c50119002e7138035000e002c21a804700ea00a40eb4075806a389c231845b001610d4023861d0cce156c077838b009e0cbc0e2880b1a1d013e1a38344808f1874017c1430655002e23180ef1c4e13142128c570c3e193c325800b14fa2d9c57c81c71a1a0d4c09d400b98ae2c8c21284c508c603bc7138035000e00a4005807502ce07ec1008030801700d4003800b009e075c31781c6805302241fd40138e06366a003c0eb0062008c02382cd142600bc10f80ef0436004c143817114fa0294003867304fa01dc319829d0cc60b8c09380a900520b9c68c8296808f03ac01885d1008e03ae07580a1004602941ef40eb804600bc052800702ce0a4c0958f471a9612bc5b58b490cc609b4075412b800e155407783670ccd02be0de812a814b02bc0524047808e05c2052cabd03fa12dc4ef80a4825706fc0e0813e824f0c7417a4047800e104c33340139676070c5334007802602b401880130af219942be857f004602b46bf8047000e0112023c0ad1e920a0c15581fc802715fc00980471e8d004e2be857f006235fc532857d024e12f4009857f0375049e0248665053a00c452d82d9016e008c136812a802715fc00981750091004e009857f008f011c1e38022808f044c55e40138af2159c2be80810026163437c86e30afa15fc2b384bd0956019c0f08127008e) (q (ReplayFast.packedGroup 6 0x7c00c8011003229f40b385d1002a35d40e386290bfe0964012801f000e082c30480db001215fc2428217094201e40288b0d06ba0efc2d280050a21014629082bd005218ec1118725116a220c60c89cd007a10dc29e89a9106d00960b380150ba229f46ba81c7002a036c27c84f7001229f40b886a900320264003817109ee13e43548485017a165c05484ff09fa059c105802506c60af4102835d1a3206bc0ee402589fa13ec27c84f702ce00940c98074805307c419b889a804b001c00f816704162b440be80d504ea26a40e080af04520d945a54011857e004200ac0150a56149c0b380190256030415f8051002202da00ac0151ee2122c0b840158afe0024003801502e202f424584e7004a29f408e857f01ba00640b38e690c2e1314003830b045a08a415e863100ba00ac13281ed01be273a012c02902ce00540038a7d0afe03747348171017a122c273811d00ee198c0128058805315fc0b3801514fa03747348171000e02f424584e7023a015c609860a802b005400fc007018605c200ac57f01ba006415f81671cd2004625980c100f5002600480da801b15fc2ac801f091d0026008801502462ec41d981670ac600245d5817109160032008c0150022193c32680c88023005425980290916120c1c280830bfa10ac3838587025603540188171177e023c7508bb104960044076408f8b0e0eb400b85c500da258a041c0150b9e36ca014c009002a1824259857f000e29f400c812b094200a426584c50ab234dc0978bab1782020c1d68cd504f2023c05b85e31002270416e80fa811f38f41148273018204240368984805304ac00a84b3001a2eac01886a90b0e03544c1400d8c0615fc0038a7d0c36139c1d58bdd023e0c7c0a080eb061a00347714009802a180c25984f709f2198c01486290a56023c008800902461aa409580c101db03c4065408f8966005430180290c52006429582bf0cc613ec27c84f70afe29f45d88e23011e1aa47b282350256030460780170b8a00c46b581a514ed023e00a8e231762180c014862909b6198c2bf800714fa15841d9848f02ce031413c8e690452293c02ccee3051100a600a866309f213dc2e881670052048c1d98bb080531aa401840158afe29f419c8d0919720bec17b864d001200a406d801500aa13ec6b5821d029d00a606d857f011e30fc00c8a7d0672342417d81210012004465c855505ee04bc01e8ce70966001c00a805500b2029431785dd1b0a030c014821d054603b476782cf0c1503b6078826d1d562b3401380ed06f22a1a076c67101f500a60ea80f106de024200ac009002a00440038029041a174c05b8d8501860244082402999721934684802881bb113467c814881b30e640d0812c81a315346b840cf830a0302065c0cb0177045c02b8069016e00c4507817103fa029c106820b01d212840338683141603e4523409380d202da043c0a1128901a6561812900a303cc03480bb047626ac1a6898100a200cc08581930126021a05dcac3156a092456e406995862b4412f8adc807b0374448806910ce00f4107837701b203446ac80ce80d300f406e88910a3e01a40db8e110df230647bb820e80d300f4107838301ba050c43b80ed0716224428f8165000e082401880690b1e1bec37e8b8f0dc203bc44787d105da1ba463a80ba81df03b400382090062059c050861f0afa012a034c0ed000e082401880d901ba224401e856b0ad2222c44780690186187c7b8841b02a103b606e889101de02da06cc0dd112200f4024806701b2223206ec003041d01c60288090809f1d9c556403d8fce013c448803d04ae12cc253888b13262232027c7e7009e008c01e820f01de034405b836306f204b4433404f809e223c01e820f04ae03445ea8379036e3194433404f807a083c0278b730df61bf45c786e1119224fc43381b7071a001c077816b016e22340d082090942084c445404f8b1221dc0a1820e807b049c107814310ee00f41c6804f004604b40278127041e050c43b803d00e2223c1c68159016e0b4c1c080ed033a3ac40e6403d824e083c433803d111e348c448403d841e049c0a1887701ba0e4c05b82d306c6219c44884c50a5600f44158587046e067c0db857d07a6083c093814310ee0e4c05b804f048103be10782d304ae33ac65f40ed841e049c448811b16e620ac773870481bb219c093820f028621dc027889101da223c095888b01de046c06e882a81df05640ce8e5d039903b6076812b111503b60278127041e050c43b852b1b1e046c415889101bb03b4067c013111901f6295811d1d9d01c62958118809f049c0388867009e02dc09b88910a36387c37e86e111b101c6107807100fa1de40a3815b01ba0554067801d026603bc70040dd9056051c0ad88f8819f03740674147809e1cec0a18877071a02dc1c08b3082870ccc448836d06ca330a078c0f11e890246078809081d303c407440d581e207aa060c0f10181012606a8048826f06ac02440c381860122095c4b70091041e0838048821b0434024411382260122093c4bf0091045608a80488223044402440e181c2012206ec0dd009102e605c8048817f02fc024407180e2012208dc1d3009101f603e8048821f17e40bb410b84d60baa07bc39302d103be0d4829081d70adc6ce40c98c020b2a05dc00706b102d600282c88123) (ReplayFast.packedGroup 6 0x408b801300c2005443f81b3029605543f7836b1a0d00562b5800f9aa2009a005c0050072004c07d812703e200260008049001238641608ac280130e240f94001800204540114001805a002c08a8049022604340818001058204e2002c12b000a02dc06d806b05aa00242f18a2a801304ac00a800f018a001405b80db001201c400b80928013001400f812a800b12cc03284b30942002400780050412005424680bd0256012c30f82d7008100263398015001e001405e8209091a012c30f860914fa02b4062812b0942036c004838b1ce204ec114801d012a03c2004c0410102002470f86fd0e0a1b8434786371d76040422782851101010615681f1113638dc07d403d80e600f201fc22f007900ee031803c806b2e1c01e4033952200f2015cba7007900a6103803c804f32ac01e4021835a00f200bc18d029900562508015004204ac2e28017006201a40658a7514f602dc1358a72802b1284010800f004a04ac06d8551006205c4065801500661bcc0e4815f01e100860078025157e154454a80db025612cc06a8587018205c401881ff048632e4002857f18ca0084304820908e20b8403f8521016e0a9403585e3004e0b740144021800a0c9c6c2400f804600d401981f702560b442598061005603540608155007605c4056802106b6003c09f83c109422a0408082ad0d1a1b3c200403b825600d425980c1067a128400a80d502aa063c143810b040500d60b3833d006100ae0fe812b0042028455e4025804a00aa017cc0f007900ae024800b00560094016c113006100ae00583eb001600ac01d8030805700d401f802f005a002c01286830b9e08c416f80cd013a13140fd841b002600c405687ad022207541108343179e073c020852b0872361c688802b003901060208883067e20da020c04111ba1bec36d80431892035c3f24043906220cc2b5847e808307c40ed80d703cd00d60058166805f00d4017803f8016009405c8030806b00fc24484e1013900be012803f00821a0c2d1802f0016004c018811101ce075401a821506863a0201ac00b01ce075401f86830b4e059c0d385a30b3e027426e84c5070a05bc01a805d00b602c44c7404180160faa012c00b07d60092017c03f001600bc24586831296059a01ac1b91ba20062017c00b006100b609384b30016009601881670076021a00ac0a7009a03a2005c5d30082002c00a806f0015005625986828017005403280050015005600a800b00ca05cc6bf40158966005416782090125005600a80250135009e13386af0c79009601385d30082029465b8609041212cc00a812b016e01042f185210122013402986370e5a1cbc36f809709ca387c32288b4802b12cc02085d3004a04ac1278209027a00540ca819b02aa0352013c5770afe019200fc0b70966030403440159dda3a8c62040119e02319a000c04514762a2c2f38000801b02ac0b84009916a013c4414005800a02dc008860900320df425980db025612842f1863910021cbc48c88b4800b0064004857f000e0034259812b07d6009c0028f75002900160138009001a001c23a801f0022198c1f58031094204ac06d84b3000a29f401685e50182331407886a904ee09cc10a80b4805b137c2668007006202f423a857f096608ec23c8217023a01dc13b827318e2033c178822d00ba29540ec81b3044a1444016806d13e1009e004800d000e11d400f80110cc600c424284b3094204ac06d80190c120144013839303ca09dc04c818306021aa2013c019028a005200fc0191df2027a00ac0c1159d00360958011001a1eac0028007054615fc017848f08da15842a9847104161744004801f0ce6005200fca7d00ee007409281351aea18a422e85ff0315005602b8018801b036c2bf8005000e0a8c017848f08da19cc00c801508de15842a98471001a00442e88609001229f406580d502aa009c01a8179030e007a01ac2a3019603541058247078214840928f75003a00d427d819100be0a6415e82d70051007e14480851392007a01acecf057a3cf401440278ac2009c6fb85ec802b00542cd80ca805f001c10580050546003400885d10032002453e8483008600bc05284db0966001c10582a3001a182401a87ab00aa015e06082bf15a1015600387ab04d6082c151800d00ee015407b82bd15a101562bf80d50b0e02bc67140358a4200547678035057a03544d4803d0c761cbc39880970da6164c0f883c3110500be0178089011a022c04d8015006a03542c38155070e144201acd8b032e054c01a404380220e1406d4025839a14ac052401f8bfe1694288401181b6004405b80190bc604ac2508b3b05ba03ec2728ba30f150046259801101b5005606080ca802304ac00c8cb90aaa156c6738d09000a00242bf800700222bf417083eb036900460688d0914fa00142bf8007054602cc1068d8500aa0294008800f002a30fc2748a4f018203c405d401584ae00642e58043057a031c17e8b4a802315fc0028cb90aaa156c6738d0905c10016004857f000e195c0b380db002a001468480d1007a02cc008820d014a0064259801f004a0de45a88b4f168e2d545a68b5303ea17ec2088714804b07c444d85691aa1007e03c81668023059c00280d1002a036c0038bbf1782030c00c80b70966178c59d82dd03e2204444d4005800e0ba4259816702e2))) (q (q (ReplayFast.packedGroup 4 0x7c2005c0050006129c0f88e1f0df62e3c0cc803d00520b6c00c4009808e3552001c0050012000c1e788af0002002c03389931169002e001800100120f3c16b8521001622e400689cd1a5606dc015857d003200d41bc8ec8801b1d2c36983cf186a0002005c0050012000c45783cf003606dc20e800105ae001c0128b38801300140048aa3070202dc1bc801906c600041e78bd5036e001c104803102ce02844a2803715aa004401d4009800a2a8c1c080b706f200641b6836301fa21f469786fb0db62e3c602800904120364109888118ca04f409881b6801300040038481036d000600080050016000c45780490d32004c45a4001800a000400988ab00160f3c08780488003004c00680090ad6002c419800101a632747664001800a00040058069016e0f442b58cdf0092387c77a8dcb0df221fc64e87cd1e1626d4162822b045225e45ba8ac5157616941ab83550066144413d8ab2801b004c024800d0ad6041c0078005001200340838e1f0df2306400583cf0f0e000443f801719c202ac051803f157a02fa006c56b000200346a8802e801b0014004801501c2002c1e7800d10fe012400bc7850f12161c2b5851b1c3e1aac7038ddd0e7e1bec37e85430c82191c01081b70db61b84383800711661074629871508f90056004856b0016) (ReplayFast.packedGroup 2 0x1b8437d8b8f0df2306428d8001001607bc07a8da7036e001c012800d11360b6c2e684d503a20062006c52b18ca3dc47158018801700140018001094e07c401c892f03b6019c0068e1f0e0a1a3c37c8c190332009c00580d301ca038c0db8c17154a226c07f806100d601f405b400d800a000c01c84a715e2)) (q (ReplayFast.packedGroup 1 0x400380c100ce00e40f88e1f0df230644978ca7005e076a005c4a70002001c00181e700ce07c42eb81ee800f001403380030072129c0f88e1f0dfa) (ReplayFast.packedGroup 0 0x140018039000e03ec2348001055a164400481f0800f001400184a70016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22781 : (runProg 6 (evenMask 217) (s22781,get4 s22781 0) p22781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h60 h63 h64 h78 h87 h88 h94 h104 h120 h124 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u119 := (R u128 (R u120 (R u104 Z2874 104) 120) 128)
  have u118 := (R u128 (R u120 (R u104 Z2880 104) 120) 128)
  have u116 := (R u128 (R u120 (R u104 Z2883 104) 120) 128)
  have u59 := (R u63 (R u60 (R u43 Z3005 43) 60) 63)
  have good : Claims4 f s22781 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4964,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z894,(R (R Z6722 u30 30) u94 94),Z894,Z894⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u113 Z2924 113)⟩,⟨⟨Z181,(R (R Z5132 u14 14) u78 78),Z181,Z181⟩,⟨Z1088,(R (R (R Z7109 u30 30) u88 88) u94 94),Z1088,Z1088⟩,(R Z1967 u40 40),Z3328⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z5475,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1309,(R Z7502 u88 88),Z1309,Z1309⟩,(R u107 Z2232 107),Z3762⟩,⟨⟨Z599,(R (R (R Z6258 u16 16) u30 30) u94 94),Z599,Z599⟩,(R u60 Z1431 60),(R Z2381 u78 78),(R (R Z4156 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5049,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,Z6796,Z936,Z936⟩,Z1756,Z2992⟩,⟨⟨(R u65 Z226 65),(R (R Z5157 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1114,(R (R (R Z7261 u30 30) u94 94) u118 118),Z1114,Z1114⟩,(R u120 (R u104 Z2078 104) 120),Z3463⟩,⟨⟨(R u65 Z446 65),Z5678,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1347,(R (R Z7597 u30 30) u94 94),Z1347,Z1347⟩,(R u60 (R u43 Z2250 43) 60),Z3830⟩,⟨⟨Z618,Z6352,Z618,Z618⟩,(R Z1463 u124 124),(R u113 Z2507 113),Z4307⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5077 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z992,(R (R Z6908 u30 30) u94 94),Z992,Z992⟩,(R u107 Z1827 107),Z3105⟩,⟨⟨Z286,Z5197,Z286,Z286⟩,⟨(R u23 Z1158 23),(R (R Z7333 u16 16) u88 88),(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R u104 Z2097 104),Z3579⟩,⟨⟨(R Z506 u78 78),Z6000,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1387,(R (R (R Z7658 u30 30) u88 88) u94 94),Z1387,Z1387⟩,(R u45 Z2308 45),Z3881⟩,⟨⟨Z753,(R (R Z6474 u88 88) u116 116),Z753,Z753⟩,Z1572,(R u49 Z2524 49),(R (R Z4759 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z5097 u14 14) u78 78),Z141,Z141⟩,⟨Z1008,(R (R Z6992 u30 30) u94 94),Z1008,Z1008⟩,(R u104 Z1876 104),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z335,Z5361,Z335,Z335⟩,⟨Z1255,(R (R (R (R Z7367 u16 16) u30 30) u94 94) u119 119),Z1255,Z1255⟩,Z2199,Z3672⟩,⟨⟨(R u107 Z557 107),(R (R Z6136 u30 30) u94 94),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1411,(R (R (R (R Z7791 u30 30) u94 94) u118 118) u119 119),Z1411,Z1411⟩,(R u109 Z2326 109),Z4116⟩,⟨⟨Z821,(R (R (R Z6582 u30 30) u94 94) u116 116),Z821,Z821⟩,(R u63 (R u23 Z1590 23) 63),(R u60 Z2636 60),(R (R Z4906 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4986,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z920,(R Z6764 u16 16),Z920,Z920⟩,(R u128 Z1658 128),Z2946⟩,⟨⟨Z186,(R (R Z5139 u14 14) u78 78),Z186,Z186⟩,⟨Z1093,(R Z7132 u116 116),Z1093,Z1093⟩,(R u104 Z1980 104),Z3380⟩,⟨⟨Z384,Z5592,Z384,Z384⟩,⟨Z1316,(R (R Z7508 u88 88) u118 118),Z1316,Z1316⟩,(R u107 Z2236 107),Z3773⟩,⟨⟨Z605,(R (R Z6276 u16 16) u116 116),Z605,Z605⟩,Z1440,Z2435,(R (R Z4163 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5061 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z970,(R (R (R Z6820 u30 30) u88 88) u94 94),Z970,Z970⟩,Z1774,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z237 65),(R (R Z5163 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1145 u88 88) u94 94) u118 118),(R Z7297 u16 16),(R (R (R Z1145 u88 88) u94 94) u118 118),(R (R (R Z1145 u88 88) u94 94) u118 118)⟩,(R u104 Z2084 104),Z3491⟩,⟨⟨Z474,Z5774,Z474,Z474⟩,⟨(R Z1354 u94 94),(R (R (R Z7602 u30 30) u94 94) u119 119),(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u107 Z2270 107),Z3860⟩,⟨⟨(R u109 Z657 109),Z6372,(R u109 Z657 109),(R u109 Z657 109)⟩,(R Z1489 u30 30),(R u113 Z2511 113),Z4568⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5081 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z996,(R Z6924 u16 16),Z996,Z996⟩,Z1837,(R u63 (R u45 Z3121 45) 63)⟩,⟨⟨(R Z295 u78 78),Z5213,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1167 23),(R (R (R Z7338 u16 16) u88 88) u116 116),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u109 (R u107 Z2140 107) 109),Z3614⟩,⟨⟨(R Z511 u78 78),(R Z6040 u16 16),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1391,(R (R Z7703 u30 30) u94 94),Z1391,Z1391⟩,(R u109 Z2313 109),Z3885⟩,⟨⟨Z772,(R Z6522 u119 119),Z772,Z772⟩,Z1578,(R u49 Z2528 49),(R (R Z4763 u14 14) u78 78)⟩⟩,⟨⟨⟨Z159,(R (R Z5117 u14 14) u78 78),Z159,Z159⟩,⟨Z1017,(R (R (R Z7005 u30 30) u94 94) u118 118),Z1017,Z1017⟩,(R u45 Z1892 45),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R Z349 u87 87),Z5368,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1279,(R Z7406 u116 116),Z1279,Z1279⟩,Z2204,Z3688⟩,⟨⟨Z573,Z6174,Z573,Z573⟩,(R u60 Z1417 60),(R u45 Z2330 45),(R (R Z4130 u14 14) u78 78)⟩,⟨⟨(R Z826 u78 78),(R (R (R Z6590 u30 30) u94 94) u119 119),(R Z826 u78 78),(R Z826 u78 78)⟩,Z1601,(R u49 Z2688 49),(R (R Z4911 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5000,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,(R Z6771 u16 16),Z924,Z924⟩,(R u49 (R u1 Z1688 1) 49),(R u60 Z2960 60)⟩,⟨⟨Z190,(R (R Z5143 u14 14) u78 78),Z190,Z190⟩,⟨Z1098,(R (R Z7167 u118 118) u119 119),Z1098,Z1098⟩,Z1996,Z3412⟩,⟨⟨(R u104 Z392 104),Z5611,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1323,(R (R Z7532 u30 30) u94 94),Z1323,Z1323⟩,(R u107 Z2241 107),Z3799⟩,⟨⟨Z610,(R Z6304 u88 88),Z610,Z610⟩,Z1445,(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R Z4169 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5065 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z983 u87 87),(R (R (R Z6851 u30 30) u94 94) u116 116),(R Z983 u87 87),(R Z983 u87 87)⟩,Z1780,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R Z269 u14 14),(R (R Z5170 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u23 Z1150 23),(R (R Z7308 u16 16) u88 88),(R u23 Z1150 23),(R u23 Z1150 23)⟩,(R u104 Z2088 104),Z3515⟩,⟨⟨(R Z484 u14 14),Z5960,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1359 u94 94),(R (R (R Z7643 u30 30) u88 88) u94 94),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u107 Z2277 107),Z3864⟩,⟨⟨(R u109 Z664 109),(R (R Z6416 u30 30) u94 94),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1507,(R u113 Z2515 113),(R (R Z4733 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5089 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1000,(R (R Z6950 u30 30) u94 94),Z1000,Z1000⟩,(R Z1858 u40 40),(R u109 Z3150 109)⟩,⟨⟨(R Z299 u78 78),Z5256,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1204 23),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u23 Z1204 23),(R u23 Z1204 23)⟩,Z2175,Z3618⟩,⟨⟨(R u43 Z531 43),(R (R Z6068 u30 30) u94 94),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1397,(R (R (R Z7737 u30 30) u94 94) u118 118),Z1397,Z1397⟩,(R u109 Z2317 109),(R (R Z3980 u14 14) u78 78)⟩,⟨⟨Z776,(R Z6552 u116 116),Z776,Z776⟩,(R u63 Z1582 63),(R u113 Z2557 113),Z4788⟩⟩,⟨⟨⟨Z172,(R (R Z5121 u14 14) u78 78),Z172,Z172⟩,⟨(R (R Z1037 u88 88) u116 116),(R Z7053 u16 16),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,(R u109 Z1925 109),(R u63 (R (R Z3237 u47 47) u59 59) 63)⟩,⟨⟨Z353,Z5380,Z353,Z353⟩,⟨Z1286,(R (R Z7429 u88 88) u116 116),Z1286,Z1286⟩,(R u43 Z2214 43),Z3713⟩,⟨⟨(R Z588 u16 16),(R Z6218 u118 118),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u60 Z1422 60),(R u45 Z2335 45),(R (R Z4139 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6604,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R Z1622 u87 87) u127 127),Z2742,(R (R Z4915 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5024,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z931,Z6783,Z931,Z931⟩,(R u113 (R u65 Z1723 65) 113),Z2982⟩,⟨⟨Z194,(R (R Z5150 u14 14) u78 78),Z194,Z194⟩,⟨Z1105,(R (R (R Z7229 u30 30) u88 88) u94 94),Z1105,Z1105⟩,(R (R Z2021 u40 40) u47 47),Z3432⟩,⟨⟨(R u1 Z414 1),Z5653,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1337,(R (R Z7561 u118 118) u119 119),Z1337,Z1337⟩,(R u43 Z2246 43),Z3813⟩,⟨⟨Z614,Z6320,Z614,Z614⟩,Z1453,(R u128 Z2480 128),(R (R Z4182 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5071 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z988 u87 87),Z6887,(R Z988 u87 87),(R Z988 u87 87)⟩,Z1807,(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩,⟨⟨Z276,(R (R Z5178 u14 14) u78 78),Z276,Z276⟩,⟨(R u23 Z1154 23),(R (R Z7317 u16 16) u119 119),(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u120 (R u104 Z2092 104) 120),Z3572⟩,⟨⟨Z499,(R Z5984 u88 88),Z499,Z499⟩,⟨(R Z1383 u59 59),(R (R (R Z7653 u30 30) u88 88) u94 94),(R Z1383 u59 59),(R Z1383 u59 59)⟩,(R u45 Z2300 45),Z3874⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R (R Z6458 u30 30) u88 88) u94 94),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,(R Z1514 u94 94),(R u113 Z2519 113),(R (R Z4755 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5093 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1004,(R Z6971 u88 88),Z1004,Z1004⟩,(R u104 Z1864 104),(R Z3179 u64 64)⟩,⟨⟨(R u23 Z310 23),Z5342,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1213,(R (R (R Z7362 u16 16) u30 30) u94 94),Z1213,Z1213⟩,Z2193,Z3641⟩,⟨⟨(R u107 Z548 107),(R Z6124 u88 88),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1407,(R (R (R Z7778 u30 30) u94 94) u118 118),Z1407,Z1407⟩,(R u109 Z2322 109),Z4060⟩,⟨⟨Z811,(R (R Z6570 u30 30) u94 94),Z811,Z811⟩,(R u23 Z1586 23),(R u49 Z2579 49),Z4881⟩⟩,⟨⟨⟨Z176,(R (R Z5128 u14 14) u78 78),Z176,Z176⟩,⟨(R u23 Z1044 23),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u23 Z1044 23),(R u23 Z1044 23)⟩,Z1943,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z365,Z5434,Z365,Z365⟩,⟨Z1304,(R (R Z7453 u30 30) u94 94),Z1304,Z1304⟩,(R u107 Z2227 107),Z3758⟩,⟨⟨Z592,(R (R Z6246 u16 16) u88 88),Z592,Z592⟩,(R u60 Z1426 60),(R u109 Z2358 109),(R (R Z4146 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6694 u118 118),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1630,(R u63 (R u23 Z2807 23) 63),Z4954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4979,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z904,(R Z6726 u116 116),Z904,Z904⟩,(R (R Z1650 u16 16) u64 64),(R u113 Z2928 113)⟩,⟨⟨Z182,(R (R Z5133 u14 14) u78 78),Z182,Z182⟩,⟨(R Z1089 u87 87),(R Z7110 u88 88),(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R u104 Z1970 104),Z3357⟩,⟨⟨Z380,Z5479,Z380,Z380⟩,⟨Z1310,(R (R (R Z7503 u30 30) u88 88) u94 94),Z1310,Z1310⟩,(R u107 Z2233 107),Z3763⟩,⟨⟨Z602,(R (R (R Z6260 u16 16) u30 30) u94 94),Z602,Z602⟩,(R u60 Z1432 60),(R u109 (R u107 Z2409 107) 109),(R (R Z4160 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5057 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z941 23),(R (R Z6797 u30 30) u94 94),(R u23 Z941 23),(R u23 Z941 23)⟩,Z1768,(R Z2993 u124 124)⟩,⟨⟨(R u65 Z227 65),(R (R Z5158 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1127,(R (R Z7263 u30 30) u94 94),Z1127,Z1127⟩,(R u104 Z2080 104),Z3464⟩,⟨⟨(R u65 Z449 65),Z5691,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1348,(R (R Z7598 u30 30) u94 94),Z1348,Z1348⟩,(R u43 Z2251 43),Z3854⟩,⟨⟨(R u45 Z631 45),(R Z6356 u88 88),(R u45 Z631 45),(R u45 Z631 45)⟩,(R Z1464 u124 124),(R u113 Z2508 113),Z4476⟩⟩,⟨⟨⟨Z87,(R (R Z5078 u14 14) u78 78),Z87,Z87⟩,⟨Z993,(R (R Z6920 u16 16) u88 88),Z993,Z993⟩,(R u107 Z1828 107),(R u63 (R u45 Z3108 45) 63)⟩,⟨⟨Z289,Z5198,Z289,Z289⟩,⟨(R u23 Z1161 23),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u45 (R u43 Z2103 43) 45),Z3581⟩,⟨⟨(R Z507 u78 78),(R Z6012 u116 116),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1388,(R (R Z7664 u88 88) u119 119),Z1388,Z1388⟩,(R u45 Z2309 45),Z3882⟩,⟨⟨Z756,(R (R Z6476 u88 88) u116 116),Z756,Z756⟩,Z1573,(R u49 Z2525 49),(R (R Z4760 u14 14) u78 78)⟩⟩,⟨⟨⟨Z146,(R (R Z5100 u14 14) u78 78),Z146,Z146⟩,⟨Z1009,(R (R Z7001 u30 30) u94 94),Z1009,Z1009⟩,Z1878,(R u128 Z3185 128)⟩,⟨⟨Z341,Z5363,Z341,Z341⟩,⟨Z1261,(R (R (R Z7368 u16 16) u30 30) u94 94),Z1261,Z1261⟩,Z2201,Z3680⟩,⟨⟨(R u107 Z558 107),Z6140,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1413,(R (R (R Z7792 u30 30) u94 94) u118 118),Z1413,Z1413⟩,(R u109 Z2327 109),(R (R Z4124 u14 14) u78 78)⟩,⟨⟨Z822,(R (R (R Z6584 u30 30) u94 94) u116 116),Z822,Z822⟩,(R u63 Z1591 63),(R u60 Z2648 60),(R (R Z4908 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4989,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z921,(R (R Z6767 u16 16) u88 88),Z921,Z921⟩,(R u128 Z1661 128),(R u60 Z2947 60)⟩,⟨⟨Z187,(R (R Z5140 u14 14) u78 78),Z187,Z187⟩,⟨(R Z1094 u87 87),(R (R Z7138 u30 30) u94 94),(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u104 Z1982 104),Z3392⟩,⟨⟨(R u104 Z386 104),Z5596,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1317,(R (R Z7522 u30 30) u94 94),Z1317,Z1317⟩,(R u107 Z2237 107),Z3774⟩,⟨⟨Z606,(R (R Z6280 u16 16) u118 118),Z606,Z606⟩,Z1441,(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R Z4164 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5062 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z971,(R (R Z6824 u88 88) u116 116),Z971,Z971⟩,Z1775,(R Z2998 u124 124)⟩,⟨⟨(R u65 Z239 65),(R (R Z5165 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1146 u94 94) u118 118),(R (R (R Z7298 u16 16) u30 30) u94 94),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,(R u120 (R u104 Z2085 104) 120),Z3496⟩,⟨⟨Z475,Z5777,Z475,Z475⟩,⟨(R Z1355 u94 94),(R (R Z7603 u30 30) u94 94),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u107 Z2272 107),Z3861⟩,⟨⟨(R u109 Z659 109),(R Z6384 u116 116),(R u109 Z659 109),(R u109 Z659 109)⟩,(R Z1490 u30 30),(R u113 Z2512 113),Z4584⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5082 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z997,(R (R Z6929 u16 16) u119 119),Z997,Z997⟩,Z1840,(R u109 Z3137 109)⟩,⟨⟨Z296,Z5247,Z296,Z296⟩,⟨(R u23 Z1168 23),(R (R (R Z7340 u16 16) u88 88) u119 119),(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R u109 (R u107 Z2141 107) 109),Z3615⟩,⟨⟨Z512,Z6048,Z512,Z512⟩,⟨Z1393,(R (R Z7733 u30 30) u94 94),Z1393,Z1393⟩,(R u109 Z2314 109),Z3886⟩,⟨⟨Z773,(R (R Z6534 u30 30) u94 94),Z773,Z773⟩,(R u63 Z1579 63),(R u49 Z2529 49),(R (R Z4766 u14 14) u78 78)⟩⟩,⟨⟨⟨Z160,(R (R Z5118 u14 14) u78 78),Z160,Z160⟩,⟨Z1018,(R (R (R Z7006 u30 30) u94 94) u119 119),Z1018,Z1018⟩,(R u45 Z1898 45),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R Z350 u87 87),Z5371,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1281,(R (R Z7414 u30 30) u94 94),Z1281,Z1281⟩,Z2205,Z3707⟩,⟨⟨Z579,(R Z6186 u88 88),Z579,Z579⟩,Z1419,(R u45 Z2331 45),(R (R Z4132 u14 14) u78 78)⟩,⟨⟨(R Z827 u78 78),(R (R (R Z6592 u30 30) u94 94) u119 119),(R Z827 u78 78),(R Z827 u78 78)⟩,Z1604,(R u113 Z2725 113),(R (R Z4912 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5006,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R (R Z6776 u16 16) u119 119),Z926,Z926⟩,(R u49 (R u1 Z1694 1) 49),(R u60 Z2962 60)⟩,⟨⟨Z191,(R (R Z5146 u14 14) u78 78),Z191,Z191⟩,⟨Z1099,(R (R (R Z7179 u16 16) u30 30) u94 94),Z1099,Z1099⟩,(R (R Z2017 u40 40) u47 47),Z3417⟩,⟨⟨(R u104 Z394 104),Z5615,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1327,(R (R (R Z7534 u30 30) u94 94) u116 116),Z1327,Z1327⟩,Z2242,Z3800⟩,⟨⟨Z611,Z6312,Z611,Z611⟩,Z1447,(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R Z4170 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5066 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z984 u87 87),(R (R (R Z6852 u30 30) u94 94) u118 118),(R Z984 u87 87),(R Z984 u87 87)⟩,Z1781,(R u60 Z3067 60)⟩,⟨⟨(R Z271 u14 14),(R (R Z5172 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u23 Z1151 23),(R Z7310 u16 16),(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R u120 (R u104 Z2089 104) 120),Z3553⟩,⟨⟨Z488,(R Z5968 u16 16),Z488,Z488⟩,⟨Z1360,(R Z7644 u88 88),Z1360,Z1360⟩,(R Z2294 u124 124),Z3866⟩,⟨⟨Z724,(R Z6440 u119 119),Z724,Z724⟩,Z1509,(R u113 Z2516 113),(R (R Z4751 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5090 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1001,(R Z6954 u116 116),Z1001,Z1001⟩,(R Z1859 u40 40),(R u109 Z3151 109)⟩,⟨⟨Z300,Z5258,Z300,Z300⟩,⟨(R u23 Z1206 23),(R Z7354 u16 16),(R u23 Z1206 23),(R u23 Z1206 23)⟩,Z2176,Z3619⟩,⟨⟨(R u107 Z542 107),Z6094,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1400,(R (R (R Z7738 u30 30) u94 94) u119 119),Z1400,Z1400⟩,(R u109 Z2319 109),Z3988⟩,⟨⟨Z808,(R Z6554 u118 118),Z808,Z808⟩,(R u23 Z1583 23),(R u113 Z2558 113),Z4797⟩⟩,⟨⟨⟨Z173,(R (R Z5122 u14 14) u78 78),Z173,Z173⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z7054 u16 16),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,(R u109 Z1930 109),(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z354,Z5392,Z354,Z354⟩,⟨Z1292,(R (R Z7435 u30 30) u94 94),Z1292,Z1292⟩,(R u43 Z2223 43),Z3716⟩,⟨⟨Z589,(R Z6236 u16 16),Z589,Z589⟩,(R u60 Z1423 60),(R u45 Z2337 45),(R (R Z4140 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6612 u116 116),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R Z1623 u87 87) u127 127),Z2754,(R (R Z4916 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5027,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z932,(R (R Z6784 u30 30) u94 94),Z932,Z932⟩,Z1731,Z2989⟩,⟨⟨(R u1 Z195 1),(R (R Z5151 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1107,(R (R Z7234 u88 88) u118 118),Z1107,Z1107⟩,(R Z2022 u47 47),Z3434⟩,⟨⟨(R u65 Z434 65),Z5658,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R (R (R Z7569 u30 30) u88 88) u94 94),Z1341,Z1341⟩,(R u43 Z2247 43),Z3816⟩,⟨⟨Z615,(R Z6332 u116 116),Z615,Z615⟩,Z1456,(R u128 (R u104 Z2481 104) 128),(R (R Z4184 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5073 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z989,(R (R Z6892 u30 30) u94 94),Z989,Z989⟩,(R u107 Z1815 107),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩,⟨⟨Z277,(R (R Z5181 u14 14) u78 78),Z277,Z277⟩,⟨(R u23 Z1155 23),(R (R Z7320 u16 16) u88 88),(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u104 Z2093 104),Z3574⟩,⟨⟨Z500,Z5992,Z500,Z500⟩,⟨(R Z1384 u59 59),(R (R (R (R Z7655 u30 30) u88 88) u94 94) u116 116),(R Z1384 u59 59),(R Z1384 u59 59)⟩,(R u45 Z2301 45),Z3875⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R (R Z6460 u30 30) u88 88) u94 94),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,(R Z1515 u94 94),(R u113 Z2521 113),(R (R Z4756 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5094 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1005,(R (R (R Z6973 u30 30) u88 88) u94 94),Z1005,Z1005⟩,Z1867,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u23 Z320 23),Z5353,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1215,(R (R (R Z7363 u16 16) u30 30) u94 94),Z1215,Z1215⟩,Z2195,Z3649⟩,⟨⟨(R u107 Z551 107),Z6130,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1408,(R (R (R Z7779 u30 30) u94 94) u119 119),Z1408,Z1408⟩,(R u109 Z2323 109),Z4076⟩,⟨⟨Z812,(R (R Z6572 u30 30) u94 94),Z812,Z812⟩,(R u63 (R u23 Z1587 23) 63),(R u113 Z2616 113),Z4892⟩⟩,⟨⟨⟨Z177,(R (R Z5129 u14 14) u78 78),Z177,Z177⟩,⟨Z1050,(R (R Z7065 u16 16) u119 119),Z1050,Z1050⟩,Z1962,Z3317⟩,⟨⟨(R Z374 u16 16),Z5445,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1305,(R (R (R Z7457 u30 30) u94 94) u118 118),Z1305,Z1305⟩,(R u107 Z2228 107),Z3759⟩,⟨⟨Z593,(R (R Z6248 u16 16) u88 88),Z593,Z593⟩,Z1427,(R u109 Z2360 109),(R (R Z4148 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6715 u16 16),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R Z1646 u16 16) u30 30),(R u49 Z2902 49),Z4957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4981,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z905,(R Z6732 u16 16),Z905,Z905⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R u113 Z2937 113)⟩,⟨⟨Z184,(R (R Z5136 u14 14) u78 78),Z184,Z184⟩,⟨(R Z1090 u87 87),(R (R Z7114 u88 88) u118 118),(R Z1090 u87 87),(R Z1090 u87 87)⟩,(R u104 Z1973 104),Z3375⟩,⟨⟨Z381,Z5494,Z381,Z381⟩,⟨Z1311,(R Z7504 u88 88),Z1311,Z1311⟩,(R u107 Z2234 107),Z3764⟩,⟨⟨Z603,(R Z6262 u16 16),Z603,Z603⟩,(R u60 Z1433 60),(R u109 (R u107 Z2419 107) 109),(R (R Z4161 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5058 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z954 23),(R Z6801 u116 116),(R u23 Z954 23),(R u23 Z954 23)⟩,Z1771,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z231 65),(R (R Z5159 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z7293 u16 16),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,(R u120 (R u104 Z2081 104) 120),Z3465⟩,⟨⟨Z455,Z5741,Z455,Z455⟩,⟨Z1349,(R (R (R Z7600 u30 30) u94 94) u116 116),Z1349,Z1349⟩,(R u60 (R u43 Z2252 43) 60),Z3858⟩,⟨⟨(R u45 Z633 45),(R (R Z6366 u30 30) u94 94),(R u45 Z633 45),(R u45 Z633 45)⟩,(R Z1465 u124 124),(R u113 Z2509 113),Z4492⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5079 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z994,(R Z6922 u16 16),Z994,Z994⟩,(R u107 Z1830 107),(R u45 Z3115 45)⟩,⟨⟨Z292,Z5203,Z292,Z292⟩,⟨(R u23 Z1164 23),(R (R Z7335 u16 16) u88 88),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u109 (R u107 Z2129 107) 109),Z3591⟩,⟨⟨(R Z508 u78 78),Z6032,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1389,(R (R (R Z7682 u88 88) u118 118) u119 119),Z1389,Z1389⟩,(R u45 Z2310 45),Z3883⟩,⟨⟨Z758,(R Z6486 u88 88),Z758,Z758⟩,(R u63 Z1576 63),(R u49 Z2526 49),(R (R Z4761 u14 14) u78 78)⟩⟩,⟨⟨⟨Z152,(R (R Z5115 u14 14) u78 78),Z152,Z152⟩,⟨Z1014,(R (R Z7002 u30 30) u94 94),Z1014,Z1014⟩,(R u104 Z1881 104),(R u128 Z3196 128)⟩,⟨⟨Z344,Z5366,Z344,Z344⟩,⟨Z1275,(R Z7399 u88 88),Z1275,Z1275⟩,Z2202,Z3683⟩,⟨⟨Z565,(R Z6152 u116 116),Z565,Z565⟩,Z1415,(R u109 Z2328 109),(R (R Z4126 u14 14) u78 78)⟩,⟨⟨(R Z824 u78 78),(R (R (R Z6586 u30 30) u94 94) u118 118),(R Z824 u78 78),(R Z824 u78 78)⟩,(R u63 (R u23 Z1592 23) 63),(R Z2651 u56 56),(R (R Z4909 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4992,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,(R Z6769 u16 16),Z922,Z922⟩,(R u128 Z1670 128),(R u60 Z2958 60)⟩,⟨⟨Z188,(R (R Z5141 u14 14) u78 78),Z188,Z188⟩,⟨Z1095,(R (R (R Z7141 u30 30) u94 94) u118 118),Z1095,Z1095⟩,(R u104 Z1984 104),Z3395⟩,⟨⟨(R u104 Z388 104),Z5609,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1321,(R Z7526 u116 116),Z1321,Z1321⟩,(R u107 Z2239 107),Z3793⟩,⟨⟨Z608,(R (R Z6284 u16 16) u119 119),Z608,Z608⟩,Z1442,(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R Z4166 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5063 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z972,(R (R Z6839 u30 30) u94 94),Z972,Z972⟩,Z1778,(R u107 Z3041 107)⟩,⟨⟨Z247,(R (R Z5166 u14 14) u78 78),Z247,Z247⟩,⟨(R (R (R Z1147 u88 88) u94 94) u118 118),(R (R Z7302 u16 16) u116 116),(R (R (R Z1147 u88 88) u94 94) u118 118),(R (R (R Z1147 u88 88) u94 94) u118 118)⟩,(R u104 Z2086 104),Z3506⟩,⟨⟨(R Z480 u14 14),Z5802,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1356 u94 94),(R (R (R Z7634 u30 30) u88 88) u94 94),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u107 Z2273 107),Z3862⟩,⟨⟨(R u109 Z660 109),(R Z6392 u119 119),(R u109 Z660 109),(R u109 Z660 109)⟩,Z1503,(R u113 Z2513 113),Z4616⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5083 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z998,(R (R Z6937 u30 30) u94 94),Z998,Z998⟩,Z1847,(R u109 Z3139 109)⟩,⟨⟨(R Z297 u78 78),Z5248,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1202 23),(R (R Z7341 u16 16) u88 88),(R u23 Z1202 23),(R u23 Z1202 23)⟩,Z2155,Z3616⟩,⟨⟨(R u43 Z519 43),Z6062,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1394,(R (R Z7734 u30 30) u94 94),Z1394,Z1394⟩,(R u109 Z2315 109),Z3976⟩,⟨⟨Z774,(R (R Z6536 u30 30) u94 94),Z774,Z774⟩,(R u23 Z1580 23),(R u49 Z2532 49),Z4768⟩⟩,⟨⟨⟨Z161,(R (R Z5119 u14 14) u78 78),Z161,Z161⟩,⟨Z1029,(R (R Z7007 u30 30) u94 94),Z1029,Z1029⟩,(R u109 Z1918 109),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩,⟨⟨(R Z351 u87 87),Z5374,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1283,(R Z7424 u88 88),Z1283,Z1283⟩,Z2206,Z3708⟩,⟨⟨(R Z586 u16 16),(R (R Z6198 u30 30) u94 94),(R Z586 u16 16),(R Z586 u16 16)⟩,(R u60 Z1420 60),(R u45 Z2332 45),(R (R Z4137 u14 14) u78 78)⟩,⟨⟨Z828,(R (R Z6594 u30 30) u94 94),Z828,Z828⟩,Z1610,(R u113 Z2726 113),(R (R Z4913 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5015,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z927,Z6779,Z927,Z927⟩,(R u113 (R u65 Z1714 65) 113),Z2965⟩,⟨⟨Z192,(R (R Z5148 u14 14) u78 78),Z192,Z192⟩,⟨Z1101,(R (R Z7193 u30 30) u94 94),Z1101,Z1101⟩,(R (R Z2018 u40 40) u47 47),Z3418⟩,⟨⟨(R u104 Z397 104),Z5630,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1335,(R (R (R Z7535 u30 30) u94 94) u118 118),Z1335,Z1335⟩,(R u43 Z2243 43),Z3810⟩,⟨⟨Z612,(R (R Z6314 u30 30) u94 94),Z612,Z612⟩,Z1450,(R u128 Z2473 128),(R (R Z4171 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5067 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z985 u87 87),(R (R (R Z6853 u30 30) u94 94) u119 119),(R Z985 u87 87),(R Z985 u87 87)⟩,Z1782,(R u60 Z3072 60)⟩,⟨⟨(R Z272 u14 14),(R (R Z5173 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u23 Z1152 23),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u104 Z2090 104),Z3560⟩,⟨⟨Z489,Z5972,Z489,Z489⟩,⟨Z1361,(R (R Z7647 u88 88) u116 116),Z1361,Z1361⟩,(R u45 Z2298 45),Z3868⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z6454 u88 88),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,Z1510,(R u113 Z2517 113),(R (R Z4752 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5091 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1002,(R Z6956 u119 119),Z1002,Z1002⟩,(R Z1862 u40 40),(R Z3153 u127 127)⟩,⟨⟨(R u23 Z308 23),Z5263,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1207 23),(R Z7355 u16 16),(R u23 Z1207 23),(R u23 Z1207 23)⟩,Z2177,Z3620⟩,⟨⟨(R u107 Z545 107),(R Z6108 u16 16),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1403,(R (R Z7739 u30 30) u94 94),Z1403,Z1403⟩,(R u109 Z2320 109),Z4044⟩,⟨⟨Z809,(R Z6558 u119 119),Z809,Z809⟩,Z1584,(R u49 Z2576 49),Z4847⟩⟩,⟨⟨⟨Z174,(R (R Z5125 u14 14) u78 78),Z174,Z174⟩,⟨(R (R Z1040 u88 88) u116 116),(R (R Z7056 u16 16) u88 88),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,(R u109 Z1931 109),(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z356,Z5406,Z356,Z356⟩,⟨Z1293,(R (R Z7444 u30 30) u94 94),Z1293,Z1293⟩,(R (R (R u43 Z2225 43) u47 47) u59 59),Z3719⟩,⟨⟨(R Z590 u16 16),(R Z6240 u16 16),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1424,(R u109 Z2356 109),(R (R Z4142 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6620 u119 119),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R (R Z1624 u87 87) u127 127),(R Z2756 u56 56),(R (R Z4919 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5042,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z933,(R Z6788 u116 116),Z933,Z933⟩,Z1742,Z2990⟩,⟨⟨(R u65 Z221 65),(R (R Z5152 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1108,(R (R Z7239 u30 30) u94 94),Z1108,Z1108⟩,(R Z2048 u119 119),Z3437⟩,⟨⟨(R u65 Z437 65),Z5664,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1342,(R Z7570 u88 88),Z1342,Z1342⟩,(R u60 (R u43 Z2248 43) 60),Z3817⟩,⟨⟨Z616,(R Z6334 u118 118),Z616,Z616⟩,(R Z1461 u124 124),(R u49 Z2505 49),Z4280⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5075 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z990,(R Z6898 u119 119),Z990,Z990⟩,(R u107 Z1818 107),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩,⟨⟨Z283,(R (R Z5185 u14 14) u78 78),Z283,Z283⟩,⟨(R u23 Z1156 23),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u23 Z1156 23),(R u23 Z1156 23)⟩,(R u120 (R u104 Z2094 104) 120),Z3575⟩,⟨⟨Z501,(R (R Z5994 u30 30) u94 94),Z501,Z501⟩,⟨(R Z1385 u59 59),(R (R (R (R Z7656 u30 30) u88 88) u94 94) u118 118),(R Z1385 u59 59),(R Z1385 u59 59)⟩,(R u45 Z2306 45),Z3878⟩,⟨⟨Z751,(R Z6462 u88 88),Z751,Z751⟩,(R Z1516 u94 94),Z2522,(R (R Z4757 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5095 u14 14) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1006,(R (R Z6977 u88 88) u116 116),Z1006,Z1006⟩,(R u104 Z1870 104),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z328,Z5357,Z328,Z328⟩,⟨Z1218,(R (R (R (R Z7365 u16 16) u30 30) u94 94) u116 116),Z1218,Z1218⟩,Z2196,Z3654⟩,⟨⟨(R u107 Z554 107),Z6132,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1409,(R (R (R (R Z7787 u30 30) u94 94) u116 116) u118 118),Z1409,Z1409⟩,(R u109 Z2324 109),Z4084⟩,⟨⟨Z813,(R (R Z6574 u30 30) u94 94),Z813,Z813⟩,(R u63 Z1588 63),(R u113 Z2617 113),(R (R Z4904 u14 14) u78 78)⟩⟩,⟨⟨⟨Z178,(R (R Z5130 u14 14) u78 78),Z178,Z178⟩,⟨Z1076,(R Z7091 u118 118),Z1076,Z1076⟩,(R Z1964 u40 40),Z3323⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z5455,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1306,(R (R Z7459 u30 30) u94 94),Z1306,Z1306⟩,(R u107 Z2229 107),Z3760⟩,⟨⟨Z596,(R Z6252 u16 16),Z596,Z596⟩,(R u60 Z1428 60),(R u109 Z2361 109),(R (R Z4150 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6717,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R Z1647 u30 30) u64 64),(R u49 Z2911 49),Z4960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4985,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z906,(R (R Z6739 u30 30) u94 94),Z906,Z906⟩,Z1657,Z2942⟩,⟨⟨Z185,(R (R Z5138 u14 14) u78 78),Z185,Z185⟩,⟨(R Z1091 u87 87),(R (R Z7128 u30 30) u94 94),(R Z1091 u87 87),(R Z1091 u87 87)⟩,Z1976,Z3378⟩,⟨⟨(R u104 Z383 104),Z5588,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1315,(R (R Z7507 u88 88) u116 116),Z1315,Z1315⟩,(R u107 Z2235 107),Z3765⟩,⟨⟨Z604,(R Z6264 u16 16),Z604,Z604⟩,Z1434,(R u109 (R u107 Z2421 107) 109),(R (R Z4162 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5060 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z960,(R Z6819 u88 88),Z960,Z960⟩,Z1772,(R Z2995 u124 124)⟩,⟨⟨(R u65 Z232 65),(R (R Z5160 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R (R Z1143 u88 88) u94 94) u118 118),(R (R Z7295 u16 16) u88 88),(R (R (R Z1143 u88 88) u94 94) u118 118),(R (R (R Z1143 u88 88) u94 94) u118 118)⟩,(R u120 (R u104 Z2083 104) 120),Z3467⟩,⟨⟨Z459,Z5762,Z459,Z459⟩,⟨Z1353,(R (R (R Z7601 u30 30) u94 94) u118 118),Z1353,Z1353⟩,(R u107 Z2269 107),Z3859⟩,⟨⟨(R u45 Z634 45),(R (R Z6368 u30 30) u94 94),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1466,(R u113 Z2510 113),Z4508⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5080 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z995,(R (R (R Z6923 u16 16) u30 30) u94 94),Z995,Z995⟩,Z1833,(R u63 (R u45 Z3117 45) 63)⟩,⟨⟨(R Z294 u78 78),Z5206,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1166 23),(R (R Z7336 u16 16) u88 88),(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u109 (R u107 Z2139 107) 109),Z3613⟩,⟨⟨(R Z510 u78 78),Z6034,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1390,(R (R Z7688 u30 30) u94 94),Z1390,Z1390⟩,(R u45 Z2311 45),Z3884⟩,⟨⟨Z764,(R (R Z6498 u30 30) u94 94),Z764,Z764⟩,(R u23 Z1577 23),(R u49 Z2527 49),(R (R Z4762 u14 14) u78 78)⟩⟩,⟨⟨⟨Z158,(R (R Z5116 u14 14) u78 78),Z158,Z158⟩,⟨Z1015,(R (R (R Z7004 u30 30) u94 94) u116 116),Z1015,Z1015⟩,(R Z1887 u116 116),(R (R Z3209 u94 94) u118 118)⟩,⟨⟨(R Z347 u87 87),Z5367,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1278,Z7401,Z1278,Z1278⟩,Z2203,Z3684⟩,⟨⟨Z568,(R Z6160 u119 119),Z568,Z568⟩,Z1416,Z2329,(R (R Z4128 u14 14) u78 78)⟩,⟨⟨(R Z825 u78 78),(R (R (R Z6588 u30 30) u94 94) u118 118),(R Z825 u78 78),(R Z825 u78 78)⟩,Z1599,(R u49 Z2682 49),(R (R Z4910 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4996,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z923,(R (R (R Z6770 u16 16) u30 30) u94 94),Z923,Z923⟩,(R (R Z1672 u88 88) u94 94),(R u60 Z2959 60)⟩,⟨⟨Z189,(R (R Z5142 u14 14) u78 78),Z189,Z189⟩,⟨Z1096,(R (R (R Z7142 u30 30) u94 94) u119 119),Z1096,Z1096⟩,(R Z1994 u118 118),Z3399⟩,⟨⟨Z390,Z5610,Z390,Z390⟩,⟨Z1322,(R (R Z7531 u30 30) u94 94),Z1322,Z1322⟩,(R u107 Z2240 107),Z3794⟩,⟨⟨Z609,Z6296,Z609,Z609⟩,Z1444,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z4168 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5064 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,(R Z6843 u116 116),Z982,Z982⟩,Z1779,(R u107 Z3045 107)⟩,⟨⟨Z263,(R (R Z5167 u14 14) u78 78),Z263,Z263⟩,⟨(R u23 Z1149 23),(R Z7307 u16 16),(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R u120 (R u104 Z2087 104) 120),Z3512⟩,⟨⟨Z483,Z5855,Z483,Z483⟩,⟨(R Z1358 u94 94),(R (R Z7639 u88 88) u118 118),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u107 Z2275 107),Z3863⟩,⟨⟨(R u109 Z663 109),(R (R Z6414 u30 30) u94 94),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1506,(R u113 Z2514 113),Z4688⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5086 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z999,(R Z6947 u88 88),Z999,Z999⟩,Z1853,(R u109 Z3141 109)⟩,⟨⟨(R Z298 u78 78),Z5253,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1203 23),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u23 Z1203 23),(R u23 Z1203 23)⟩,Z2173,Z3617⟩,⟨⟨(R u43 Z522 43),(R (R Z6066 u30 30) u94 94),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1395,(R (R (R Z7736 u30 30) u94 94) u116 116),Z1395,Z1395⟩,(R u109 Z2316 109),(R (R Z3978 u14 14) u78 78)⟩,⟨⟨Z775,Z6540,Z775,Z775⟩,(R u63 (R u23 Z1581 23) 63),(R u113 Z2556 113),Z4787⟩⟩,⟨⟨⟨Z164,(R (R Z5120 u14 14) u78 78),Z164,Z164⟩,⟨(R Z1036 u88 88),(R (R Z7027 u116 116) u118 118),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u109 Z1924 109),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R Z352 u87 87),Z5376,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1284,(R (R (R Z7425 u30 30) u88 88) u94 94),Z1284,Z1284⟩,(R u43 Z2212 43),Z3712⟩,⟨⟨(R Z587 u16 16),(R (R Z6200 u30 30) u94 94),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1421,(R u45 Z2334 45),(R (R Z4138 u14 14) u78 78)⟩,⟨⟨(R Z829 u78 78),(R (R Z6596 u30 30) u94 94),(R Z829 u78 78),(R Z829 u78 78)⟩,(R (R Z1620 u87 87) u127 127),(R (R Z2731 u118 118) u119 119),(R (R Z4914 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5023,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z930,(R Z6781 u88 88),Z930,Z930⟩,(R u113 (R u65 Z1720 65) 113),Z2978⟩,⟨⟨Z193,(R (R Z5149 u14 14) u78 78),Z193,Z193⟩,⟨Z1102,(R (R Z7218 u30 30) u94 94),Z1102,Z1102⟩,(R (R Z2020 u40 40) u47 47),Z3420⟩,⟨⟨(R Z400 u88 88),Z5641,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1336,(R (R (R Z7536 u30 30) u94 94) u119 119),Z1336,Z1336⟩,(R u60 (R u43 Z2245 43) 60),Z3811⟩,⟨⟨Z613,(R (R Z6316 u30 30) u94 94),Z613,Z613⟩,Z1451,(R u128 (R u104 Z2478 104) 128),(R (R Z4172 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5068 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z986,(R Z6885 u16 16),Z986,Z986⟩,(R u43 Z1789 43),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨(R Z273 u14 14),(R (R Z5176 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u23 Z1153 23),(R (R Z7315 u16 16) u116 116),(R u23 Z1153 23),(R u23 Z1153 23)⟩,(R u120 (R u104 Z2091 104) 120),Z3561⟩,⟨⟨Z495,Z5976,Z495,Z495⟩,⟨Z1362,(R (R (R Z7652 u30 30) u88 88) u94 94),Z1362,Z1362⟩,(R u45 Z2299 45),Z3873⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z6456 u88 88),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,(R Z1513 u94 94),(R u113 Z2518 113),(R (R Z4753 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5092 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1003,(R (R Z6962 u30 30) u94 94),Z1003,Z1003⟩,(R Z1863 u40 40),Z3158⟩,⟨⟨Z309,Z5271,Z309,Z309⟩,⟨(R u23 Z1209 23),(R (R Z7357 u16 16) u116 116),(R u23 Z1209 23),(R u23 Z1209 23)⟩,Z2178,Z3635⟩,⟨⟨(R u107 Z547 107),Z6120,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1404,(R (R (R Z7772 u30 30) u94 94) u118 118),Z1404,Z1404⟩,(R u109 Z2321 109),(R (R Z4052 u14 14) u78 78)⟩,⟨⟨Z810,(R Z6560 u119 119),Z810,Z810⟩,(R u63 Z1585 63),(R u49 Z2578 49),Z4874⟩⟩,⟨⟨⟨Z175,(R (R Z5127 u14 14) u78 78),Z175,Z175⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z7058 u16 16),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,Z1939,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z359,Z5410,Z359,Z359⟩,⟨Z1302,(R Z7448 u116 116),Z1302,Z1302⟩,(R u107 Z2226 107),Z3756⟩,⟨⟨(R Z591 u16 16),(R Z6244 u16 16),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1425,(R u109 Z2357 109),(R (R Z4144 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z6680 u116 116) u119 119),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1625,(R Z2757 u56 56),Z4950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5045,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z934,(R Z6794 u88 88),Z934,Z934⟩,Z1754,Z2991⟩,⟨⟨(R u65 Z225 65),(R (R Z5155 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1111,(R (R Z7248 u30 30) u94 94),Z1111,Z1111⟩,(R u104 Z2076 104),Z3460⟩,⟨⟨(R u65 Z440 65),Z5666,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,(R (R Z7588 u30 30) u94 94),Z1343,Z1343⟩,(R u43 Z2249 43),Z3823⟩,⟨⟨Z617,(R Z6340 u119 119),Z617,Z617⟩,(R Z1462 u124 124),(R u113 Z2506 113),Z4291⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5076 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z991,(R Z6905 u88 88),Z991,Z991⟩,(R u107 Z1819 107),(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z285,Z5196,Z285,Z285⟩,⟨(R u23 Z1157 23),(R (R Z7329 u16 16) u119 119),(R u23 Z1157 23),(R u23 Z1157 23)⟩,(R u120 (R u104 Z2095 104) 120),Z3578⟩,⟨⟨Z505,Z5997,Z505,Z505⟩,⟨(R Z1386 u59 59),(R (R (R (R Z7657 u30 30) u88 88) u94 94) u119 119),(R Z1386 u59 59),(R Z1386 u59 59)⟩,(R u45 Z2307 45),Z3880⟩,⟨⟨Z752,(R Z6464 u88 88),Z752,Z752⟩,(R Z1517 u94 94),(R u49 Z2523 49),(R (R Z4758 u14 14) u78 78)⟩⟩,⟨⟨⟨Z139,(R (R Z5096 u14 14) u78 78),Z139,Z139⟩,⟨Z1007,(R (R Z6983 u30 30) u94 94),Z1007,Z1007⟩,(R u104 Z1874 104),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z331,Z5358,Z331,Z331⟩,⟨Z1254,(R (R (R (R Z7366 u16 16) u30 30) u94 94) u118 118),Z1254,Z1254⟩,Z2197,Z3656⟩,⟨⟨(R u107 Z556 107),(R (R Z6134 u30 30) u94 94),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1410,(R (R (R (R Z7788 u30 30) u94 94) u116 116) u119 119),Z1410,Z1410⟩,(R u109 Z2325 109),Z4100⟩,⟨⟨Z820,(R (R Z6576 u30 30) u94 94),Z820,Z820⟩,(R u23 Z1589 23),(R (R Z2626 u116 116) u119 119),(R (R Z4905 u14 14) u78 78)⟩⟩,⟨⟨⟨Z179,(R (R Z5131 u14 14) u78 78),Z179,Z179⟩,⟨Z1077,(R (R Z7098 u30 30) u94 94),Z1077,Z1077⟩,(R Z1965 u40 40),Z3326⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z5473,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1307,(R (R Z7492 u30 30) u94 94),Z1307,Z1307⟩,(R u107 Z2230 107),Z3761⟩,⟨⟨Z597,(R Z6256 u16 16),Z597,Z597⟩,(R u60 Z1429 60),(R u109 Z2363 109),(R (R Z4152 u14 14) u78 78)⟩,⟨⟨Z883,(R Z6719 u88 88),Z883,Z883⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u113 Z2921 113),Z4961⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22781 ok22781)
