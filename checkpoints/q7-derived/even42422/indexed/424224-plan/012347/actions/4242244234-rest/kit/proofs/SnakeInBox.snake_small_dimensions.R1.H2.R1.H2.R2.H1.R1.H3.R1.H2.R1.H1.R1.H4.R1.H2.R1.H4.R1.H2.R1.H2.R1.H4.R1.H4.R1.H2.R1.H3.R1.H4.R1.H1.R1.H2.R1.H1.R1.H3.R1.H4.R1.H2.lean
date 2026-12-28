import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s25067 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 51207214) (lf 3589) (lf 3589)) (node (lf 46488235) (lf 17475181277208) (lf 46488235) (lf 46488235)) (node (lf 54367883) (lf 17611278546958) (lf 54367883) (lf 54367883)) (lf 8953285932850350)) (node (node (lf 13766479907972) (lf 17480968371258) (lf 13766479907972) (lf 13766479907972)) (node (lf 16020019) (lf 15415742873640) (lf 16020019) (lf 16020019)) (node (lf 15725791765) (lf 16377276037156) (lf 15725791765) (lf 15725791765)) (lf 66975475)) (node (node (lf 78361) (lf 34135407656) (lf 78361) (lf 78361)) (node (lf 25952611993) (lf 8952248134058038) (lf 25952611993) (lf 25952611993)) (node (lf 25475669) (lf 12668290232370) (lf 25475669) (lf 25475669)) (lf 211225)) (node (node (lf 7661178405) (lf 34150087776) (lf 7661178405) (lf 7661178405)) (node (lf 36419) (lf 29976721456) (lf 36419) (lf 36419)) (lf 29151847) (lf 211285))) (node (node (node (lf 99987) (lf 54041667) (lf 99987) (lf 99987)) (node (lf 14910510631) (lf 7471615056047134) (lf 14910510631) (lf 14910510631)) (node (lf 62235341) (lf 12251946837012) (lf 62235341) (lf 62235341)) (lf 12956659814027344)) (node (node (lf 88715) (lf 17481641819208) (lf 88715) (lf 88715)) (node (lf 16009749) (lf 7190142224722990) (lf 16009749) (lf 16009749)) (node (lf 60999) (lf 16240104994854) (lf 60999) (lf 60999)) (lf 130687)) (node (node (lf 14868143220872) (lf 27426068526) (lf 14868143220872) (lf 14868143220872)) (node (lf 49108635) (lf 7191381591232576) (lf 49108635) (lf 49108635)) (node (lf 115423) (lf 16379960391736) (lf 115423) (lf 115423)) (lf 208167)) (node (node (lf 14107824649) (lf 6415395885439000) (lf 14107824649) (lf 14107824649)) (node (lf 28642216581) (lf 16798746208360) (lf 28642216581) (lf 28642216581)) (lf 31773225) (lf 215393))) (node (node (node (lf 51718789) (lf 15419375140888) (lf 51718789) (lf 51718789)) (node (lf 45962895) (lf 13765133242398) (lf 45962895) (lf 45962895)) (node (lf 32132404879) (lf 6204153822991396) (lf 32132404879) (lf 32132404879)) (lf 64349412)) (node (node (lf 11978432910470) (lf 25004373016) (lf 11978432910470) (lf 11978432910470)) (node (lf 24878343847) (lf 7191379175313454) (lf 24878343847) (lf 24878343847)) (node (lf 25473621) (lf 8597654020845610) (lf 25473621) (lf 25473621)) (lf 33881665)) (node (node (lf 15277104901262) (lf 26892341306) (lf 15277104901262) (lf 15277104901262)) (node (lf 50687647) (lf 15420574711884) (lf 50687647) (lf 50687647)) (node (lf 117411) (lf 15970863194172) (lf 117411) (lf 117411)) (lf 214327)) (node (node (lf 24876765833) (lf 7049401782529048) (lf 24876765833) (lf 24876765833)) (node (lf 9816541705) (lf 11700580406280) (lf 9816541705) (lf 9816541705)) (lf 28087851) (lf 213369))) (node (node (node (lf 6977933276680327) (lf 13425310200886) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 10700453750265896) (lf 12529524829224) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 28105874121) (lf 8597103459721252) (lf 28105874121) (lf 28105874121)) (lf 17487962426550)) (node (node (lf 28628560517) (lf 27421874206) (lf 28628560517) (lf 28628560517)) (node (lf 8739122729) (lf 7190418176373814) (lf 8739122729) (lf 8739122729)) (node (lf 48733) (lf 8597242509288496) (lf 48733) (lf 48733)) (lf 34560918209)) (node (node (lf 15690632610948) (lf 28506630216) (lf 15690632610948) (lf 15690632610948)) (node (lf 17480565746862) (lf 16246159497252) (lf 17480565746862) (lf 17480565746862)) (node (lf 28625477) (lf 8601235755161704) (lf 28625477) (lf 28625477)) (lf 202053)) (node (node (lf 8245123388097674) (lf 7894513913724952) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 31329723081) (lf 8601222870259720) (lf 31329723081) (lf 31329723081)) (lf 16317982808236) (lf 211867)))) (node (node (node (node (lf 71301) (lf 51211318) (lf 71301) (lf 71301)) (node (lf 31856089765) (lf 7892865451577374) (lf 31856089765) (lf 31856089765)) (node (lf 14651005509) (lf 6274108103346196) (lf 14651005509) (lf 14651005509)) (lf 29153841)) (node (node (lf 19668491) (lf 14044996081728) (lf 19668491) (lf 19668491)) (node (lf 16016933) (lf 12530061700140) (lf 16016933) (lf 16016933)) (node (lf 6128982939130169364) (lf 8319476771639332) (lf 6128982939130169364) (lf 6128982939130169364)) (lf 65918651)) (node (node (lf 14955017) (lf 25814925356) (lf 14955017) (lf 14955017)) (node (lf 25818393752) (lf 13219135520826) (lf 25818393752) (lf 25818393752)) (node (lf 47701) (lf 8597655094587442) (lf 47701) (lf 47701)) (lf 210207)) (node (node (lf 6587436553) (lf 7047752515075096) (lf 6587436553) (lf 6587436553)) (node (lf 104131) (lf 16795918985266) (lf 104131) (lf 104131)) (lf 27037223) (lf 218453))) (node (node (node (lf 18092549) (lf 58769443) (lf 18092549) (lf 18092549)) (node (lf 23802500775) (lf 6768202486936606) (lf 23802500775) (lf 23802500775)) (node (lf 8318658068976836) (lf 12664263700500) (lf 8318658068976836) (lf 8318658068976836)) (lf 124531)) (node (node (lf 105133) (lf 17482178690124) (lf 105133) (lf 105133)) (node (lf 10844766130431012) (lf 12530330135598) (lf 10844766130431012) (lf 10844766130431012)) (node (lf 114393) (lf 12117460672554) (lf 114393) (lf 114393)) (lf 13449243307596894)) (node (node (lf 79507) (lf 45674542) (lf 79507) (lf 79507)) (node (lf 17070651) (lf 7895343916161088) (lf 17070651) (lf 17070651)) (node (lf 115297) (lf 8317830188539960) (lf 115297) (lf 115297)) (lf 207147)) (node (node (lf 31317118629) (lf 7893139524179992) (lf 31317118629) (lf 31317118629)) (node (lf 8036632797480068) (lf 6483700898339848) (lf 8036632797480068) (lf 8036632797480068)) (lf 31332864681) (lf 207203))) (node (node (node (lf 10228231) (lf 17480959458328) (lf 10228231) (lf 10228231)) (node (lf 62742183) (lf 14040011151390) (lf 62742183) (lf 62742183)) (node (lf 8389164252630158) (lf 8174478674646052) (lf 8389164252630158) (lf 8389164252630158)) (lf 64342228)) (node (node (lf 14179607584390) (lf 27688737816) (lf 14179607584390) (lf 14179607584390)) (node (lf 33200369319) (lf 7895341500241966) (lf 33200369319) (lf 33200369319)) (node (lf 25473609) (lf 16240641865770) (lf 25473609) (lf 25473609)) (lf 33881665)) (node (node (lf 25461273) (lf 30113579066) (lf 25461273) (lf 25461273)) (node (lf 66945695) (lf 8952252160589908) (lf 66945695) (lf 66945695)) (node (lf 118435) (lf 16248963387452) (lf 118435) (lf 118435)) (lf 215355)) (node (node (lf 6486041818646664) (lf 7893826718952472) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 14112033289) (lf 8315624722817032) (lf 14112033289) (lf 14112033289)) (lf 62248619) (lf 219513))) (node (node (node (lf 9293627404848132) (lf 15417633194038) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 25950509737) (lf 8949634914874408) (lf 25950509737) (lf 25950509737)) (node (lf 28105611464) (lf 8315765919867940) (lf 28105611464) (lf 28105611464)) (lf 17345860153)) (node (node (lf 8139287) (lf 34132786206) (lf 8139287) (lf 8139287)) (node (lf 16255315497) (lf 7190830493237302) (lf 16255315497) (lf 16255315497)) (node (lf 47643) (lf 8597654826151984) (lf 47643) (lf 47643)) (lf 67485888)) (node (node (lf 5298136284355380230) (lf 27702369356) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 98881) (lf 14523476500522) (lf 98881) (lf 98881)) (node (lf 26511909) (lf 8601373730987116) (lf 26511909) (lf 26511909)) (lf 211273)) (node (node (lf 6588487205) (lf 7895063669542936) (lf 6588487205) (lf 6588487205)) (node (lf 8177645701663940) (lf 11289068849166) (lf 8177645701663940) (lf 8177645701663940)) (lf 29150799) (lf 219519)))) (node (node (node (node (lf 71303) (lf 50415168) (lf 71303) (lf 71303)) (node (lf 89647) (lf 7470927861274654) (lf 89647) (lf 89647)) (node (lf 11688645606021706) (lf 9018489146722324) (lf 11688645606021706) (lf 11688645606021706)) (lf 33873457)) (node (node (lf 79499) (lf 15419385626688) (lf 79499) (lf 79499)) (node (lf 30696997) (lf 12804939609132) (lf 30696997) (lf 30696997)) (node (lf 7755433910044820) (lf 9023988852385828) (lf 7755433910044820) (lf 7755433910044820)) (lf 33872445)) (node (node (lf 24870465161) (lf 28499290156) (lf 24870465161) (lf 24870465161)) (node (lf 95803) (lf 7473130642643002) (lf 95803) (lf 95803)) (node (lf 115421) (lf 16791473518642) (lf 115421) (lf 115421)) (lf 199973)) (node (node (lf 6587435529) (lf 6133646028722200) (lf 6587435529) (lf 6587435529)) (node (lf 11427678725) (lf 31193878588) (lf 11427678725) (lf 11427678725)) (lf 61197991) (lf 218455))) (node (node (node (lf 70277) (lf 83576) (lf 70277) (lf 70277)) (node (lf 46489255) (lf 7894102402167838) (lf 46489255) (lf 46489255)) (node (lf 6020121941324106766) (lf 16787446986772) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 65922739)) (node (node (lf 10611334663) (lf 30107562080) (lf 10611334663) (lf 10611334663)) (node (lf 7664854567) (lf 7260785847333934) (lf 7664854567) (lf 7664854567)) (node (lf 108231) (lf 8385998030921770) (lf 108231) (lf 108231)) (lf 67501815)) (node (node (lf 41760395) (lf 26891292726) (lf 41760395) (lf 41760395)) (node (lf 33341) (lf 14594330372160) (lf 33341) (lf 33341)) (node (lf 17622443342040) (lf 9023166903013432) (lf 17622443342040) (lf 17622443342040)) (lf 201009)) (node (node (lf 24874667657) (lf 6556270813797400) (lf 24874667657) (lf 24874667657)) (node (lf 54366919) (lf 11288263542792) (lf 54366919) (lf 54366919)) (lf 16042568028328) (lf 209257))) (node (node (node (lf 37556871) (lf 15415081746462) (lf 37556871) (lf 37556871)) (node (lf 90673) (lf 8951420279105566) (lf 90673) (lf 90673)) (node (lf 21274189) (lf 9018903611069476) (lf 21274189) (lf 21274189)) (lf 31780455)) (node (node (lf 76309) (lf 34131213336) (lf 76309) (lf 76309)) (node (lf 48058007) (lf 14179597589550) (lf 48058007) (lf 48058007)) (node (lf 23368217) (lf 8317828309491754) (lf 23368217) (lf 23368217)) (lf 33878593)) (node (node (lf 84643) (lf 27430787136) (lf 84643) (lf 84643)) (node (lf 49110687) (lf 14523470733332) (lf 49110687) (lf 49110687)) (node (lf 124611) (lf 16386939738172) (lf 124611) (lf 124611)) (lf 209815)) (node (node (lf 8175442375035016) (lf 7190414149841944) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 28104298181) (lf 8316174478635016) (lf 28104298181) (lf 28104298181)) (lf 61707947) (lf 211325))) (node (node (node (lf 22722974343) (lf 17480967322678) (lf 22722974343) (lf 22722974343)) (node (lf 25816291496) (lf 7472853348814888) (lf 25816291496) (lf 25816291496)) (node (lf 43603) (lf 12666411184164) (lf 43603) (lf 43603)) (lf 6777679273082794040)) (node (node (lf 41759383) (lf 25008567336) (lf 41759383) (lf 41759383)) (node (lf 31752761) (lf 8950598866604086) (lf 31752761) (lf 31752761)) (node (lf 6237280849675981850) (lf 16378886649904) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 222127)) (node (node (lf 24606232199) (lf 34144844876) (lf 24606232199) (lf 24606232199)) (node (lf 17331155505) (lf 28364535850) (lf 17331155505) (lf 17331155505)) (lf 61196965) (lf 211277)) (node (node (lf 14641550885) (lf 7895338547451928) (lf 14641550885) (lf 14641550885)) (node (lf 104011) (lf 8315213211259918) (lf 104011) (lf 104011)) (lf 17074789935) (lf 39880216)))) (node (node (node (node (lf 75403) (lf 52465731) (lf 75403) (lf 75403)) (node (lf 6589009423) (lf 6556821374921758) (lf 6589009423) (lf 6589009423)) (node (lf 53843653) (lf 6274932737073172) (lf 53843653) (lf 53843653)) (lf 28627505)) (node (node (lf 44899979) (lf 14045667956808) (lf 44899979) (lf 44899979)) (node (lf 30702137) (lf 14179329154092) (lf 30702137) (lf 30702137)) (node (lf 45639) (lf 8174891259944998) (lf 45639) (lf 45639)) (lf 13378873891797052)) (node (node (lf 14863981684872) (lf 24473267246) (lf 14863981684872) (lf 14863981684872)) (node (lf 11056284680610842) (lf 8951424037201978) (lf 11056284680610842) (lf 11056284680610842)) (node (lf 49759) (lf 8601228507404338) (lf 49759) (lf 49759)) (lf 197927)) (node (node (lf 14103628297) (lf 7470652178059288) (lf 14103628297) (lf 14103628297)) (node (lf 28642218693) (lf 34393335356) (lf 28642218693) (lf 28642218693)) (lf 8671741968485542) (lf 218459))) (node (node (node (lf 76421) (lf 66649155) (lf 76421) (lf 76421)) (node (lf 62743215) (lf 7472302250819614) (lf 62743215) (lf 62743215)) (node (lf 32132931275) (lf 9023986704902164) (lf 32132931275) (lf 32132931275)) (lf 62069)) (node (node (lf 27824823947) (lf 22588444696) (lf 27824823947) (lf 27824823947)) (node (lf 10911011033336854) (lf 8949635720180782) (lf 10911011033336854) (lf 10911011033336854)) (node (lf 102039) (lf 8597241703982122) (lf 102039) (lf 102039)) (lf 131713)) (node (node (lf 57750676) (lf 30112530486) (lf 57750676) (lf 57750676)) (node (lf 50689711) (lf 7895894745720904) (lf 50689711) (lf 50689711)) (node (lf 118501) (lf 8601366751665208) (lf 118501) (lf 118501)) (lf 219445)) (node (node (lf 23800924809) (lf 7893276963134488) (lf 23800924809) (lf 23800924809)) (node (lf 54365831) (lf 6485350165793800) (lf 54365831) (lf 54365831)) (lf 29153899) (lf 216433))) (node (node (node (lf 43851399) (lf 13424771230766) (lf 43851399) (lf 43851399)) (node (lf 17064495) (lf 8948810281147432) (lf 17064495) (lf 17064495)) (node (lf 13040392777) (lf 7330466055086116) (lf 13040392777) (lf 13040392777)) (lf 31247927)) (node (node (lf 40184467) (lf 24469072926) (lf 40184467) (lf 40184467)) (node (lf 17068599) (lf 15416548180014) (lf 17068599) (lf 17068599)) (node (lf 56994457) (lf 8601227433662506) (lf 56994457) (lf 56994457)) (lf 33878625)) (node (node (lf 5263725831013024772) (lf 50393152) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 66940591) (lf 14523474927652) (lf 66940591) (lf 66940591)) (node (lf 117349) (lf 17624968783932) (lf 117349) (lf 117349)) (lf 220481)) (node (node (lf 5372024291182003210) (lf 12802255254552) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 31325523593) (lf 16236078462984) (lf 31325523593) (lf 31325523593)) (lf 55853) (lf 217469))) (node (node (node (lf 27022135941) (lf 14594750326842) (lf 27022135941) (lf 27022135941)) (node (lf 16655125669538) (lf 7895340694935592) (lf 16655125669538) (lf 16655125669538)) (node (lf 124627) (lf 8597653215539236) (lf 124627) (lf 124627)) (lf 65147)) (node (node (lf 48049811) (lf 27692932136) (lf 48049811) (lf 48049811)) (node (lf 16257413673) (lf 14180671331382) (lf 16257413673) (lf 16257413673)) (node (lf 128715) (lf 8600953361059888) (lf 128715) (lf 128715)) (lf 208137)) (node (node (lf 8104935117636742) (lf 30120394836) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 67470001) (lf 16246161070122) (lf 67470001) (lf 67470001)) (lf 64342725) (lf 218445)) (node (node (lf 14645748269) (lf 14588961663000) (lf 14645748269) (lf 14645748269)) (node (lf 54368971) (lf 8175437794537486) (lf 54368971) (lf 54368971)) (lf 17486886587566) (lf 51199006))))) (node (node (node (node (node (lf 5639) (lf 47737891) (lf 5639) (lf 5639)) (node (lf 45438629) (lf 6766965536346142) (lf 45438629) (lf 45438629)) (node (lf 8247326714725514) (lf 8600948797657102) (lf 8247326714725514) (lf 8247326714725514)) (lf 29153897)) (node (node (lf 13766483841670) (lf 13769707917376) (lf 13766483841670) (lf 13766483841670)) (node (lf 14968357) (lf 6556823253969964) (lf 14968357) (lf 14968357)) (node (lf 6128983214411523140) (lf 16789594470436) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 66975467)) (node (node (lf 6564361) (lf 23398997036) (lf 6564361) (lf 6564361)) (node (lf 24878338713) (lf 17479207809078) (lf 24878338713) (lf 24878338713)) (node (lf 25475661) (lf 8175442626375730) (lf 25475661) (lf 25475661)) (lf 213273)) (node (node (lf 5513169417) (lf 66649208) (lf 5513169417) (lf 5513169417)) (node (lf 38467) (lf 16246162642992) (lf 38467) (lf 38467)) (lf 27577895) (lf 212309))) (node (node (node (lf 6836920372497540) (lf 54101582) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 14910510607) (lf 7893827524258846) (lf 14910510607) (lf 14910510607)) (node (lf 58038981) (lf 8315763772384276) (lf 58038981) (lf 58038981)) (lf 12956659814027312)) (node (node (lf 105099) (lf 14595952257100) (lf 105099) (lf 105099)) (node (lf 30702117) (lf 7260510969424942) (lf 30702117) (lf 30702117)) (node (lf 60951) (lf 17614499772454) (lf 60951) (lf 60951)) (lf 6886012574028586078)) (node (node (lf 79387) (lf 27694505006) (lf 79387) (lf 79387)) (node (lf 65894059) (lf 7472856570040384) (lf 65894059) (lf 65894059)) (node (lf 114383) (lf 16792278825016) (lf 114383) (lf 114383)) (lf 197931)) (node (node (lf 23800925861) (lf 6556133374842904) (lf 23800925861) (lf 23800925861)) (node (lf 7473132551373956) (lf 16799283079276) (lf 7473132551373956) (lf 7473132551373956)) (lf 27562537) (lf 218465))) (node (node (node (lf 51726981) (lf 20432569880) (lf 51726981) (lf 51726981)) (node (lf 62742187) (lf 8950595645378590) (lf 62742187) (lf 62742187)) (node (lf 8389164252632262) (lf 6485628801799204) (lf 8389164252632262) (lf 8389164252632262)) (lf 64349396)) (node (node (lf 14177456166022) (lf 25809682456) (lf 14177456166022) (lf 14177456166022)) (node (lf 48590503) (lf 13767280726062) (lf 48590503) (lf 48590503)) (node (lf 23374409) (lf 9019866489057322) (lf 23374409) (lf 23374409)) (lf 33881721)) (node (node (lf 17055257) (lf 27429214266) (lf 17055257) (lf 17055257)) (node (lf 66945719) (lf 8952251086848076) (lf 66945719) (lf 66945719)) (node (lf 120551) (lf 16245742149692) (lf 120551) (lf 120551)) (lf 220471)) (node (node (lf 31321318057) (lf 7190139271932952) (lf 31321318057) (lf 31321318057)) (node (lf 14112034313) (lf 8315212405953544) (lf 14112034313) (lf 14112034313)) (lf 62773995) (lf 214393))) (node (node (node (lf 70153) (lf 13426115510326) (lf 70153) (lf 70153)) (node (lf 23802501801) (lf 8949360036965416) (lf 23802501801) (lf 23802501801)) (node (lf 30253883085) (lf 9019315927932964) (lf 30253883085) (lf 30253883085)) (lf 17345866345)) (node (node (lf 55913093) (lf 28495620126) (lf 55913093) (lf 55913093)) (node (lf 8739122713) (lf 7471893155181622) (lf 8739122713) (lf 8739122713)) (node (lf 47699) (lf 12668021796912) (lf 47699) (lf 47699)) (lf 67501280)) (node (node (lf 15691169481860) (lf 30117249096) (lf 15691169481860) (lf 15691169481860)) (node (lf 17480565746846) (lf 16247770109988) (lf 17480565746846) (lf 17480565746846)) (node (lf 28625445) (lf 9023448223373416) (lf 28625445) (lf 28625445)) (lf 206149)) (node (node (lf 8245948021818506) (lf 13214572118040) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 29180138121) (lf 9023435338471432) (lf 29180138121) (lf 29180138121)) (lf 31871047852) (lf 213375)))) (node (node (node (node (lf 75397) (lf 48842298) (lf 75397) (lf 75397)) (node (lf 62218925) (lf 11566109970462) (lf 62218925) (lf 62218925)) (node (lf 5984586550283113540) (lf 6485214337452052) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 33873513)) (node (node (lf 11286027) (lf 14594341644352) (lf 11286027) (lf 11286027)) (node (lf 16016917) (lf 8949360573836332) (lf 16016917) (lf 16016917)) (node (lf 32940337813) (lf 8600951750447140) (lf 32940337813) (lf 32940337813)) (lf 17488499299514)) (node (node (lf 5047131659050690568) (lf 26888671276) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 24878076056) (lf 7472855764734010) (lf 24878076056) (lf 24878076056)) (node (lf 47693) (lf 9019867562799154) (lf 47693) (lf 47693)) (lf 217375)) (node (node (lf 14105727527) (lf 7892177451498520) (lf 14105727527) (lf 14105727527)) (node (lf 100933) (lf 15971286831160) (lf 100933) (lf 100933)) (lf 62771943) (lf 221525))) (node (node (node (lf 9710085) (lf 58803808) (lf 9710085) (lf 9710085)) (node (lf 46489259) (lf 7049677465744414) (lf 46489259) (lf 46489259)) (node (lf 106063) (lf 8316176089247764) (lf 106063) (lf 106063)) (lf 64875251)) (node (node (lf 27425576068) (lf 15421668114516) (lf 27425576068) (lf 27425576068)) (node (lf 10844766130430996) (lf 8949360842271790) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 111303) (lf 7330466860392490) (lf 111303) (lf 111303)) (lf 13449173917031518)) (node (node (lf 79499) (lf 34136980526) (lf 79499) (lf 79499)) (node (lf 16021037) (lf 14044574554176) (lf 16021037) (lf 16021037)) (node (lf 6345578553394901072) (lf 8599305167347768) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 216365)) (node (node (lf 24876765863) (lf 11840182573080) (lf 24876765863) (lf 24876765863)) (node (lf 101959) (lf 5851894024521736) (lf 101959) (lf 101959)) (lf 31333140680) (lf 199017))) (node (node (node (lf 10231303) (lf 11841668929566) (lf 10231303) (lf 10231303)) (node (lf 32123997839) (lf 8950870523287582) (lf 32123997839) (lf 32123997839)) (node (lf 8389164117101710) (lf 8315216164049956) (lf 8389164117101710) (lf 8389164117101710)) (lf 126583)) (node (node (lf 75283) (lf 28494047256) (lf 75283) (lf 75283)) (node (lf 48064167) (lf 14042158635054) (lf 48064167) (lf 48064167)) (node (lf 31769177) (lf 16378081343530) (lf 31769177) (lf 31769177)) (lf 17347428929)) (node (node (lf 18979) (lf 48820282) (lf 18979) (lf 18979)) (node (lf 49114799) (lf 17484844953696) (lf 49114799) (lf 49114799)) (node (lf 124651) (lf 16386402865212) (lf 124651) (lf 124651)) (lf 217403)) (node (node (lf 8175442375036068) (lf 12527377345560) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 5912387943877872708) (lf 8597099701624840) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 65920747) (lf 221561))) (node (node (node (lf 4758337233296296964) (lf 15419383005238) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 23802239144) (lf 7190828614189096) (lf 23802239144) (lf 23802239144)) (node (lf 30119664844) (lf 8386134664569892) (lf 30119664844) (lf 30119664844)) (lf 6777925770117435480)) (node (node (lf 14430743) (lf 23129511976) (lf 14430743) (lf 14430743)) (node (lf 16255315481) (lf 7894517940256822) (lf 16255315481) (lf 16255315481)) (node (lf 63059) (lf 14317294483504) (lf 63059) (lf 63059)) (lf 201987)) (node (node (lf 5299825134215644166) (lf 28507678796) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17070649) (lf 15348110221354) (lf 17070649) (lf 17070649)) (node (lf 62247653) (lf 9023586199198828) (lf 62247653) (lf 62247653)) (lf 214345)) (node (node (lf 8200149547) (lf 13764327936024) (lf 8200149547) (lf 8200149547)) (node (lf 7614145052117128) (lf 8314800894396430) (lf 7614145052117128) (lf 7614145052117128)) (lf 33349199) (lf 221567)))) (node (node (node (node (lf 75399) (lf 50366016) (lf 75399) (lf 75399)) (node (lf 6589011495) (lf 11840987879454) (lf 6589011495) (lf 6589011495)) (node (lf 11688645605233732) (lf 6274520420209684) (lf 11688645605233732) (lf 11688645605233732)) (lf 29139505)) (node (node (lf 87691) (lf 25812594752) (lf 87691) (lf 87691)) (node (lf 30696981) (lf 8949635451745324) (lf 30696981) (lf 30696981)) (node (lf 8600134121530516) (lf 11704606938150) (lf 8600134121530516) (lf 8600134121530516)) (lf 30726717)) (node (node (lf 24870464137) (lf 30109909036) (lf 24870464137) (lf 24870464137)) (node (lf 8202774059) (lf 7895343110854714) (lf 8202774059) (lf 8202774059)) (node (lf 58043085) (lf 17616110385202) (lf 58043085) (lf 58043085)) (lf 202021)) (node (node (lf 14105727525) (lf 6415121007530008) (lf 14105727525) (lf 14105727525)) (node (lf 5840188786643076100) (lf 31730751548) (lf 5840188786643076100) (lf 5840188786643076100)) (lf 62770855) (lf 210267))) (node (node (node (lf 39129733) (lf 61507) (lf 39129733) (lf 39129733)) (node (lf 23802498703) (lf 12803060560926) (lf 23802498703) (lf 23802498703)) (node (lf 6020685853485732878) (lf 17612083853332) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 125557)) (node (node (lf 10615537167) (lf 30115950688) (lf 10615537167) (lf 10615537167)) (node (lf 7664848407) (lf 7471892081439790) (lf 7664848407) (lf 7664848407)) (node (lf 126675) (lf 8597104265027626) (lf 126675) (lf 126675)) (lf 67501807)) (node (node (lf 49102491) (lf 27428165686) (lf 49102491) (lf 49102491)) (node (lf 17070637) (lf 15418964099136) (lf 17070637) (lf 17070637)) (node (lf 17622443342032) (lf 8390123078604856) (lf 17622443342032) (lf 17622443342032)) (lf 211253)) (node (node (lf 31321313959) (lf 7189589516114968) (lf 31321313959) (lf 31321313959)) (node (lf 60658375) (lf 8174062599686152) (lf 60658375) (lf 60658375)) (lf 31333126312) (lf 197999))) (node (node (node (lf 39654023) (lf 15419376713758) (lf 39654023) (lf 39654023)) (node (lf 8737021485) (lf 15414400696350) (lf 8737021485) (lf 8737021485)) (node (lf 13040393801) (lf 6274934884556836) (lf 13040393801) (lf 13040393801)) (lf 31780407)) (node (node (lf 22293011) (lf 22590017566) (lf 22293011) (lf 22293011)) (node (lf 64843431) (lf 7895891256059950) (lf 64843431) (lf 64843431)) (node (lf 31765017) (lf 8319477576945706) (lf 31765017) (lf 31765017)) (lf 66145)) (node (node (lf 85667) (lf 27699223616) (lf 85667) (lf 85667)) (node (lf 66942639) (lf 16787447004692) (lf 66942639) (lf 66942639)) (node (lf 124579) (lf 16799258171452) (lf 124579) (lf 124579)) (lf 211265)) (node (node (lf 7931189803) (lf 7260782894543896) (lf 7931189803) (lf 7931189803)) (node (lf 27030030985) (lf 8386543223336968) (lf 27030030985) (lf 27030030985)) (lf 121453) (lf 212349))) (node (node (node (lf 27017941639) (lf 13426116558906) (lf 27017941639) (lf 27017941639)) (node (lf 15494707) (lf 13766475419688) (lf 15494707) (lf 15494707)) (node (lf 42563) (lf 8175440747327524) (lf 42563) (lf 42563)) (lf 6777925770114281528)) (node (node (lf 40185479) (lf 25813876776) (lf 40185479) (lf 40185479)) (node (lf 31748649) (lf 7473130105772086) (lf 31748649) (lf 31748649)) (node (lf 113363) (lf 16791205083184) (lf 113363) (lf 113363)) (lf 198921)) (node (node (lf 6415535501558918) (lf 28508203086) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 11267803901358128) (lf 29975148586) (lf 11267803901358128) (lf 11267803901358128)) (lf 64346853) (lf 212301)) (node (node (lf 14645746219) (lf 14039205845016) (lf 14645746219) (lf 14645746219)) (node (lf 20748875) (lf 12113702576142) (lf 20748875) (lf 20748875)) (lf 6597710727469374510) (lf 51195928)))) (node (node (node (node (lf 83595) (lf 52528712) (lf 83595) (lf 83595)) (node (lf 14911036967) (lf 6767927609027614) (lf 14911036967) (lf 14911036967)) (node (lf 62233291) (lf 6486038971179028) (lf 62233291) (lf 62233291)) (lf 28615217)) (node (node (lf 53288587) (lf 14595423774792) (lf 53288587) (lf 53288587)) (node (lf 14961173) (lf 14591646017580) (lf 14961173) (lf 14961173)) (node (lf 61017) (lf 8315628749348902) (lf 61017) (lf 61017)) (lf 13378873889699900)) (node (node (lf 14868143221908) (lf 25010140206) (lf 14868143221908) (lf 14868143221908)) (node (lf 11056284680606746) (lf 15418158792762) (lf 11056284680606746) (lf 11056284680606746)) (node (lf 48719) (lf 9023990731434034) (lf 48719) (lf 48719)) (lf 200999)) (node (node (lf 7663276553) (lf 7892864646271000) (lf 7663276553) (lf 7663276553)) (node (lf 30791799493) (lf 34415116348) (lf 30791799493) (lf 30791799493)) (lf 119401) (lf 207763))) (node (node (node (lf 84613) (lf 66684542) (lf 84613) (lf 84613)) (node (lf 32124526223) (lf 13215377424414) (lf 32124526223) (lf 32124526223)) (node (lf 28105873039) (lf 6203878945082404) (lf 28105873039) (lf 28105873039)) (lf 31779413)) (node (node (lf 23529856647) (lf 23125317656) (lf 23529856647) (lf 23529856647)) (node (lf 10915271776429078) (lf 7190829419495470) (lf 10915271776429078) (lf 10915271776429078)) (node (lf 126615) (lf 12667216490538) (lf 126615) (lf 126615)) (lf 33881721)) (node (node (lf 81439) (lf 47771702) (lf 81439) (lf 81439)) (node (lf 50689695) (lf 8951425916250184) (lf 50689695) (lf 50689695)) (node (lf 120549) (lf 9023991536740408) (lf 120549) (lf 120549)) (lf 220469)) (node (node (lf 31319216805) (lf 11977621527576) (lf 31319216805) (lf 31319216805)) (node (lf 8106588688450694) (lf 11425702497288) (lf 8106588688450694) (lf 8106588688450694)) (lf 28628555) (lf 218023))) (node (node (node (lf 52240007) (lf 13426113413166) (lf 52240007) (lf 52240007)) (node (lf 12868137) (lf 6767928951204904) (lf 12868137) (lf 12868137)) (node (lf 21273161) (lf 8174890991509540) (lf 21273161) (lf 21273161)) (lf 66973415)) (node (node (lf 55913107) (lf 25005945886) (lf 55913107) (lf 55913107)) (node (lf 14970409) (lf 8952247060316206) (lf 14970409) (lf 14970409)) (node (lf 59093705) (lf 9023439901874218) (lf 59093705) (lf 59093705)) (lf 33878593)) (node (node (lf 11842341913732) (lf 34141699136) (lf 11842341913732) (lf 11842341913732)) (node (lf 66940575) (lf 15348108648484) (lf 66940575) (lf 66940575)) (node (lf 30724709) (lf 8600956045414468) (lf 30724709) (lf 30724709)) (lf 222127)) (node (node (lf 25144679083) (lf 8949632767390744) (lf 25144679083) (lf 25144679083)) (node (lf 31327621829) (lf 16785836374024) (lf 31327621829) (lf 31327621829)) (lf 28613165) (lf 219517))) (node (node (node (lf 27022144137) (lf 15418170064954) (lf 27022144137) (lf 27022144137)) (node (lf 16654588003474) (lf 7895890450753576) (lf 16654588003474) (lf 16654588003474)) (node (lf 108179) (lf 14315683870756) (lf 108179) (lf 108179)) (lf 63091)) (node (node (lf 41758343) (lf 28498241576) (lf 41758343) (lf 41758343)) (node (lf 16257413657) (lf 7895892329801782) (lf 16257413657) (lf 16257413657)) (node (lf 128667) (lf 8390122004863024) (lf 128667) (lf 128667)) (lf 200975)) (node (node (lf 8104935922943110) (lf 55636052) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 34544644785) (lf 16795916888106) (lf 34544644785) (lf 34544644785)) (lf 64342693) (lf 210255)) (node (node (lf 14645746213) (lf 8951419473799192) (lf 14645746213) (lf 14645746213)) (node (lf 61709003) (lf 15962004813838) (lf 61709003) (lf 61709003)) (lf 16455422287022) (lf 44123688))))) (node (node (node (node (node (lf 4650039322884967428) (lf 47793718) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 62216875) (lf 7048440515153950) (lf 62216875) (lf 62216875)) (node (lf 105037) (lf 8390117441460238) (lf 105037) (lf 105037)) (lf 33873517)) (node (node (lf 13766483841668) (lf 13770118172736) (lf 13766483841668) (lf 13766483841668)) (node (lf 14968341) (lf 7190141956287532) (lf 14968341) (lf 14968341)) (node (lf 6128138514200037396) (lf 17614231336996) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 66975419)) (node (node (lf 14955029) (lf 24472742956) (lf 14955029) (lf 14955029)) (node (lf 25952604825) (lf 7190831030108218) (lf 25952604825) (lf 25952604825)) (node (lf 49757) (lf 8316180115779634) (lf 49757) (lf 49757)) (lf 218393)) (node (node (lf 14103629349) (lf 6414433812757528) (lf 14103629349) (lf 14103629349)) (node (lf 101059) (lf 16247773255728) (lf 101059) (lf 101059)) (lf 29150759) (lf 214357))) (node (node (node (lf 5509637) (lf 55658068) (lf 5509637) (lf 5509637)) (node (lf 14910508559) (lf 12528182651934) (lf 14910508559) (lf 14910508559)) (node (lf 62233285) (lf 8597238751192084) (lf 62233285) (lf 62233285)) (lf 12956659814015024)) (node (node (lf 88709) (lf 14595960645708) (lf 88709) (lf 88709)) (node (lf 30702101) (lf 7471617203530798) (lf 30702101) (lf 30702101)) (node (lf 6165082517612825622) (lf 9023989120821286) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 13449243308649566)) (node (node (lf 15482395) (lf 28499814446) (lf 15482395) (lf 15482395)) (node (lf 17205014647962) (lf 13769696645184) (lf 17205014647962) (lf 17205014647962)) (node (lf 130783) (lf 17616915691576) (lf 130783) (lf 130783)) (lf 199979)) (node (node (lf 24874667685) (lf 7189452077160472) (lf 24874667685) (lf 24874667685)) (node (lf 8036082504795268) (lf 17624990548084) (lf 8036082504795268) (lf 8036082504795268)) (lf 6489412817325690920) (lf 220075))) (node (node (node (lf 69127) (lf 21917397016) (lf 69127) (lf 69127)) (node (lf 32123999887) (lf 7473126884546590) (lf 32123999887) (lf 32123999887)) (node (lf 7825252091006094) (lf 11704338502692) (lf 7825252091006094) (lf 7825252091006094)) (lf 32946899156)) (node (node (lf 14179603649670) (lf 26883428376) (lf 14179603649670) (lf 14179603649670)) (node (lf 64844471) (lf 8950597792862254) (lf 64844471) (lf 64844471)) (node (lf 31765077) (lf 14316489177130) (lf 31765077) (lf 31765077)) (lf 17347441249)) (node (node (lf 25443865) (lf 27697650746) (lf 25443865) (lf 25443865)) (node (lf 50683551) (lf 8951426721556558) (lf 50683551) (lf 50683551)) (node (lf 124647) (lf 16383181627452) (lf 124647) (lf 124647)) (lf 210235)) (node (node (lf 31319216777) (lf 7260508016634904) (lf 31319216777) (lf 31319216777)) (node (lf 14114132549) (lf 12112897269768) (lf 14114132549) (lf 14114132549)) (lf 65919723) (lf 215971))) (node (node (node (lf 9808654857) (lf 14043243649078) (lf 9808654857) (lf 9808654857)) (node (lf 25950510765) (lf 7471891276133416) (lf 25950510765) (lf 25950510765)) (node (lf 30253883081) (lf 6486178557617188) (lf 30253883081) (lf 30253883081)) (lf 17345866297)) (node (node (lf 14588969297028) (lf 30106239006) (lf 14588969297028) (lf 14588969297028)) (node (lf 16257413687) (lf 7894105623393334) (lf 16257413687) (lf 16257413687)) (node (lf 47691) (lf 8175442357940272) (lf 47691) (lf 47691)) (lf 67501248)) (node (node (lf 85543) (lf 52490312) (lf 85543) (lf 85543)) (node (lf 17480565742750) (lf 16795915315236) (lf 17480565742750) (lf 17480565742750)) (node (lf 30722629) (lf 8601373194116200) (lf 30722629) (lf 30722629)) (lf 209221)) (node (node (lf 8245948290253962) (lf 7191376222523416) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 31327621769) (lf 9023985094289416) (lf 31327621769) (lf 31327621769)) (lf 31869474988) (lf 215423)))) (node (node (node (node (lf 83589) (lf 48793146) (lf 83589) (lf 83589)) (node (lf 62216869) (lf 7189452882466846) (lf 62216869) (lf 62216869)) (node (lf 11687544482993220) (lf 11289874155540) (lf 11687544482993220) (lf 11687544482993220)) (lf 29151825)) (node (node (lf 19682827) (lf 14594751899712) (lf 19682827) (lf 19682827)) (node (lf 30702131) (lf 7190416834196524) (lf 30702131) (lf 30702131)) (node (lf 32939281045) (lf 8601226628356132) (lf 32939281045) (lf 32939281045)) (lf 33876589)) (node (node (lf 20574972553) (lf 27425544236) (lf 20574972553) (lf 20574972553)) (node (lf 13219017609368) (lf 7895068232945722) (lf 13219017609368) (lf 13219017609368)) (node (lf 59095765) (lf 16241715607602) (lf 59095765) (lf 59095765)) (lf 218399)) (node (node (lf 7661178377) (lf 10878109891608) (lf 7661178377) (lf 7661178377)) (node (lf 11428729413) (lf 16246164740152) (lf 11428729413) (lf 11428729413)) (lf 64869095) (lf 210263))) (node (node (node (lf 18098693) (lf 58769475) (lf 18098693) (lf 18098693)) (node (lf 23802500751) (lf 7190414955148318) (lf 23802500751) (lf 23802500751)) (node (lf 14919441935) (lf 8597651068055572) (lf 14919441935) (lf 14919441935)) (lf 65923827)) (node (node (lf 73231) (lf 28505337940) (lf 73231) (lf 73231)) (node (lf 10844766130423828) (lf 7049679613228078) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 126681) (lf 8174891796815914) (lf 126681) (lf 126681)) (lf 34560931575)) (node (node (lf 95899) (lf 25012237366) (lf 95899) (lf 95899)) (node (lf 31291) (lf 14182013508672) (lf 31291) (lf 31291)) (node (lf 9022690991124688) (lf 8319479455993912) (lf 9022690991124688) (lf 9022690991124688)) (lf 216367)) (node (node (lf 23800925833) (lf 8948670694709272) (lf 23800925833) (lf 23800925833)) (node (lf 20746823) (lf 5992631513925640) (lf 20746823) (lf 20746823)) (lf 31333140648) (lf 201065))) (node (node (node (lf 18619911) (lf 13765814292510) (lf 18619911) (lf 18619911)) (node (lf 62742159) (lf 7895889108576286) (lf 62742159) (lf 62742159)) (node (lf 107089) (lf 8385584908751908) (lf 107089) (lf 107089)) (lf 31780467)) (node (node (lf 47000211) (lf 30104666136) (lf 47000211) (lf 47000211)) (node (lf 48064151) (lf 8950872670771246) (lf 48064151) (lf 48064151)) (node (lf 25473561) (lf 16790399776810) (lf 25473561) (lf 25473561)) (lf 66169)) (node (node (lf 20003) (lf 34140126266) (lf 20003) (lf 20003)) (node (lf 49114783) (lf 14522662278152) (lf 49114783) (lf 49114783)) (node (lf 120515) (lf 16798721298492) (lf 120515) (lf 120515)) (lf 219451)) (node (node (lf 8175441434724488) (lf 8949357889481752) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 5912387943877872648) (lf 12250336224264) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 62772907) (lf 199555))) (node (node (node (lf 9293627408781830) (lf 24470417462) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 25816292524) (lf 13216719601704) (lf 25816292524) (lf 25816292524)) (node (lf 30119664840) (lf 8597240898675748) (lf 30119664840) (lf 30119664840)) (lf 6777925770117435448)) (node (node (lf 14433815) (lf 23397948456) (lf 14433815) (lf 14433815)) (node (lf 17068585) (lf 7472855227863094) (lf 17068585) (lf 17068585)) (node (lf 63051) (lf 15966568216624) (lf 63051) (lf 63051)) (lf 203659)) (node (node (lf 5299825683971458054) (lf 30118297676) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17070641) (lf 14523744937002) (lf 17070641) (lf 17070641)) (node (lf 64344805) (lf 9023998516062316) (lf 64344805) (lf 64344805)) (lf 216393)) (node (node (lf 14642600491) (lf 8950594840072216) (lf 14642600491) (lf 14642600491)) (node (lf 8177644761352328) (lf 11426507803662) (lf 8177644761352328) (lf 8177644761352328)) (lf 33349167) (lf 83523)))) (node (node (node (node (lf 83591) (lf 51216448) (lf 83591) (lf 83591)) (node (lf 6589011471) (lf 8948671500015646) (lf 6589011471) (lf 6589011471)) (node (lf 11688645606021700) (lf 6485626654315540) (lf 11688645606021700) (lf 11688645606021700)) (lf 33872489)) (node (node (lf 104075) (lf 26222850112) (lf 104075) (lf 104075)) (node (lf 16020005) (lf 14041890199596) (lf 16020005) (lf 16020005)) (node (lf 8600133718083732) (lf 8315216432485414) (lf 8600133718083732) (lf 8600133718083732)) (lf 13378873891805276)) (node (node (lf 29173822089) (lf 45150252) (lf 29173822089) (lf 29173822089)) (node (lf 11052023936472090) (lf 14043769247802) (lf 11052023936472090) (lf 11052023936472090)) (node (lf 113365) (lf 8600953629495346) (lf 113365) (lf 113365)) (lf 207141)) (node (node (lf 7661177353) (lf 6766964731039768) (lf 7661177353) (lf 7661177353)) (node (lf 5840189336398889988) (lf 31733897276) (lf 5840189336398889988) (lf 5840189336398889988)) (lf 64868007) (lf 212315))) (node (node (node (lf 43324037) (lf 99960) (lf 43324037) (lf 43324037)) (node (lf 32124526247) (lf 7050089782607902) (lf 32124526247) (lf 32124526247)) (node (lf 6020685853485730830) (lf 8601224480872468) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 30729813)) (node (node (lf 9502945590383622) (lf 17484863044704) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 15986880039) (lf 7894104549651502) (lf 15986880039) (lf 15986880039)) (node (lf 108183) (lf 9019316733239338) (lf 108183) (lf 108183)) (lf 66975471)) (node (node (lf 79509) (lf 27696602166) (lf 79509) (lf 79509)) (node (lf 31277) (lf 8952249476235328) (lf 31277) (lf 31277)) (node (lf 54887) (lf 8601229312710712) (lf 54887) (lf 54887)) (lf 212277)) (node (node (lf 31317118601) (lf 7259958260816920) (lf 31317118601) (lf 31317118601)) (node (lf 52792967) (lf 8314800089090056) (lf 52792967) (lf 52792967)) (lf 31332602024) (lf 211313))) (node (node (node (lf 43848327) (lf 21918969886) (lf 43848327) (lf 43848327)) (node (lf 12869165) (lf 8952244912832542) (lf 12869165) (lf 12869165)) (node (lf 21274185) (lf 6486041118662692) (lf 21274185) (lf 21274185)) (lf 31254071)) (node (node (lf 22295061) (lf 23126890526) (lf 22295061) (lf 22295061)) (node (lf 8668024526163094) (lf 14591914453038) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 59093717) (lf 8600952555753514) (lf 59093717) (lf 59093717)) (lf 66113)) (node (node (lf 87715) (lf 28504533056) (lf 87715) (lf 87715)) (node (lf 66942623) (lf 14522669618212) (lf 66942623) (lf 66942623)) (node (lf 100003) (lf 17623895038012) (lf 100003) (lf 100003)) (lf 213313)) (node (node (lf 5372024291182269986) (lf 7471889128649752) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 31327621831) (lf 9019861925654536) (lf 31327621831) (lf 31327621831)) (lf 55915) (lf 213919))) (node (node (node (lf 22722974341) (lf 13770116599866) (lf 22722974341) (lf 22722974341)) (node (lf 32664022707) (lf 8950596987555880) (lf 32664022707) (lf 32664022707)) (node (lf 109267) (lf 8316178236731428) (lf 109267) (lf 109267)) (lf 6777925769845846072)) (node (node (lf 48050839) (lf 26887622696) (lf 48050839) (lf 48050839)) (node (lf 31748633) (lf 7895342573983798) (lf 31748633) (lf 31748633)) (node (lf 128723) (lf 17615841949744) (lf 128723) (lf 128723)) (lf 200969)) (node (node (lf 8104935923207842) (lf 30118821966) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 50688689) (lf 14526160865322) (lf 50688689) (lf 50688689)) (lf 62245573) (lf 215373)) (node (node (lf 8200149541) (lf 14176644799512) (lf 8200149541) (lf 8200149541)) (node (lf 20223499) (lf 8315625528123406) (lf 20223499) (lf 20223499)) (lf 34288291535) (lf 42810398)))) (node (node (node (node (lf 99979) (lf 53516355) (lf 99979) (lf 99979)) (node (lf 14911036943) (lf 7049402587835422) (lf 14911036943) (lf 14911036943)) (node (lf 54893253) (lf 8597101312237588) (lf 54893253) (lf 54893253)) (lf 33870385)) (node (node (lf 44906123) (lf 15420057501768) (lf 44906123) (lf 44906123)) (node (lf 30700069) (lf 17477865631788) (lf 30700069) (lf 30700069)) (node (lf 45591) (lf 12666679619622) (lf 45591) (lf 45591)) (lf 13378460767533116)) (node (node (lf 7612489329617032) (lf 25815449646) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 49112747) (lf 8952248670928954) (lf 49112747) (lf 49112747)) (node (lf 65119) (lf 15967641958456) (lf 65119) (lf 65119)) (lf 202023)) (node (node (lf 14107828777) (lf 11565304664088) (lf 14107828777) (lf 14107828777)) (node (lf 28641168005) (lf 34393341500) (lf 28641168005) (lf 28641168005)) (lf 31773287) (lf 211297))) (node (node (node (lf 100997) (lf 11222520970264) (lf 100997) (lf 100997)) (node (lf 45962919) (lf 7191377027829790) (lf 45962919) (lf 45962919)) (node (lf 32132931215) (lf 11429460593700) (lf 32132931215) (lf 32132931215)) (lf 59989)) (node (node (lf 27824823943) (lf 23393754136) (lf 27824823943) (lf 27824823943)) (node (lf 10915271776422934) (lf 7472304398303278) (lf 10915271776422934) (lf 10915271776422934)) (node (lf 8670640303869078) (lf 8175441552633898) (lf 8670640303869078) (lf 8670640303869078)) (lf 66175)) (node (node (lf 10069194215795726) (lf 34139077686) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 66945723) (lf 8952250549977160) (lf 66945723) (lf 66945723)) (node (lf 124645) (lf 16244131530812) (lf 124645) (lf 124645)) (lf 210231)) (node (node (lf 31321313957) (lf 8948808133663768) (lf 31321313957) (lf 31321313957)) (node (lf 102985) (lf 8174200038640648) (lf 102985) (lf 102985)) (lf 28628523) (lf 203659))) (node (node (node (lf 43855495) (lf 14591925725230) (lf 43855495) (lf 43855495)) (node (lf 17064493) (lf 7471616398224424) (lf 17064493) (lf 17064493)) (node (lf 25469517) (lf 8315628480913444) (lf 25469517) (lf 25469517)) (lf 66973367)) (node (node (lf 40184453) (lf 25811255326) (lf 40184453) (lf 40184453)) (node (lf 14970393) (lf 17478134067246) (lf 14970393) (lf 14970393)) (node (lf 59093657) (lf 9023989657692202) (lf 59093657) (lf 59093657)) (lf 17345856065)) (node (node (lf 15691170269858) (lf 27432884296) (lf 15691170269858) (lf 15691170269858)) (node (lf 66936479) (lf 28362962980) (lf 66936479) (lf 66936479)) (node (lf 27576901) (lf 8601230923323460) (lf 27576901) (lf 27576901)) (lf 198981)) (node (node (lf 6556273527833738) (lf 7050088977301528) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 28104297097) (lf 17610473240584) (lf 28104297097) (lf 28104297097)) (lf 31871060172) (lf 221565))) (node (node (node (lf 11565309168772) (lf 15419384053818) (lf 11565309168772) (lf 11565309168772)) (node (lf 16655124874386) (lf 14591109146664) (lf 16655124874386) (lf 16655124874386)) (node (lf 109141) (lf 15964957603876) (lf 109141) (lf 109141)) (lf 63035)) (node (node (lf 48053911) (lf 30108860456) (lf 48053911) (lf 48053911)) (node (lf 16255308313) (lf 8951423500331062) (lf 16255308313) (lf 16255308313)) (node (lf 8811378329097370) (lf 8601228238968880) (lf 8811378329097370) (lf 8811378329097370)) (lf 203023)) (node (node (lf 86569) (lf 34146942036) (lf 86569) (lf 86569)) (node (lf 34410426544) (lf 14524551819312) (lf 34410426544) (lf 34410426544)) (lf 60132005) (lf 215375)) (node (node (lf 10562741395806762) (lf 15413595389976) (lf 10562741395806762) (lf 10562741395806762)) (node (lf 53843595) (lf 16236883769358) (lf 53843595) (lf 53843595)) (lf 17486886575278) (lf 51204136))))) (node (node (node (node (node (lf 69253) (lf 47744566) (lf 69253) (lf 69253)) (node (lf 46488229) (lf 7189178004557854) (lf 46488229) (lf 46488229)) (node (lf 14649955909) (lf 9023985899595790) (lf 14649955909) (lf 14649955909)) (lf 29153873)) (node (node (lf 11279883) (lf 14044585826368) (lf 11279883) (lf 11279883)) (node (lf 30700083) (lf 7260510700989484) (lf 30700083) (lf 30700083)) (node (lf 6128983214411523092) (lf 8317827504185380) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 65922747)) (node (node (lf 7656974857) (lf 25009615916) (lf 7656974857) (lf 7656974857)) (node (lf 25818393768) (lf 7894518477127738) (lf 25818393768) (lf 25818393768)) (node (lf 24422989) (lf 8386548860481586) (lf 24422989) (lf 24422989)) (lf 220441)) (node (node (lf 7663276583) (lf 6555171302161432) (lf 7663276583) (lf 7663276583)) (node (lf 102083) (lf 16795918460976) (lf 102083) (lf 102083)) (lf 31247911) (lf 217429))) (node (node (node (lf 9703941) (lf 55674452) (lf 9703941) (lf 9703941)) (node (lf 10633245968061454) (lf 8949358694788126) (lf 10633245968061454) (lf 10633245968061454)) (node (lf 62241485) (lf 9019451219403796) (lf 62241485) (lf 62241485)) (lf 12956659544530992)) (node (node (lf 105093) (lf 27431596108) (lf 105093) (lf 105093)) (node (lf 30689813) (lf 7893829671742510) (lf 30689813) (lf 30689813)) (node (lf 111315) (lf 6486041923969066) (lf 111315) (lf 111315)) (lf 13449243308645470)) (node (node (lf 81563) (lf 30110433326) (lf 81563) (lf 81563)) (node (lf 8740173357) (lf 7473131447949376) (lf 8740173357) (lf 8740173357)) (node (lf 114335) (lf 8317005554812984) (lf 114335) (lf 114335)) (lf 203051)) (node (node (lf 22726658697) (lf 7259820821862424) (lf 22726658697) (lf 22726658697)) (node (lf 8036632260609156) (lf 17624993693812) (lf 8036632260609156) (lf 8036632260609156)) (lf 31333388969) (lf 200035))) (node (node (node (lf 3936775) (lf 20432586264) (lf 3936775) (lf 3936775)) (node (lf 45960847) (lf 7895339352758302) (lf 45960847) (lf 45960847)) (node (lf 8389164252632206) (lf 7330053738222628) (lf 8389164252632206) (lf 8389164252632206)) (lf 32946899156)) (node (node (lf 14179607584394) (lf 27420301336) (lf 14179607584394) (lf 14179607584394)) (node (lf 24878337687) (lf 7473129032030254) (lf 24878337687) (lf 24878337687)) (node (lf 23374361) (lf 15965762910250) (lf 23374361) (lf 23374361)) (lf 17347441217)) (node (node (lf 25461279) (lf 28502960186) (lf 25461279) (lf 25461279)) (node (lf 66945711) (lf 15421648453716) (lf 66945711) (lf 66945711)) (node (lf 118467) (lf 17620136927292) (lf 118467) (lf 118467)) (lf 212283)) (node (node (lf 31321313929) (lf 7471614250740760) (lf 31321313929) (lf 31321313929)) (node (lf 10890807817) (lf 8174887233413128) (lf 10890807817) (lf 10890807817)) (lf 62248651) (lf 217465))) (node (node (node (lf 9291426234108932) (lf 14044993460278) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 25950510761) (lf 7894103744345128) (lf 25950510761) (lf 25950510761)) (node (lf 30253882057) (lf 12254094320676) (lf 30253882057) (lf 30253882057)) (lf 16271069753)) (node (node (lf 77335) (lf 41480222) (lf 77335) (lf 77335)) (node (lf 7664849433) (lf 8949636793922614) (lf 7664849433) (lf 7664849433)) (node (lf 63069) (lf 8316179847344176) (lf 63069) (lf 63069)) (lf 34560655552)) (node (node (lf 7394316839) (lf 34143796296) (lf 7394316839) (lf 7394316839)) (node (lf 17479759387806) (lf 14522670142502) (lf 17479759387806) (lf 17479759387806)) (node (lf 30722597) (lf 9023997979191400) (lf 30722597) (lf 30722597)) (lf 209223)) (node (node (lf 88621) (lf 7472851201331224) (lf 88621) (lf 88621)) (node (lf 31329718921) (lf 5992632319232014) (lf 31329718921) (lf 31329718921)) (lf 122479) (lf 217471)))) (node (node (node (node (lf 99973) (lf 51213370) (lf 99973) (lf 99973)) (node (lf 16241464267940) (lf 7259821627168798) (lf 16241464267940) (lf 16241464267940)) (node (lf 11688643994620996) (lf 8596276678510612) (lf 11688643994620996) (lf 11688643994620996)) (lf 29151793)) (node (node (lf 73355) (lf 15418975371328) (lf 73355) (lf 73355)) (node (lf 13388309) (lf 7260785578898476) (lf 13388309) (lf 13388309)) (node (lf 8600134121530564) (lf 9023439096567844) (lf 8600134121530564) (lf 8600134121530564)) (lf 33876541)) (node (node (lf 24870465173) (lf 27693980716) (lf 24870465173) (lf 24870465173)) (node (lf 25818386584) (lf 8950599403475002) (lf 25818386584) (lf 25818386584)) (node (lf 59095757) (lf 16379155085362) (lf 59095757) (lf 59095757)) (lf 198949)) (node (node (lf 14103629321) (lf 8947708622027800) (lf 14103629321) (lf 14103629321)) (node (lf 13578310213) (lf 16792278836792) (lf 13578310213) (lf 13578310213)) (lf 61198023) (lf 214359))) (node (node (node (lf 18106885) (lf 58820192) (lf 18106885) (lf 18106885)) (node (lf 32124526251) (lf 7471889933956126) (lf 32124526251) (lf 32124526251)) (node (lf 6020685853485732934) (lf 16237689075732) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 64349875)) (node (node (lf 10611334667) (lf 17483252431956) (lf 10611334667) (lf 10611334667)) (node (lf 93751) (lf 7190417102631982) (lf 93751) (lf 93751)) (node (lf 111255) (lf 8315629286219818) (lf 111255) (lf 111255)) (lf 67501819)) (node (node (lf 41760403) (lf 25817546806) (lf 41760403) (lf 41760403)) (node (lf 16021037) (lf 7895893671979072) (lf 16021037) (lf 16021037)) (node (lf 15491736383696) (lf 8600954434801720) (lf 15491736383696) (lf 15491736383696)) (lf 198961)) (node (node (lf 31319216807) (lf 6415533324393496) (lf 31319216807) (lf 31319216807)) (node (lf 5876288089845695494) (lf 6203737748031496) (lf 5876288089845695494) (lf 5876288089845695494)) (lf 16042568028328) (lf 207209))) (node (node (node (lf 18632199) (lf 13770109259806) (lf 18632199) (lf 18632199)) (node (lf 8385998717799566) (lf 14589766969374) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 13040393805) (lf 8596691142857764) (lf 13040393805) (lf 13040393805)) (lf 33354359)) (node (node (lf 7400970914441363) (lf 39907352) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 64843443) (lf 7473266470984750) (lf 64843443) (lf 64843443)) (node (lf 31765065) (lf 17615036643370) (lf 31765065) (lf 31765065)) (lf 33878625)) (node (node (lf 22051) (lf 26893914176) (lf 22051) (lf 22051)) (node (lf 66942647) (lf 14522665423892) (lf 66942647) (lf 66942647)) (node (lf 120483) (lf 17623358165052) (lf 120483) (lf 120483)) (lf 220475)) (node (node (lf 8175442375036040) (lf 7049676660438040) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 5912387943877871624) (lf 12662653087752) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 65918635) (lf 201607))) (node (node (node (lf 9293627408781828) (lf 26220228662) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 25816292520) (lf 7191378370007080) (lf 25816292520) (lf 25816292520)) (node (lf 30119663816) (lf 9019453366887460) (lf 30119663816) (lf 30119663816)) (lf 6777925770117427256)) (node (node (lf 40185491) (lf 24471694376) (lf 40185491) (lf 40185491)) (node (lf 17068569) (lf 7895067696074806) (lf 17068569) (lf 17068569)) (node (lf 63003) (lf 16241447172144) (lf 63003) (lf 63003)) (lf 206083)) (node (node (lf 23532490375) (lf 53538892) (lf 23532490375) (lf 23532490375)) (node (lf 17068593) (lf 14524550246442) (lf 17068593) (lf 17068593)) (node (lf 61196997) (lf 9023998784497774) (lf 61196997) (lf 61196997)) (lf 206155)) (node (node (lf 8199099941) (lf 7473126079240216) (lf 8199099941) (lf 8199099941)) (node (lf 8177645701663880) (lf 11701385712654) (lf 8177645701663880) (lf 8177645701663880)) (lf 29138479) (lf 42807320)))) (node (node (node (node (lf 99975) (lf 52512328) (lf 99975) (lf 99975)) (node (lf 14911036971) (lf 11978426833950) (lf 14911036971) (lf 14911036971)) (node (lf 54893259) (lf 8596688995374100) (lf 54893259) (lf 54893259)) (lf 28627537)) (node (node (lf 40705675) (lf 17480969944128) (lf 40705675) (lf 40705675)) (node (lf 16019989) (lf 8950872402335788) (lf 16019989) (lf 16019989)) (node (lf 48729) (lf 12116923801638) (lf 48729) (lf 48729)) (lf 13378873891805244)) (node (node (lf 12664958429320) (lf 34136456236) (lf 12664958429320) (lf 12664958429320)) (node (lf 11056284680610858) (lf 7895892866672698) (lf 11056284680610858) (lf 11056284680610858)) (node (lf 113357) (lf 9023166097707058) (lf 113357) (lf 113357)) (lf 208165)) (node (node (lf 14107824677) (lf 7048439709847576) (lf 14107824677) (lf 14107824677)) (node (lf 5840189336935760900) (lf 32804497468) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 60657319) (lf 215387))) (node (node (node (lf 51712645) (lf 66668158) (lf 51712645) (lf 51712645)) (node (lf 46489231) (lf 7190827272011806) (lf 46489231) (lf 46489231)) (node (lf 28105873095) (lf 9023436949084180) (lf 28105873095) (lf 28105873095)) (lf 31779413)) (node (node (lf 9505146761122822) (lf 21246262296) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 7395364375) (lf 12805208044590) (lf 7395364375) (lf 7395364375)) (node (lf 114375) (lf 6486179362923562) (lf 114375) (lf 114375)) (lf 9024756340350174)) (node (node (lf 113301) (lf 28501911606) (lf 113301) (lf 113301)) (node (lf 50689719) (lf 14045648296008) (lf 50689719) (lf 50689719)) (node (lf 6381115388755739682) (lf 9023441780922424) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 214325)) (node (node (lf 24876765861) (lf 7471064494922776) (lf 24876765861) (lf 24876765861)) (node (lf 60661447) (lf 6203875186985992) (lf 60661447) (lf 60661447)) (lf 120427) (lf 215409))) (node (node (node (lf 52236935) (lf 14044990838828) (lf 52236935) (lf 52236935)) (node (lf 12869161) (lf 17475986583582) (lf 12869161) (lf 12869161)) (node (lf 25469519) (lf 12116655366180) (lf 25469519) (lf 25469519)) (lf 33353271)) (node (node (lf 22292997) (lf 23395327006) (lf 22292997) (lf 22292997)) (node (lf 94777) (lf 8951422426589230) (lf 94777) (lf 94777)) (node (lf 56994505) (lf 9023165023965226) (lf 56994505) (lf 56994505)) (lf 33866305)) (node (node (lf 91811) (lf 30115151936) (lf 91811) (lf 91811)) (node (lf 48062111) (lf 15347303339044) (lf 48062111) (lf 48062111)) (node (lf 8530729332999330) (lf 17624163474492) (lf 8530729332999330) (lf 8530729332999330)) (lf 215361)) (node (node (lf 5372023466279846922) (lf 7894101596861464) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 28104298121) (lf 15961199507464) (lf 28104298121) (lf 28104298121)) (lf 55885) (lf 215421))) (node (node (node (lf 27017941637) (lf 14044994508858) (lf 27017941637) (lf 27017941637)) (node (lf 12806297306258) (lf 7473128226723880) (lf 12806297306258) (lf 12806297306258)) (node (lf 108227) (lf 8386546981433380) (lf 108227) (lf 108227)) (lf 128635)) (node (node (lf 41758355) (lf 27424495656) (lf 41758355) (lf 41758355)) (node (lf 8739115545) (lf 14043232376886) (lf 8739115545) (lf 8739115545)) (node (lf 108187) (lf 8319478382252080) (lf 108187) (lf 108187)) (lf 206089)) (node (node (lf 8104385361822854) (lf 54063182) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 67470009) (lf 15971283161130) (lf 67470009) (lf 67470009)) (lf 62245541) (lf 216397)) (node (node (lf 14642600485) (lf 7895888303269912) (lf 14642600485) (lf 14642600485)) (node (lf 5948486421909898250) (lf 9019450414097422) (lf 5948486421909898250) (lf 5948486421909898250)) (lf 17486886587598) (lf 41453086)))) (node (node (node (node (lf 83603) (lf 53577292) (lf 83603) (lf 83603)) (node (lf 6319525391) (lf 7190140077239326) (lf 6319525391) (lf 6319525391)) (node (lf 58041037) (lf 6486176410133524) (lf 58041037) (lf 58041037)) (lf 27566641)) (node (node (lf 53302923) (lf 26894725192) (lf 53302923) (lf 53302923)) (node (lf 30700053) (lf 6556823522405422) (lf 30700053) (lf 30700053)) (node (lf 61011) (lf 15965226039334) (lf 61011) (lf 61011)) (lf 13378873084393532)) (node (node (lf 14868143221896) (lf 26889195566) (lf 14868143221896) (lf 14868143221896)) (node (lf 65894067) (lf 17479744679994) (lf 65894067) (lf 65894067)) (node (lf 48671) (lf 16242520913976) (lf 48671) (lf 48671)) (lf 207143)) (node (node (lf 14105727497) (lf 8948395816800280) (lf 14105727497) (lf 14105727497)) (node (lf 30791801541) (lf 34418262076) (lf 30791801541) (lf 30791801541)) (lf 31773257) (lf 213345))) (node (node (node (lf 43330181) (lf 13425302336536) (lf 43330181) (lf 43330181)) (node (lf 23533014671) (lf 7472852006637598) (lf 23533014671) (lf 23533014671)) (node (lf 27836386959) (lf 8174203796737060) (lf 27836386959) (lf 27836386959)) (lf 32946899156)) (node (node (lf 27829026447) (lf 24467500056) (lf 27829026447) (lf 27829026447)) (node (lf 48590515) (lf 7894516866514990) (lf 48590515) (lf 48590515)) (node (lf 111193) (lf 8316179042037802) (lf 111193) (lf 111193)) (lf 33881697)) (node (node (lf 41760399) (lf 25818595386) (lf 41760399) (lf 41760399)) (node (lf 50687663) (lf 14595940984908) (lf 50687663) (lf 50687663)) (node (lf 117443) (lf 17618526308412) (lf 117443) (lf 117443)) (lf 213303)) (node (node (lf 31317117577) (lf 6556820569615384) (lf 31317117577) (lf 31317117577)) (node (lf 14112034373) (lf 6485625043702792) (lf 14112034373) (lf 14112034373)) (lf 29152811) (lf 211321))) (node (node (node (lf 52252295) (lf 14594747181102) (lf 52252295) (lf 52252295)) (node (lf 17064489) (lf 7893828866436136) (lf 17064489) (lf 17064489)) (node (lf 25469513) (lf 8385997225615396) (lf 25469513) (lf 25469513)) (lf 64868023)) (node (node (lf 55915157) (lf 26885001246) (lf 55915157) (lf 55915157)) (node (lf 31748663) (lf 7049680686969910) (lf 31748663) (lf 31748663)) (node (lf 56988313) (lf 6486180168229936) (lf 56988313) (lf 56988313)) (lf 33866305)) (node (node (lf 8033879178167428) (lf 27701320776) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 13219151830174) (lf 29973575716) (lf 13219151830174) (lf 13219151830174)) (node (lf 27576869) (lf 9023993147353156) (lf 27576869) (lf 27576869)) (lf 200005)) (node (node (lf 8245948290520738) (lf 7190826466705432) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 31325522569) (lf 8600947992350728) (lf 31325522569) (lf 31325522569)) (lf 31871060140) (lf 210303))) (node (node (node (lf 13764332424324) (lf 26221277242) (lf 13764332424324) (lf 13764332424324)) (node (lf 8527424342803602) (lf 8951421621282856) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 11967695381) (lf 16239836559396) (lf 11967695381) (lf 11967695381)) (lf 33355323)) (node (node (lf 48049799) (lf 44101672) (lf 48049799) (lf 48049799)) (node (lf 25952612009) (lf 15417621921846) (lf 25952612009) (lf 25952612009)) (node (lf 113245) (lf 9023990462998576) (lf 113245) (lf 113245)) (lf 206095)) (node (node (lf 6587436581) (lf 58781792) (lf 6587436581) (lf 6587436581)) (node (lf 35395) (lf 28366108720) (lf 35395) (lf 35395)) (lf 8601235784829092) (lf 216399)) (node (node (lf 23801976485) (lf 8952244107526168) (lf 23801976485) (lf 23801976485)) (node (lf 61710027) (lf 16786641680398) (lf 61710027) (lf 61710027)) (lf 17486885526702) (lf 51206188))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c1cf123ed4e073c189463ea8e060855d9f28788ce2975d872658d9e7615d9b1748ca63375d973e98d31764ca423728a61763ca1e762c8c62145d8774e8d31502d40a1b95d833ac86e575fdc7a1b94ed73e28ed575ecce675dcf7e3efcfc228e8fbe3525d7333f9ca175bc5d275acca6339490b2388909759ca422985d631d687993dbcc4e3e18f8a3db4ddf0028f363775d5f08b823207a860d3c4cf4a3c45d5b29089ba2984ef73f08ef572cc2aa72c5d5772a8f6971ac8ea71a4f733dd8f71754c2ce15e4e5b3dd8e5974eccde3e9dd3a3e95d4f74d9d4b7258ea9751dd1a3375d432cf879574fc7e227e5d1f2849d1d74ecfaa3e05d1f33c8c9e238898a31b9d1d74dccfa31c9d331968d31735dcd63355d2f06f81ea26c823574ac8e231b890d749c7720405d2321e818d747c90e3c18f123ea8f4a3e08fc63ed8cd63518c0634a5d1b6ca8f81745cc763375d133279c8d6e4c8ea6e45d0f15d9d0b18c8e7e3a3cfaa3a35d0733c9ca1740c0620555cff6fa857539ecfc239e5cbb288824e29381e226e9b4e29886ee72e8271729ca2a7295cfb3379beb6fa8e7973ddcaa3df4f1b3f08f1a2525b8f23a9b8d3acceb63ac5cf3068827173bcfce3bfcf763bf5ceb31c8cdd6bfcca616f9afd739cb3e2eb9a91738c99e2cf8ce5730ca3a7305cdf2c88b5d736c1220115cd7250879970bc8ea70b5cd315198dd3a0cf8a3a05c7b71e8fbd733cd063408aad249c8ea2495ccb2b58bbd247c8ea2474f473d28f45042c1f61da8979041c1060038109731ccfa1948d31730cbda3535cbf16e857572ec23e04780a27265cb728882713a1ceb63a15c771989c7572ccb920f05caf3ce9cab3f08fbd729c1be09c5ca328e8cae3525c9f32b9c8d726c1ba06c80451f7c7621f75c973ea8fa53c2cf0a34c8f8a3eb45571398555724cf8a3c25c8f28e8cf23609c763529c8b3e98faa3f15c8707882356c9db263e95c8307a8235386cf4a3865c7f3d18f4a3e45c7b3f08ea571dcd8271cccf234c4bcb2908bc90acc05e0ac5c6f26b8a2a2485c6b28987322484e330348b2f38c8f9a3794b2b2cb8b2a25e5bf70a98b2e6fd4e0b3d28e09719cad62d65c632b68b59717ca8a3205c5b2a58c816ffcb920499bfd713cb227135c5704e89f96e1c1266e15c030ab9c01714ca7a2d65c4f02c82f5712cad62c89c470d78b596f0c2ae6f05c433598dc970fcb7e111810e0eb5c3b1198b220d79bcd70dc19a13bc2ae13b5c33043843e0eb5c2f286892570ac1260555c270ab8c5e13d4ec73cd8ec5708cad62ee5c1f6ef8e1d20dc83621389f9706cae63205c172b68c81704c6ea11b84dd703c76a0115c0b1bf89021ca5c070ab8a862a582f600984fd700c02200c82f62a284fd6ffc40a0f15bfb26b89796fdc0be0bc5b430209b416fcc11e0605bef2e18bbd6e8cae26e85beb3f08f7d6f9ce4e3769b756f8c47e02c83c22a182f56f4cb166f44e5f38c8f9a39784c16f7cb9e27e5aeb0f39ba1383c2a26ba4de33788e0d0b0c2a22b882c16f6caee6f5c2a20b047531c287516f4cd662fc5bcf02c82ed6f2c2e60ba80222a183c96f1caf60aec2a20ae5b7b0a89b796f0c19a6e25bbf3e68e310adc2a20ad5baf1019bad0adc3ce0ad4e3b0a880862be82c1376cdda38e43ab2de83a96eecb8a2e389f90b1c2a22bd8c5e0b1801613d5bb73178c81392cf9e3925bb30d1840e6ebc2a20adc0760ad5bab2bd9ba16e9c2a20b15ba30a880760b15b9f11b84d96e6c70a0218afa1d2474f1c280862be874d6e5c2a22b882b9391cf9a3915b9326b9b8f28a89253b0cf7a3b05b8b31784f96e1c4560ee5b830a882b56dfc2a20218afa0af4e273de8e256dec4ee13c801629e82c52f2ca1a26a8a5d2f1cbc629d8bc96ddc29e025843e0b54e133f08e11064cb162d5418f06380220645b6b6dd88b66da5b776da88a24af5b6f17c85ca17d9325302cc0a6db5b730ab825209684f96d8cc7a4bd4c0b6d89ac23029acd6dbdb626b25b6b4b488aa4ae5b670248b060b55b636d88c2a3019add6d8dad23059ad96d7c952253825604f89f96d6cada31f5b5704c8b920f2540b3e18f8a3ab4b6b2da940a2d09481505cf8e3b6cf763b64b6b2d18b3e5054b672da8a722d95b5329088ea26a89795d9c3160bf97656d3c24e0a05b172919b156d2cb9e0f05b471928d0f3448d0e2ab5b431c2891a2bc87516cfc2a22be82c52e5c7fe27e8b962255b3b26f82396cdc25209580456ccc9be08f5b2f3cf9b2b3ea8f056c9cfaa3cf5b2320088956c7c2a20a98399356ca4a25e8d5a27e5b1b29187621fc88c22225b171d888916c4c76229088ca2225b0f29088ce2878a596c2cd0a31884f92ffcb9a0f24bfb2ff8a862fe42430ee83c20968b9e2e889f908bc242257822d6c1c4960bd5b032b68b556bfc4e615d5afb26985d63375af73068c0e6a45af34ac92fe270c28e473492f238892e270890d048c12204a89f96bbca9e29d9aeb01f82c56b9c19a13d5ae30a582b1) (ReplayFast.packedGroup 6 0xc867232186ea19d802619e9f2a068818216b8c726ac99fe68d980e14499220d2994a10c925645e924a32789a67c8490b1c689097d3cf0671c5e274bd9b62789927559fca12285967d7d2cca649e5e272639e2674154a3528828a7d193f5528d4a27d1cc7275dccf275d54434e3828a5105f433278ca657e5f3f3379c7f71f8a557cecc9e32993997cdcc9e32996017cccc6e78e5f2f46791ce0a292fd7cac67a7bfcd9a35e930572cc40a72c53f31449a353f5cc864fc8c7a7bf4e873a18fd575ddd763375f272629f2331b9f1f2849e397c6cc9e068860a16b8e664ea9d766be5f1701c81c9399c55675c9caa3995f137c493f657e963231c9afa1558e763e55f132628c6e2849e3a2438ca672495ce3eb9d357c3c5562439f0b3c48e717c1cd764be5f032639e163c58e7649d9296155c65a1555eff4ec865a7bf5d3b74e9d357bfd3967bec4e66885eeb03d860607a9b311cec73a0719c6d1f4deea1f44fbf3ef8f3913ac4ea3234f4f00480fd385c1323d3486b38588697bdc50a18c5ef304983c176dc0aa76d5eef13d803200581557bac06e1d45ee71c489f978fcc7278f477f1df8ce17b8cc7a74c5edf7338d6d74cccfa74c5edb33c8c9e34a8cd63018d457b5c46a2fd5ed317e8b4233a5ecf28b89f97b2ceca38b5ec726e9eb97b0cca616f8ce1098c26205c82817afc15a0a05ebb2889d657adcfa234a5eb32419dee20a5eaf3bc8fd17aadd1a3355ea733e8ea17a0cee63b5894a339879a07385ae7a05ea33758f917a7c1da7419e9b32b894a3f25e9731c9ab17a4cada7179b013a7c6323a78fb97a3cc5a3205e8b07981017a1c5be3375e83031823d79fc7622215e7b03881e608c5e772d085e633a5e733b98ed66cf5e6f1f98ea179ac07a1d14eb702c8eb5799ca2e6cd8271735ced63b99cd5798cafa1d45e5f0789b4d796c9e609c5e5725d823d794c1e208f5e4f2768821792c1e67705e4702a8395790c716319891d78fc5ea3375e3b751890d78dc07a1d25e333c18d2978bc17a6d35e2b0478155789cfc66ca890d788c9b62975e1f07e9b4d2ddcb763775e1b20889da34a5e1728481aa31e890d784c0a203f5e0b3668cf23279e09385cefe3855e0f2518cdd782cbd63515e072768d45780c1220555dff34289f92a2cada6c08a8a31f5dfb018815600880fd75ac5d675a5df70518045735cc6e2cf9cd577ccae62ef41f307f81f16cbdb2e2415def3bb8f0d77ace7a6bf5dab2809da9779cf1e3f441ef07b8045778cc9e777ccf23525ddb2bc8749775dd1a2414c931fc8885321cc9229e8c85774ca222975dcf2af9ae1772ca023679dab31b8a566cb890d761c1ee0675d1f2c982f570cdb2a2424ddf3778a6d6f8ccfe3525bcb2b787496cfdb3e3355b873679b6731b9af96cfc9421e55b071f9885d5d9c0821d24fc32f68d513eac06601b89213e7c1fe3e6c0ae25e4f8b2e98d2907cc1f20114f872829d85090c2aa0904f7b32b9d513ddcd867474b972918b953d9c0766cf4f631529da90accad20ac410b29381093d4c2aa6f24f4f0aa9be13d2c4026e14f370a69c313ccc3125d94f2f0c79b650eac29e0ea42d30a682d13adc2a66c142d70a682d50ebc29e0eb43b30a783b11c9c6fe1c9472b1bf87291cbc6fe1cb49132388911218ca36218490f238890d241c8e22414a5728c8a55352ca3a352427b28f8279353ca3a3534d4728e8d45355ca3a355486b28d8869217ca36217486728d88653a7ceb63a74e773ad8e753c7cf4a3c74dd73d28dd5002cf7a0024f233e78f213afcf9e3af4e233e78e213bbcf763bb4e573dd8e55252cf8a2524ee73e28f8539bcf8a39b4ecf3ea8ecd3b7cfaa3b94e6b3ea8e693a8cfc23b74e8b3f08e891d7cea21d74f2b3a88f613b2cea23b247ef3cd87ed37fcf3637f4def3cd8ded3c9cf9a3d94a6f3d48a6d3c8cf4e29b49e33cb89e13c7cf322784edf3c989e13b3cf2a278494b3c78949375cf2225247ef3b787ed1d7cece1d7400b37580090b6c29a0b65dc718e83be2a583ba00c84f9354ca3a3545afb3299af971bc8ea71b5c4f0a99c4d70fc29e70f5bcf0a99bcd6d3ca4e6d35b570aa9b556e2c2ae6e25b4b0aa9b496c8ca466c85b0b0ab9b092ffc2aa2ff419f23d819d0afc2a20af42f30a982f10bdc2a60bd43bb0aa83b9299ca422994a5f2908a5d296ca4229642ef0a982ed0bac2a60ba42e70a982e524ac8ea24a492323a8921201c71220147471c287451d2c70a1d2488b29188891ddc70e1dd43cb0aa83c90efc2aa0ef43c70aa83c50f0c2aa0f0488f291888d221ca4622148932918891225ca462254d6f2928d6d13ec2ae13e44ff0ab84fd13dc2ae13d44f30ab84f16b9c2ae6b942832938281767c9b67675bff0aa9bfd70ec2a670e5b0f26d9b0d770c04672681de08c5dbf2888a6329089b629847671d9897976edcf63375db701880f976cca0a33c8c9e7615daf291876225e5dab14f854e6385da71ec8979767ca427675da33ed8ef33d28ef1)) (q (ReplayFast.packedGroup 6 0x1f64553380944228096a631d860a154878617f85ae338867619e9d0a06a828a24394a26e1944d742cce219e96a65108c7618285521e18e0217f85ae7ce8d9e7899d0a7d19399742c5ae3378f7e39e867a19d86ee742931e0768c8615d85166ac5d0b16b9f45338c6ee380944228096a618285521e18ce217f85ae7429d867ce8d9e7a89f464ed5ea37ce95c5761c5fe338855238096a6182878651086ee7428c761a49d867a8937d322ca963225ea33218d9e1969ab1761ca0216b9d86329930e36795c5761c5ae4608ca631d8de239e8f7e36c8cdd6e1db2a3e09b85742cc7606a8c863679871528cc9e7d5544318285525a98e0217f878616b94a219e869251054a316b9f427428d9e28295c65289631742df4216b8d8a7d154a319d94a1517dd723a19afd510d4423298a0a3678786517828a4e393aa32995c55a9d2f65a9855218286767cb56a7338860a31e8c8646781aa7c4929539dc51a15d4e671399465380c55218285fe38085ae57f93fa7cb968e26381aa31e9e163c58e7619d8e65380c55238092f1423deca1c94e0317f855249c908e06a8ce21548e0216b8ca67c98d764a4855219e9301380cc86380568b0979d854ecc24a1968cfa386508f182855246650873378fa634f4fd737b8f5d3c7c87a2354e9b1f9886507bc1f607b4e1b1399d0a3784d3b262899e4f34cb35a28bde56b4cab7a88ce52ddccfa2eb8d351dfc75a7a8455317f860a3388fd61548b761df8c861398c76288994a1968ca91dfdefa288994a16b8c8626288e23298c761df930e28f81da3668cde3df8f8272a8f1a6ca9d064ed8dc22998a624e78cb21d688c64e9477f31d898a32981aa07596a67c9877e35c8a627c6945532cca1278589064e7871a4e84b773389efa2dd91c532ac272688825213b4b771bb8a2229892c22888ce2652928e3f585520768ca616b84e615d8e7a3df8a22759897e2cf8c727b045534bd860a17f8ce21548fd521ac86a09e455331e8a2216b994a7be855206a9f0115cc4ee0948271154c8e27dc908e42193b24c684e60928a3e2848c7a33e865a18c8e923a68e8a39b8e823868f1e3e88556154857215d827a34e81ae0698caa32c81120258ac62dd5f1319698613f5c5fe49d8fd617f926d7c1ca165715efb2889eb309382713f5cce22888fd6652c25a09c5433283871a7ac4fd73388c8617f925a380860a17f917d380c65a31d81aa6184ce33388e023f5994a18285fe1e19efa7c19f1250c930a5118a123679e163c19d357c4c5fe182994a3f58e027be9f061e181a249c8a0231d890e7248fae2808d9e74d828a4df5f0751095f57bec60a3f587863808c8617f994a70d81a216b8ca67be9f127c18d9e28295c60a293a97c1d62e7c18c721969a217c4c5ae3298c6e284890e3c58e767c98d9e15592917becca61e19efa517d49a5179f0f3678a0a5715efb3298a1231b9f262438d9e3c5946239d855539ccf1e3ed4ce33f58ce2370860a2889d6625f8e0217f994a0689efa46c8c7246d85ae1558e723c491c6785916d7beca223388dc22988fd631c9d6625f8c8617f994a70d81a216b9f0e7c49f1e1969ef97c7d28e7c6cca60748a3e31c877e4a05f1349b925a759897e2849f127855f0f3f58c723388dc21828a22759897e65281a217f9f0e4e3937e284890e7c4dc923eb8d9a74d5f0f3f58c723388dc21828a22759897e65281a216b91964608a127c35f0b3299f257c1d62e13995f53f5c5fe49d994a4a584e632185fe6529c364bd865a31e9a21380c692338d94a18285fe3389c3606885ae3f58e024bd4e671559635380cc7a7c04ce365281a217f85ae3388e0231c8d767c1927a35d8a2235c9d6625f8a122438f1639d85564a64e0365281a218285fe16b9f123279f263809f0a269938e31c8e657c2c5ae0689f1274ecc9e7d155c731c9d39380c5ae0688c9e7c9994a17f9f1a5714ce317f994a18281a216b87867c28ce23808ca67c49f227c6ccf26529f19338c5fe18281a26529f0a1e185ae7c48ce231c865a76c5f1b31c9f19338cc9e3389d723f28ee673a4ce33389f1e57d5f0b16b9f7e35d8d9e7c296017dfcd7636796397c2c78635d8d9e5a493fe31c85567c29e157dec3d20fb83ea6645f770f783e26775f6f01f95cf2bd9ba5380d5ce3278e01378c1da6bf4ce331d95f51e1c9967db477f238877e3c08f166ca8f1a3788f8208587863384e0357295c65738c767d5492f0208751244ccae4e5477f238892e2449f760858e023788f1a3e5877d7ddc7821e48f1a3df8ce17dcc1da07593197dbc98a26993ed7daca0e2435f671f087aa25e4b1f2c78b1a25e5f632fb849d7d7ca022435f5b2bd8c8977bca0e2089dee2435f573629e250a7c29e0f482b1734c3de0fa99694fcd3f27d59cd26895f57146852264253f364893f26ac4fbf3ef8a557d4caee1069ba57d2ca4e29286cd7cacc9e7d25e272809e39652c67a7ca860a06885fe65293064bd919e2849e25652c60a1bb8072072819a) (ReplayFast.packedGroup 6 0x1b960bf3278a0e31b9c8d82edcf27c960b726d88ca29760b3285871a7514f072858c6e1c69cc63c18905505c956297492724989de319871633a94161e560af2f588a231260ab28e9caa3c689d6761490b28389094cbcb422cf932d829d16e0a391997a8cc9e7a84b772858b75386c24a3865ed32699ed176ac99676a60a332b8fc17f8c53e7f85f770f49f7575ac9a675a47ef1c187ed1d7c7021d7609f3639be15c0ca025c0462f33c862d76dc35a76d609b2c59c65168c0ba16858772e698757e4c06a7e44d3b2698d39785c98e78542b30a582b13d2c2aa3d2609728e8f75277c9aa2775fc718081ea7f15d873278d49224c89222387727614c4f3dc8c4d6fec8ea6fe5d4731b9d462416093229875a217477702b87a61dd608f0998281819c70a2a88a7e28aa065822cdae367912981ec6522dd607781da07a14c854663a607b68f9aa614e98fd81dda6a646852a6a94f0b31e8f09817cf062435fa32608a1231b8d9e3c2cf0a24350af2eb8bb242b5eaf2d59fa26b05d8f31e904d6b4cfc66aedc9634a5ab72eb976f2289ead450ca2a5db4bef2a88a7e32091428178a9a2a38a226ad9aba2eb8a623708bee41a904641d8c726b45ab741a9ab6762dd9e40f5ab729f8a8e2d5a05e31c903e0548ffe2eca075450e05e2a38a7e81f8b566ada07a31c91416ade07e6ae51471c287127635143366870a81c801e010803a00b8a22762914644c898a2cf9ace6ad8dc24508c9e821ccd63dfa08372a9de1762c70a1c49d8981ec70a1c49d8e4535abb1c2a0728178bae81e913e456871a31e9ab981ecc7281e607f26d88ca774607b29f8a8e2d58bae817a0776b08b3e40d607326a8a1a2475ad32f59ad181bc70a2a88a7e26a8a1a819606b1c28aa229f89b2819cc82247606334589f9817ca7e2a68bbe816c1522ee604731b96e57f4dfe27e7c5166915dcb68b985a141981d61fcbf2225578f0dc82bd5ded05e0a28fe55d5ca067e74f335d5978e3cc987e0c89779690c70a1c389be1f65a1f19089f964cca4a23b870e63bccba63b576f26c976d5e3d7565e398b60c19931683c3766e559033699dc963bc1ea25e58d7635990263b85126905903141850264058d76359a0e14a9a1d78cdba61349bd5772caae3669165450d152450871a4575cb37f08bba2e28d6d5c0c98229556e72849e322434d3f62d99ca14a99d9277ca1a248462f3609ca118ac62e277862934bcd2e2738d3d5b5cbb231256bf2659dc95adc1322e69fd15abd6b65af96e60fa96ad5afc3d65af56b75c096b60f796d56ffc12672c86726ff570b003802205556c781196c60fa83f65c256c75ad83f25b160570a291a1814cb220d18ae20af800e0bb604f0499cb13cbc2ae0aa86490a6c29a3cb604b02a80f95afc3d25af60475ca97020fb96bd810c1260ee603f161a03b2c882e980dcae20df806a0af60230daa02180ccdee38a602f0e284e180ac0aa028849d809d4721c69469808cb2202a82f1807cb7a0eb601b2c982e9805c0b20b9601335d95b1803c066040600b02a82ed540cd7e35d9501801c0927fb60032c982ed7ffc0920b65ffb2df83ad7fdc0961129fed7fcc2120335fef2c282d57fad1a67f9d1fa0a291717f8c52e14d99057f7d8f269783266745fdb04c847e0f05fd70139ae1222c0be02c88897f4c48a0f05fcf0348eca37c583f7f3983e15098c97f3c5161449815353cbe2353514b1d688a6218514745291460115fcb3278d863515fc726e8235168c97635b8b2612485a20bd58a714d850a62958d37f1853614298d17f1d8ea1479a097f0cb862ee5de335d9de150cc98650c5fbf26488a62955fbb2828a557edccfe73049333f38fd23bf8f4621789322955fb301b8ade1ef87494c9c5e616f85ea4c95faf7eb93fa16e95fd7ebc5be17a939161dc45e0f0576f06f89215d5d76e0c983160cf97555dbd8760cc830a5db587761d975d7eadfaa66398fa0f499d97eadfaa0f583ea6245fab62d83de65654fb2e69ef152ed4fa53b94ba53d85be7e75fa706684fd7e7c99622e9f9d7e8d1662cf91397e7cdb27cf5f9b4a491820a291b57e5c5521855c7f1179f95339dc7e3395f972e683bd61dc31e61d5f930dc9b81399ce665125a3758d84e657f5a2f68b9a36636853e6045a3714e85366125a2f684983e15398c9685df926859a363339a2d7e4df9268a8cca6815f933348cc66845f8f2bb82b93adcb263ad5f8b28689aa7595f872c68cc1244cd427ce89117e0c8ba4635be33279be17dfca062955f732a08aa63205f5729f8aa23205f5328188ba2955f4705e81720115f4301f80862485f1f28a891d7c6ca2a652481728588157c0c9da217481733c8bae26a8a1a7598d722f2889a1f99e0a3f18ede72588167908d297abc7e62f588227ab8d457b0cc822bc89217a8cd7633c8cde73d8d45761c8020115c6b26b9c69742c07201e89216e1c0767d456a733e8d31528c11e062544f29e84f1510c24e28b8271380ccfe3ef4ce32578972))) (q (q (ReplayFast.packedGroup 6 0x3ba929a101a1153bacbae68f82fa28598ea4cf9a563ba899e2cf8ee633a5a537a49e4561bd32669942170828bae2859a52085861619b986d085c1a217f8216863867a86fdad24c0618f09da18e572421717f93b208593917ebdada2f19fa713486f9694c80a2eb9a527e99fae2859ad21a193017e9da6e74f9a75694cdc669486867eb5a530828bae6949fa63718a1619ea1d97e9c9ae1de8dc628a8276202a1be69a891e87387362ee9a462e4868619e99827e99f9a1899a1186fc2fa37188fa09d880a6d09d3e7169a4e68f9a5663a9f6e2bd81423208c5e1a3867a0f2a1c5695c05e2b4872a3b18e2a19a82b1694c80a2379a5274fa1be6955a5320288de8709a5222d93d187bcad62d5a1d32a18bb985dc59e2029f132888a427805c5b29d9c5974fe1ce7065bb73ed8ef24cfca22290826a74f8821167cc5a3458a767a3420b167820a8749bb615485ae288994a18586864cf53ab02880f94cfcc722eb8a167c4933e3278cf23828e6e26293a94cfd3f64cfa17a2628fa679d5f132699f123278cf239b5f13269920285d9d1a79d5bb72eb8a2209c8252652880a6ed8dc21bea1e287b5bb731ca1f6285880a87ca1ce10684fa6ed9ad217a93b67f89f116b4ccf26b461f72028bc631ca1f369a986a14b9aa587bcc726b661eb691854263c54c73298c9e53161cb33e8cf253457a369698ea0cc97a10b7c39e0b882de1b3617f1048bc57f9c5ea1799335699d9ce6968c1e699420b2eb859e285880a08285ae1548c8631c86ee6b6a1da7f9a1e267f8672634c4ae493586f16ba1d9082cbae167880a6348c861bea1e269b986e6b6820a31b93ed634cdc619e880a285859e2eb8dc687498d24668c728729a69634cbc6873841a19e868613c9272329a17e86198d1874c59e32161cb09d9f9a0828cfa81192f1866c40270a618717592714d4e1ce866459f4d49f8a1bb89aa70b89de2bc8bca2269f8a3709f1a202859e78d87ba8615da3285882a7688d29861c7163198a162eb882a3bb8fb234a8cfa33c93b617aa1c9167caf28738c81166c59e16689794d4ca2a6528bae4d4880a8619aaa09d865a7e6618728aa1d28738c826e4a185879d3ae17595c97adccfa8359eb56b4dad277861e31058bc5877c95227e61db09d9f9a7f98cfa2d0a14a34a53531bb9351875d3b249c53534d48dc517ec5fa4e485d24cd61d32b98aea24a5bb731c983e6ed61cf29e8a962ee5bb76389852691851e2b99bb668045fb17585fa52f61c78459f994d4d19a7c693520528a2a09c82522928bae285a1c68709b9271b87361c28c822a98c566cd876a6fe81fe0299fae872d85608197a1871c41a1a184ee49c8ca617598d32698c7260f90854d4ca2a09c82560948bae2028bc6055807601e873a24aa1c26e29352634985d870c80a23785ea694a1bf22d92c54d4d35219793ad86edd3686dcb3e85261b31509921835ca3e83561af1f9889e2f8893235461ab32985be57161a72e483bd868c89e7df619f2bb9ba585fd3b24eb4e6f8498cdd382ca1685f455b2bd9bd5085cc7217a81d22699d361968fb63eb8e0a39b8ee6085855a24d92720cc85fe47e619b2b98c7d865cc8631c9a7565ad99e65a83ea62861931dc8895863d3b27e65ec37e499096e3ca2a7b09b8d862c41e055618778d8929791de460e8618307c9dad85fcc728209d3185edd324ed617778592f985cc2aa1075e4779180fd844e112669616f0a2917d85ac1be85a5e873299e8585ad14228a89b2831a06a729807a2bca10a320a0ce2a99b35859c35a858c0aa04040db7259b2a285898a31b890685880d96cbc8b21c69b2e29560838208fa1858c80e34a5cfb16f9cf9857c9b2831615b0e98635855c1be842a1533ea8231853c66231ca12e852cfa624d61472cf8b4247a61431988c7234c613f1b99d4a34b4e9b2f78e99004c00e004818184ec9b623287dd84dc4be12e91d5793c9ce793613306d81c6011612f31c8bae34b612b3278a1633c8c722eb8cd6849cfa634a61230aa8126011611f22d929d7c5df1609c611b62e9f76657611768f997e1899a09646d9b26a983de64657d75fe97d60f797e17d8ca920aa8a9e7d8611365f8cce66c610f1c388ee25e5dd72629dd5842d14226c9dda8315e4b2579e49067c1de0676107253896a08d61032a08a9224b8b5a338496725988f213e85a983fca2a26ca0c983ec0a283dc06204060f326f823208d80f618360ef49c828e46c4ecf3b39bf983ad1c60a392f1745c98a74552eb26f914206f87ba08c4ecf26f914206f87a608c4cdb22e88a24ba40df3f18e8e18c40db2388a0e3b3400303680020374937336893633a60e73278a1631c866272360e32f58d5273b8e99836ca0e262a0d9837cca6172a0b9836cb3e1c69dd77758ce9835c24a7a95cfb3299cfa37860d34ec9261811c98a8114e7328f925a49aa07a33e824a1f98e71833c1e60398231832d1428318af27428749831c1be6e360bf194a0bd322ca7632260c319384ba) (ReplayFast.packedGroup 6 0x79896a06e9b1e6908ce272683a324b81426959e01064c9ba08f81e606e9ec63708a222978a420e885fa1f89c9a234814206447e32a08a922d5419325c896a7808156695811e0649b2117eca7e2a38b550e8c9ba08f81e625c81ba7b18dc22888a5e6c783a205084d2770839e1c486ce234848e12488950e8c9ba08f896a06e9ec637087e20e89ba66bb85f91f8db1e26e823e079897206e9ec63708a222978a4213388d261f88021f8815678c811e0e69d1e22548031c4880272647e3079896a29f9a56726880227e40eb2028a2226e8a4208ba10679e80ea03d9cb627d9e0213498722fb9b35166c66e7b186f253f9ec63709fc6180867e06c81a274b8c8607a89ba08f8a222978a4209a859a1f28627189898a31d9f6a6ca8f8279d8bae87296e5189d4ca2d085e631c9a5d166c1a2321889a2028b66803a0fa234802202b80aa2598f9e2e5859a32f83ca2fc88961f88a3e3dd86262628c7667c9aca3049ded189dbda532899e179963268e997a1899a0553fc9ba7b18a222978dc27f181ba06c81ea180823e74b8a4209d880a7ba80e223486f261c867e53f880a2f18156719834e791cc8674acbae81d5c672599c660488b1e6958b55719c9660e581226959ba561fc2566cd818253a54ff050818272694eb2a3870e2a6871261f54cb53f8e0a53254e331d9bda26794e21798c727f754e384a94fd3ddcb3e2d094e23dd94e958ce12a58c5bdb5858e0a59d58732a08a920a982a22d5839561bdc6674a820a321880a31c8bae61b9ada8739e46180987206e9ae66f693f161cdab261c9b8686c5e476b69ab21be9a7685f9e4578ec98a78e5e4714a9921788c11e768481b276881974ac6ee74a40db28f824a33e80d974acdc619e8bae3719c6631c8c862858686788898a74a95ca32981da16f9a463379f261459cfd74accfa74aa045788d62e4ec95f5776c40e7e45da3028818174ac24a33e9d321968fa26918e8a7bd5c67082880a85a5bcb06f9142182822e03d806e84247b71549fa5021c7ba1ed83a20219e61278c94a2785bb73278cfe75e5b9b29d8a862d65b431f28b65695ca7629e8d15694c19a13e55fb81c94f73158c8229c8cc10bac2e60ba80ba2ca53f71679b9a79153ef26a9c2e77689dd1d2c7ba3ea87494cbcaf278d4e6f3df9caa8284e0f04f83c92bec76a6fe482b2e483c5207c81e2728829082cc7208248276948aea27e8d122ee45fb29e8d167c4459f1ed9bc90b7db0a27e42172be8e0d082c20a2eb8a1608582de209859e17e867a16b81a228f932e3278cf23dd8e6e26991954cbd2fa2629d2a6ca92024688f827b445fb321882628894f63708a622d9a1466b3459f3218bae0688a1617e9ada69a8dc24fb9ad228881a219b859d17ec80a2858bae32188260688bc6873932e37093ee096840a19b9ad217e532f2888a6269d8b660419ace5f282124cb48272888bae0688c862099ada37093f64fb459f285859d4fdc25a6a9855269a9f16066850268c53ef2eb8a166b493ed209c80a2858bae1548bc687384d21be8dc26b494f6096866e10285f9167d3f62629d2a8118f0e6ca89da3bb8f8220988221c6889a788859d17ec1a26b9864a33b85f953dca162eb9ad206893ef2eb93ed533c98a74a53f74fd85d657e53ef4a68cfa17ee0464be42df285820a06882160b78bae4fb8cfa53385fa16b867a69554cf1e1962e4eb94ce74a9d1a7b453ef8118d2a4fb94f669ccfae3b99ed1695e1da19b9ad27cd9f265a457a333ea04517ed7a20b78bae17e9fe669a45fb5e882de2eb8a16202a1be1a185fa69d8d661bc9a726748c1e6979a4f2b5a1d271942df085820a2eb81a2285880a15497a261b8dc66938bc669a868619e82dd693cdc61548786134868619e8d660b799d269c8c1e24d8f826ca9c9674a8d2a33e962d61bc5527eb57a30858c850b7e1e60b78cfa81195f50b7e1e61758cfa81193ed085c20a0859f8a1bb82dd3ecc87627e459f5789afa4f642df2eb82de695859e81c8e3a81d459f69588ea28a81c62909f8a3708bca0b78bae285880a716855a1bc9ad2167825a19b86723ec8142107864627e880682d88722d9986d3ecdc5a7c49e8e29c8ada2fc986d167c55a716889a2908a16202859e85d814209a933e27e8eee2018fb282d8d2a6938b6604197a28725a5723a8a2a290880a74fa0722ba9a522ee8b8a3bac26a27e42df2f2889a7e28dc22908a2a23a8bae20282de0968eea81c87167688cee33c89fa19b9a526959a69694caea2e38bb93baca2a0b7825a7e28a4206d81c623a880a74f9c5a1bc866e19c9c263ba81426d0841e19189fa201a0b66945b432bd84067a386493badf6e0559f120089e8e29c8ada0bd83950b7df8a37089aa8198bca06d81c623a88fa2eb8a1609d880a3baa0720b79aa66b4865a4a642df2f18aea13481422ee874a2a787b61ee82de0114eeb2268dc22eb8a162029b4274f9bc21679ad285d8eea6ed9a4d695c5ea16f9399693c5ea85e4eeb2eb9a4e)) (q (ReplayFast.packedGroup 6 0x2628bae12f9eea82d869e3bb44bf12f8b422064eef4788ef247c4d4b82e8d2e2508fa23bd9b0533aca0e1c68b3e5c54cbf08d81a22438f0e3bb8bae793a045206cf6e33a476f3c08f0e72a8eee2068d491d9ccbe1d947571019c2917cc3ce78040db02192ae1db8a165c892f22628c6e1d591fa17c80da49c8ca60769d9a60f8f7e4a48e7a15e82ce1a9924d036c75647e97221db92f2036869e4a440db31b898a0368f8279d47575c892f231b898a2388a160e88f0626f80864ab8a3e03d9eea49c8ca617281da3379d463df87163c687561f68b36853583f32985f21949cc63e88fae3ee8e7a3b98eb215e89360c586e55c8c0864ab972247e85f20e88f0626fa0c64508af206f876e2028c8238e8c5e60f860e061583f06f8a4a06457230e88f0606f983e49c808603d89be83191422bc873a28a88ea41790561db8a4a4ec9e8e4a4825a83c812b27e812a792571726797213c1d2c626780864ab876e68a92f23c192921a7971649c5a2b0e8880a83f5a0707a860608e59177608f15635dd4a1b9587f329908561bdc7a830583f07a80f61819b395d1c9b228a81ea855476f1dba0e64c04627327824a33f9bb67618fc63f28e8e3b98cd614c850e18c43a302186260e84a5b26d88ca29657232418f0e6ca8eda3e09b3d5c6cee653fcb4224d533f2e88805189d33e24f94fe4648c723bc91822eba0e6468866234b8fa23bd86261a991793bcc8a22eb87e62858ef273154ff81f94fd5c5cca6172a0b158ccee678354ff4cf893e4628b3e178a14d4cfc93e4614ef33ed8ef22084e9f26a9c2d1f5c9b61d888ca1f54e431c39c0d34fdc9634b493f0a1893e3a78e4234f4ee33b79c967864e4328889b682d8a5e4a9889a2858bae1f988223b88ef618986a648e475f0b5875e390481f1c5881d34fcd3e3a7c5ea24f8e9e342933e31c8d314cfc80a3dd88ea847929e2858c722eb8b3e24d8f823b7933d3ddca223cc4e9f17a89a63a74f3326a9d0a4fb4e9f74e92b534fc9b62889d911f4c8ca1d889b61f4a13934cd2aa836929d187c3861874d133b98ed633a9e421e5493f0a1893d33bcb3e8534b4f304885d24fca162698a2249f85ea31c9d365718fa23eb893e8358ee61f98b4e33a4cc306a8f092e5c3d26424b4f4a9a0b62cf929d2becca61728cdd24bcad62d5487331b8d311dbc0864ab462722881663a6459b29c9c5d0e8c0864ab820b09d8286829419326b9c6e6e487368199c5a3209e8e2a98c561ce81920959b3607cc1f22be41931ce89ae28a88ea27e81228608805061d83e6389a02147985103ace9e74c4087082986e7b186ee7b186f20218a2203a994a06e81b2068825a202a16a1669ec637089ba2978a4228f8672061821a2598192050862603987ae72683a20a8a171189cc862028b6623481023dd87720e894fe25e86266f58a7229e8cc1189d4fe107a07634f863a1918c1227e887263543a3873a04e58c84f625e89ea192418703a880a85a808619c8a2265281ba16689ba2979ec63708a4209d823e25a81e60ba81920508b9606081862d988d23cc94ea3fd9c99061c1ba8409e4a5389a41021c80a03aa16a3218a2265281ba16689ba2979ec63708a421bc808619c821a03d80e225998722349c9a200814204781262f181860e8837e74a43a32028bc6068825a0e59ba66bb8a7229e8bf27bb864a33b8bae69985be811926d061c2f61db8b26225408726e823e079a16a288994a06e8a5e7b18dc2290827619c81860218ce22d48b4e0bd83920a89ba60508bee792418719c823e079897225a994a0969872234880227e8d120619bf222541872fc9bd22c9839d03aca2226e8a5e7b18dc203a818606881be24b83a21f28c8618954cb2ca82f10e8ca2224b818606e81be03a9ec637089ba290880a08fa10207983a25389dc20509b8253254e329f8a8e2d654cb2029ec603a8a4228889ba370818624b823e06fa1020e89a4e79143a3079896a06e81be6908ce20e89dc124bdec61bc8a3e7b18dc206181be06880ea16694e206e89ba70d94ca0508f76290821a2d981b224b56338738cc229ca1d124bc966321892e0a89bd60118a7229e80ae330897a53fd7225d085325c554cb2d99b8253254e37b18dc203a818606f81ba2d9859a70d81a226e823e07981920508b96532c6f228f8f76321892d2e5c2a26f58a7e770492f5389a2a6a685126454193321880a2f19b8274a418728889ba7b18a42202823608ba10607781e606180ee72d89f67808bee8489b362a082a22a78bba1bc841d061c0ea26e8236079a0f608b40eb1668a2226e9ec63708a4203a818608680f603889660648142134987272641932029bca06e892e06449672a38aa2330a10d24bc80a2f18c862eb97265d185325c641932028bc63219e026959ba674a418716680ea06e880a6f28a2226e9ec63708a4209d823e079819282d892e2d4896605084d206186ce2e58bee7704b970a99f612a4caa22a6871281849676e98c862028bc674a492f) (ReplayFast.packedGroup 6 0x31d9e853ccdb2634d4f2f2808905218ccfa2ec88613bcc5e273a4eef05492113b6da4a69b83e66614ecf7f387253a9cebe3d64ea331b8cd539ec7f22309e7d243deaa2434e1325a81e67364de3281a1ad377c1be08b4d3f2569e5533dcb4275b47e31f89b1d330c25a3cb4cbf17285f64e44cab02194f1328cc9e75e407f01f9b81326c98a31d9cf92f7c0864f24bd33279dba8274bab0c4a0052d3e1326e44aeb12f8f82725a12d2b9c1da7544a6f2ba8ae62474a2731c9e85219c8aa1d6816621949d73298ca9271ca862ef49473f289273b98cd521aca1233e865a3c248672f78869082c66a08248631978d35217ca1233040db31b80d920cc99e82c47ef31b8af91d0cbce3cc43b311183b11cfc83a79a473331b9cc51c8ca7e011471f34f8f3d18dc1a27c9420b2ec8d2d06bc4b245e41630969ca504aca12533411308281ae04a82760a38112058898a267a0ea4b692c61cc9141044c28e04481ae4c0420b08281af04486d206b8a1e18d86d21c79d9e34e81620a191a11c7cdca7e241af044812a1b48a2206b863726e9d9109ec99e74e41af0a1918d058c5e274e415f1ac84dd044c15e1988c721b48dd21dd815e04482860a38a4a04a827623a92da289a0a683b914285793b21cf92927a38831057c112178812a28f816226e81ae18d827a7678a1e32f8a5e2678b3e22688c60578ca607693b24a387ee4a2463726e866217887427678a1e297889a231825a0578ca61c7899e7388f963ac86e63bc8a1218d9f311c7c25a83792c1057c66231c85e249b926a4039006498898a2848b3e1d69dd624d87221c78f7e3e08f8e3bd9b2a7258eda5338eee34ba14275881a6218885e2ea8cf6023815e2f48ddd1fbc75a2388ca91d0ca2209692d6837926518dc1a272d41af05889ba0448c721788bca286889a06b863676788c632f899e2cf81be24d89263df875a39e928a378926918dc12a09ed2664ec928506bca1a064c1be6524163044866231c85e20588c861b4861269141630a1812a4638bca2268a1a26a85e20a18a3e76788c645f918a4648ca6076899e2cf875a0e88caa3eb89d6271a141044c66231c85e20a3812a28f827606487421a7a0ea4a4905241688e22628a120928cfa5719d363c289463288c9a3e88fb63eb81ae0698e123a28ea23c48ee609e86360448b8224189362ae8dde29b81621fb41f371a814607c47773219ab11d0c12a064886632e8a4a23a820a07a89b225e9d2e06f91423b3877618182321d09d25219c28e4b641931a78b4e0648a1e767866231c85e253789ba297889a23194ee12c8f6e84f8ea63aa8eae3bd9c963b98eee24d8b3e30192be059886553bcc7217886b248d924a4f7923d537c69e2d381927678c721788286465918a46093df284a1b92d3c1922879d9e32e8bca26a889a2318b4e07a9b521dde15e06f9142166877608c4b4f1988c72178828646291920e8875a3ab8efa3eb86e63bb8b4e34b41931988c72178828604a81921a794de4f794fe7ba92863db8eaa3ab9c963b99cc612f8a1253b54ff1988c721788f6e3ab8ee624d8b3e4ae53df19885e24f793a22849d4e3db54df04a86b249054172d08b3e53741930a18a4a04a81925d1918d3dbc4b21b94193064918d3ccca1e2319416324483309689fa20c91413c1c8c629741f31ce81f284c4eef27689ca8504e7328289967cf4d130e18b65064c1be0644cef12e96d51cdc93a58c43a32cf899e3b98d122509ce104ac28e1cd40db22d8ce9021c3a2036808606f880a2888f3226e81be20291422888a5e70b8af21d2870a23a873a26e82320798a22290812912fc5e653f40871cd808612f92a91cdc5e20368a220e889ba20287368328ced1cdce720e880da26e8a222978a4203d8cee23a873a45081be70b92ea81a873679e812b7a38c822a99b3604a4cef33b84be3bb84be03683a20219ec63728ef22eb8c72198a13d3bcc4b21a9924939cccee0e88086202860e3bc8e723c0d14284281be01b822d3bcc08633b860e0e880da26e8a222978e7245081be1ee822d3bbd26e4ec928d33bc5e220280da28883a226e81ea3bba15612f8cee4b04eef17883a203689ba2888a5e07a92ea7ba8e7312f91f62d0a14d32fe0d24a044bf12f83a20369ec60218dc9206cc9e75d44bf12f80da0e889ba2888a5e22680862068cbe352c5be4974cbf16b8c72283898a07a8cbd206c08603684be288881a283898a497a1aa329927e34cc25a82e481b02180da12f8c722888a0e23e88e22eb8d3282d92a61f99eb61a7927d12fcc7617880da0e889ba2888a5e2268cea12f8d4a83492622069281352cbae12f80da0e88a0e26288e226e8a22297889a82d8d4a39c8ca61989085352cbae096a0de49a86628538d4a307a13d206c25a83744bf31d80da0e881ea26289ba2888a5e2268bae12f85ae08d81a281189da77b44bf0e880da26e8a22297889a33a8bae07a898a12f881a1a791ea18182364a081a25e8481b0e880da26e8a22297889a)))) (q (q (q (ReplayFast.packedGroup 6 0x219591251cc9e2519be14b9d2e63348cca6a652e76ac8cce6a752d70ca831a61e4f636148f6287a52c315198c94aac51a63c526f49b850e14e98cd49bd8e21489a01488c19a6b9866e13e4ea70128ab61e489021ca8ea62d24d470898d4547dc04e7ff91977079ae1351c0660e093a9250cef672a9b062508d45365cd964aa862609e867a4be427b465827a28892f1465d1964bc827b4bd8996791827a36592aa3218c726ac866a48887b647d85e674e51971898d964aa866e4bd827a756919617a9e4669ba19509ecd964aa9afe49b8d724bd92e64bc8dc24be92d64b085be09e4f072878f054b9db264bd89966bf926e3298d724b98f7e73a5b274bd9afe16f926d4b9dcaa6bf926e35c92e674192f94b9c626365867a4aa52d736592aa37092fa33c92f66bf926e3298d72288a0b676792e64b59ab72859ab56bfcd964aa866e189528f7228b75471c5d6738504f3f18e8e3ee504b6c99f7d189d04a36592aa4bd862635d9afd189d2f641391c6412928e1899c8e4be9be2492cfc67259051189d2f6189919617a89a64929c8f36586864aa462736592aa1899aff1a192f9189d2f219680864b59d9e4b0899e189504f4128d961a092a9412dc8e79591c636592aa413904a72e86924bc92fa35f9afd795d26e795928d723d28e72391c649b9e574ec92f5723d26e46581d616e928e1399c8e4be8cae15d8e823f29d72791cd764bd5c8f36586924aa40df13980de75c5aff4a38d964aa904e4129cba1a092f21a4926e4be9d723f18a0a7259d364bd4fbb33e865e8564d4f33c9cc124ccbe21f989323534d970448d964a392f23ee92fa28286524bd8c9e31c9c8d365cfba4be81124bca0ea1a68d953eecfba47181121ad9e46795411304491c63eec5424bd41130449afe4b041132888fba29892f636d86d20449e563725aff4bd8db63ee926e32985ca7388f7e72a9afe4be8112795c6aa4a35aff36d9d05492dd3a4be4fbb4bd86b61a692fa4a38c9e8278d8e3f28ee63ee91962698ef13eec6b61b49e4d044dafe49b92f6172865279592d658c8fba3ac86e612c81127989249795d26e4bd85ca1949e5679b86e5795ceae3b99e5579bc4b24929afe4bd8112798c6ba4715e5749b92f632985ca7919ce276792c16bfde461b492fa6bf9196793cdca7b15aff49b92f67418fca3a081d66bf5e4749b92f216c92f6790cca66c740eb33e80e978cccfa139865a03a5dd326e9dd1365d26e3659d063f28ee64bd899631c8af961bc66216c86e5386d86e75c462733f86263868b422cf926e4b09eea47d5b3307980e66cc5e276aa990a0f8999d768ccf23555b3b2279f7e6ce8f39714c3c219c83c56f9dbe63cd5bf7359849a2fe5bcf11f8b226f342f37d98b6502ec95e1639bf60bc80ba25e590782298db4488da245947bf1ef9da1491c85a491584b3678e71150cda20444517145854271485461449849145de26145990614998cd145c51615298d9789d812606851a6075c5315098421489861150c54e150851e6884b1b3678d764c0458b162838e183838e1628b1a1a39c527e15e1b08a87ce0415e0f1f08b65747c05274780d177bc10e70f816e37f8e51775c2d600183ad76ecd825375da32b78b6173bdcee3535d8302894a175ec2367a2822d1d2e15e4508af206f8a2a26c822e1d28bc93e7ca4a32e8f9d75dc8a28385d6f15f84ed637d1760a191a9613e0a6461582375b984e6088516637584f15085126135d6f64298661479a25758d7ba1e49a7d754c03a0078155753c05e3888ebe0ac8bb61c947ff1ff88956b5cc1e30c9ad574ad9e614599c12bacd9a2ba5d2719694f12e3cb5a2ee87da2e38b8a25b89f9736cd9e73650a743e90d645993b24295d1f80c82b1339c9963394e3b38e9bd62b887d92bacc722ba5cfb04c83c9736cc7239c5cd73ed8f465c047230a887226f55c7b01a82c171cc1320ee41c326c81c28545c6731784f1717caba0a69c2f1c9825f3af8e35067c11e03e8046768825e0675a132e783c563cd8f26369a2214a9a1163cd8f2641850669158f3140851263c5c0f293824e4015c073709f89700c60274b49f727d82523845bdb221888e1dc81816e4c09610c82d5605d81614998f115eccae15e5b3f2e783bd6ceca362819e6d616cca61748ae52ffcd0a35b459b2b6859a2d842e716182e5123c7921c9434b18e8bfd0b9c48e0d282e5614d85261685466055b232e883c16c7c9967c3492728289963278d9a7788fbe6b48fca30b89256bbdcf618b5acb2828da62185a6f7e586113a6c8a23a6563336a9631699c9827d74f2f2608f2d242c9862425a5f26fa0cd383cba23835a43165847a18e9c0270183c968ac99e7a0583f35d9ed95e8c98673557472629e255c8c99e79c56d728e9e9d58cca1681e54ff0d784dd53cca0a2608f0953bcd2a14c8d35537ccf234d54cf1fca191338c0f626f8ce208e53cb74d9609414ca0a74d500723b9ee53e5c8be4a74f8f6a9999a0f699e53dbca0a71c4f5b) (ReplayFast.packedGroup 6 0x399d9e232810a02f8136595965a598967e2eb87e6238994a5849eb651d81e21ada0f104dca5226e9ec67748a2237080360399d9e232810a2008d723218136021815e83c81e250d86be2628a1632985be571994a514415f35c8a4a07a8cba7ba82321379b421eb86ba25e81de2d0974104dc9ba0398a527b19dd22888dc200d9d9e232810a35c964e2628a1204d95d27ba815d04dcca616f95c66529609042c80235c81a206f810a4ac81365938b42262812a5359b2a7ba8f827a195d104dc08646e8d962eb86aa8118cfa49f410b06f8c8620084a22268d7204284b64ac410b292824e07886ba6d38d6235784de03d823e0e19742042813512dc1be06886be26284b67da8f0e2eb8c4d12dc98a284812a2439b2a3298f825749e767ba94d5039c9ba7b18dc22009dd22268d722888a5203988d212d86323568e922cf878226781a206f86be33a8a1204a890e7248ca63eb95d21a793c91e0c9ba2889ec635c8dc2774889a3568a523a48b3e20080363908c861af88e22628cea51b8a1228f97163bb878203197a23eb994a4f247835ef822e08c9d5e681878216b81ce27595d13bbcb660e1838a08b4e93590808651a4e4329280bd356c802595964a2eb94328329661039dec637080e64ac4d4b08c82360e0886d200cc668579a89039dec6370803629280e620086b2316c152136486f05484e1200cc7235c886e49747a30788281039c98a26780be59140377b18dc235c80360398c5a1e8880212d4c5b0399dd27b18dc235c8a527678c5a1d9c7664ac4c5b07886b683c92ea06892b24978ca616f8b8f7c98d951e8c0e600d9ec63708d7220087a121bde863e09c960828eed200d2b22008eee12a86b248e480331c8152484929e352a1b608247a30399ec637089ba2889dd223486324ac9ec60398dc24a88a527b18dc20398d7202191b918cca4a09381e20a081723588d5e3ec817a84388f67268046018823112dc01a4419126443a10a0369115039c0367b18d7212c80e61aa86b61ae923248d873649440e700d84b67b18dc235c80e66229229039c4b218c87721a986b21da873603991b51dcc54246b476b15091b118cc4b2473925219886a61ac929649d8cfa09284e618c8e8a3e8963205492dd1cdccfa31c866217884e63298736274a1425718fa224e9de91cdcca618c9d0e1cd8e9112dc4ba00d41df50194da02194d503be13648484b6479403729280be6a5803502fca2277489ba450a06606fa15e7429b8e20e932e2a98c5a6a092e900dc9ba32180be00d826a720877100dc9ba32180be7b18a22370876a679970e00d9dd22929cb606e81b207789fa03b880208f41df6749b0a07740bf26e9ec637080363218a221da86061dc970e7749cb606e81b208780bd1afd64e021947102fca4a3598d62357897a04889fa20b886e201933e29d8a862a78a9601184f602f80b66d1849e1af4773096825209a84ee1e8476b0108aa264c84f61da99d21dc826a1e8dd2a60e47731c4870e5c38d5a08782711dac76a1b599e51dad12a16f90c51d9d1ba1c8c0864a8460f17885b249d413727e813606242df31c8c7a52740e7150927e4ec925d00dc0e67b18dc226e8a227748a4a75781ba00d860e08f826a35780ed077c50267040ef25a900607789fa2a082a20aa8a9e20b8bba1079e0100dc9ba7b18dc20399d5e06c81ba00d82a26e080ee38e814239040ef7b18dc226e80e675781ba00d9b8206f8c8606c9dd2050872205488d21dc96fa59b40377b1803626e80e63709d5e06f81b27748c8603b8b6635c8a222948a4a09a86b66a599f267998c25e58b6a0cc91fe02185122d199c220b82dd03bd70e5bf85465ac403726e9ec637080e675781be32181ba2889dd2767826a5be993232e81ea292966e1d99f661e8876a03b803605081222f18afe73340ef77081562a082aa2e3841d039d6a20689cb626e96a20689dd23e787ba71b8c8603b80e61eb9ec637089ee095825a094872259b860e13b81a268b98a6147981559bca4a63b5417598871a5924f9b0798f992d1d41647f8b4659b4f9f01881025a881a226e9d7a7b18dc2632860e3218f9e5beda965c356a37b18dc226e9b066328c866c980626a2810207980ae5a882265be5b276c19ec626e8a4a5c3983a06e821a358897a02b81016c1ddd21ee91426c99b056d8cd4a4ac5b27321826a6a598396c1c9ba77487ba45087ae7b18dc272d8c8608682266c19a8a5beca4a358897a5be86d65bf5b07292970e6c156a35a88a4a75e810208880ae6c1cd6225e49c729c89c56bdcc8a77c5a9731c9b616a2cc7231e96616a0ca2207758cb2889dd226e91423ea87ba20ea1091afce126d386bd384c1ea07886bd077c1de384480306c81ba08980f6038987201188021fe88d1622c54246a4fb309f8fb1614d85261edaf66a08c066a158536a29a9630b9aa14ead3aa7de9f7665453ab62b98fe0f698894beda4a642830265149f726c81be7c691427298a2a08b82367d2806e27d52f3)) (q (ReplayFast.packedGroup 6 0x1a495727e295667ae897e26e936255b8d8617587e1492c6761a292364d3941a24386821a286924d294224929be255585be4ba54234d295ba5548a0a56a9d72507dc8a7b8541b4d3890e1a0868a1a4954e56d95b2569940f262940716f935f35d9d394d3c6821a286924f7934a4d3935e4de93764929d714d3c68a1a492561a0868a4d392314f7c6821a2869255395b656c93720758d7651753cb31e9a654d6dc9674c534f35f8e854d2cd9e35f95b94cfcd761f852eb79095b9485c6ee7b1514b5139bd53a1ccae3a19d71449c5c61729355445c75a22a8bd67c09fc9443c9fa20b9e013a1ce86441c1d61399cbd31dcc7632985be5d150cb68a8fc9250c47613648a32288bae33c9dba2f589423e84f6b4858f6a7678f0a00d8a2282d922a486922e427921d431db325284f6b4858f6a45d4f9f2628c6e61f4f6b3e789b62888a5e226a0b676792123c2921a2eb921e28590c648b8cf22f589423da8fa282b86da76e50c748498de2858bae3c286b648a920a17d89a6329866231c9085425dc1e7f54f9f48590961a49d9e3c286823e7952a542934a54b81d619d945e5464f9f4258a2282d8a161a086923c28bae3e7953a544953233c8cae5db4f9f28586821a48f0a3e7935a54589a619d8ca617595c65494f9f28586823c28c9e427934e3e7867626995c6547509f3278cf26ad509b285976d425c9b67678f0a425941a2889eba285a0b65098bae370941e50a88167828cf25088fc631b9ab9425dd9e4868a523c28fd702192293e7d50e175934d3c3ca1e7564f0b36692293bfc6864824ef77d095cd3bbc7ca237448f014848d3b8d7a65df84465d44eab4b597753a4d92e5f9843e6544e6723d88ea27b9f15390c492806406701981c9356ca222994d577e2855104bc27e04b9bda063459f20e859d352c46a8004d3325e85925324ceb26c891d316dbbe3d78df27ff8b4a17580d52edc7920148bb6717405b0169c09088c0a608880f9313c7ba27380fd2d7c35e7374a6b01a978d276cb4a3f580d5275c64e85649cf84287451cacad21ca89cb7b282b125cc06203f496f36d808524cc1ee25e48a7362899622989324528ef63bf8f3a3f38a562739d8524cc99632789da2728fbd243ca2a233c1be7ac486f1948cfa32985ca0868f85206dc9a83c48036d38a4e00b803a25986ae06247e331b8819067c0a2018819d1afdfbe2f88f3a3bd9caa781a09118ddf8a3219a7518cdec600d8dc9189ca062278931183de4a08f45db2f88cfe355451321e8bf912fcd7a480448f2ae848d12dcb0a2df844277544a36ef8e466dd8a6a3cd421f25b895625c89622c7838a1ec8b5d079daae6678442651415f2848c6e74440f74c18d7e4bf40e70799e2d02fcc7617a9e3900dc21a03880e600d84a27b18dc235c8a2277489ba198821e02f815e12d86ba1ad84de07781be59f80f61b9a13e3aa9c967318bae58a40f707885ae16c823e43680f618c88d112dc0e208791cd057c6aa47340bf087821a0389ec635c8a227748a4a23380be857815e09686aa0548272520949e50981a22618a128178209057ca4a26e80be8579dd2233821e039821a03880367b18dc228884b60578a1252786ba56a415f1988d7205786ba520949e519898633e8f0a0688d4a09c81ea0918e6603a415f35c84de50b956e56195aa0778cfa261815d12dc0367b18dc21088c59087c0e608680e200d9ec637089ba7748a4a08784b623380be857866235c92964b286260928cfa2618a1278c8f0a49d81a207a8d4912dc6621289ec635c92de12d8bae47f85da84f44b71988d724a592de58c824a2eb8a163ed80ea84f8f1216b860e1429d2e6bf9eea24292c9087c0e6198821a0388036288821e65281be321a1e26a98bae4b7421f00d9ec6370821d086cc6604de15e6a540e32928782038824e02fa15e0b7813502fc0be321413703882520939dd204d88ce1e080e600d9ec637089ba054814e09a84e279e8eee1af8b3e12d40e37b18d5e26e9ec67748a22370803604d82720398782233821e316886e1ae8a4a40181be32184c61ac9c360b785e2210814620b821a27e80e25c4972e0db85125b2421f05486a613640e369a823e0389c9a2ec9095086c1ba087821a1f89e4904dc78204d9ec635c8a22292863612f80be1aa948a1a7943e3298d3112fc63629280be12f463717880e512fc4be1e0813600d9ec63708d7226e945a58886ba1ad84de57081de329863512fc78204d80e67b18d722889dd226e84be23488021ad86321cd90c9200cc7252293de51e44bf31c878204d9ec635c8802522898a2849ee25718fae3298ee650f84be7ba940d200c0e6198813600d84a27b18dc235c81e21ada0f21b987360688eaa57987e76ca81291e0c54203946bf427909a77d413729280be04d44b71989a99077c1e2721838208c415f0688f0904dc0e60448c6e2eb8036039880a32186628789aa5042ca0e2eb9d1631b8ee23e040e700d9dd27b18dc235c89ba2888a522928802) (ReplayFast.packedGroup 6 0x10e06e01040e33fc8a4e07880e223887e226e8c011f8c8e23fc80e219d81e21af8a4e41a912245a8d8e1a690d625985ca25f89b21f89155238cff21aa80e33fc86be41a811243e80e242f48ab3be8fca44546bf3fc86be044867640748a732981d63c647ef044901d1afcff204486be43988aa0448ff21af90e6297906a26590461c281e24509b4e43c815a28088e243a9fbe2298f424408ee61ad87ee43048e33fc89be4d390c91afca5e41a90461aa88e22f8912e3278a0a81989ae44286be1a890b5300c69a2594be3238870a4508e11238c6aa2948dce300902a2a88a7e31f827a2828a5e41a8c6e2f8869a1a888e242c4c031aa90752f8d0462a68a8e1088be23009add380cc6e44d4a5f367906927fca12238c6624d948ab0a4907d1e5c33a0cb975d1e1cd0a292871223b825a7b340430968a220109f15044c11241a478331b91551d6cc9e2658cfe3628fbd176c6921a088a9044c112176875a5de41132fb81111d6c70a45085da04490461e08bee1d690751e0c70a45087821a1827618890a622b8d9636687951d6cc9e33f824a1c28712417827a2658a0236288e23809b3a6f8889a40f8fc628b88527258c6e3e245db3fc8112411875a29786921a0824e293862223b8a9227f8a2a28b924a33e85da45a8d9e39c45db3278d761768fc63f28fd27258ee63d18786435862643347871e1937286890826d9915539cd0e245a9092454915e32985d62278c6e39c501366599620fa9899382d98a65583ea6234a5f044824e293862223b8a2225bc6922a448030548bbd1d6ce0a044d02a1d6906a200896e36d905e26d8a224dd9d9e297901240f889a32985ca81b810a04453774d38ff125bc96e762905d432c03a00b8a4e0789b4e4f78965264c9921cc480340a88023844fe726b9f1d384c2923f948031d6902a00e802e26f937609381e20a093de20049933e99d151d6c75a26448ab07889651d6ca4218888ee2888e121d6824e2a4475b41a8ff240a8e1240d82864118fe62cf88aa1d68db628d870a26e914241d81128278c9e23890c9384d02a288803a00b8e12703937a4f7c6ba062537b6d3895e3579eb9384c0363f982863fc499340d905e384904664189928688f3e725905241a4e1340f905e4de803a00b818a40a86220a493763f9824e38482814ded02a417937a1ae93754dec6222a68a2e2a88d1670393770a38ff14dcdd36453536f31b91194dac9de7dba071219c24a219449712581893edc9826cb45233ed9a2e1438522605535b4d68fc5382c1e238252c363c936a4b0926d4dad8f214c926d382c03a00b8e094d9cc7a72753632a68aa23458a22703534f07e803a00b86ae0629b4d4c8c1d67a69d714bac70a1c491c728b8851441cd0a401ca42288825a40146c709686c542fc9ba0788801248c9b224850bb29382664014fb768b9fd27724f130df9c79382db4e1a28189273cb927f6481720e89cd020c6821a2808248c47972829cd67b8408319d868a48d86921a28082369881645e890e1e58682508481719d868a48d868a1a48e86495408302086761a0868a1a4954e55a95b635e881628495a62438e864dc48171a4868a02095b635e86825538cae7778fc6725867655a8862481815242f95911e5c0821a48d9a19d86821a28796553956a56d93de741890e3f195a631c9c962849d311e5c6761a292361a4868a33e925631c89250b2c412683408302090ba1e592ea1a0868a1a48e0a7e28d721bb86f23ed82ca4de955656689a632985d67c142cb7e28d722f288ca3c482ca55088165514fb72f289b629381e279487ae1ee95fa6fe4f134d988164da42cb7788fca3a08ee607589a61759afa75a8cf615e8c662cd82ca81c87ba0e791d9382d2ea33e808242e87961a0868a1a48d9a382955656b959a329898a2848c6e2eb96e634a81a23ed8fae3c48ee62419d1633d8cd66be871616b94b22cd8ce24de4e0b1e5808242e868a7788fc66ca8e0a04a909f0689ef9382cd9a5638a22427a0b6567408342e879602092ea1a2869256295823618e0942fc65a2dd50bb020868a767923d1e5c0821a2879676795851e5d2ea1a2869256e90ba56a8d7a1e550bb28486921a295ba5658d7a4ba8cfe02086821a28bae2889586554a0b632b976e5684ed736680d9020c68a1a4925635e80821a0868a3b595527788c9e73d879d3b5d2ea75c92ea0208ca3284941d1e7c9862cf8ea1020c0824ba86821a2869255290be42e95ae35e879e72e936d1e7ccae75c8fca3b991c656a40831a2869249592ea33f9f8a1bc86ee35c86821a280821e5c6821a2955232b9d723f28e821e5890e4dd47971a286824419551020df8a35c8bca22689aa1de9de22678c9e2cf8fca3288ee63b58cd6319a0723a7871602087961e7875a0319e5248c85d217593224da88c64fd52eb19d86821a2869254f957232b92ea35c956e7778fca3b9934e55685be738534f767955e2eb8a166b48c6e5598bca20588ca55852eb19d86821a2953e))) (q (ReplayFast.packedGroup 3 0x7e840431fb900634280420449ec5010c0421fb46bf40a80e21509069044cbee37140e341a80e2044877e41f89a61af90fa3fc824e28887e243985f624a86b681b90c236890f23299cf27c8492b044877e3fc86be4d890f923bc8ee2a447e33fc81121af877e43e8a220938a4e23b896d1dfcff219d87e21af8ff241a80e242089a6411912263685f625990d6329877e24a915606a9f2124ac70a28a892a42e8c663428afa6bb91691dfd08243581d6329912217d98da2698a361c28aa229f81a23209f264558fe61848c7244e8ef25c7877d259c69a3fc48e331b9ea11f8c0e2) (ReplayFast.packedGroup 2 0x3937e0919903cc3920e580f22d5427b2b19fd5044d50248040e336a8d4d010c6be03880425de81121fb804241a9046417903e36789968688f3a72a9de219e9075044d06a1fb8162010878628b815265281a24178ffe41d827a19a8cf2))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,18151616032777),(2,7154040715702963204),(4,23395376773),(13,66962073),(16,105667),(22,11407790176242197),(25,14588969297033),(31,23129574037),(32,50675246),(33,8812358572575),(46,2273100658110023945879),(47,2310108439505023508),(54,8812355689033),(55,2310319816313695770),(56,51304497711),(57,27824829063),(58,2309930726636413978),(59,25814978609),(60,2125489337378578974853),(61,34150089336),(65,26887663753),(66,2310108438564215352),(68,17484855968296),(72,17209723298955),(74,45665790484),(75,8388201365976719),(77,64041589),(87,8743636206140),(88,55932569),(97,12668317542456),(99,27694546063),(100,29583832729),(103,1792546871731911990921),(107,11977607111192),(112,15146913442949),(119,7612010443125396),(121,4620071603609303087),(123,6836922120737924),(124,2272956225921156214434),(130,51036350509),(133,26486065813),(134,78453),(135,16042291978889),(136,12735691428484),(139,24736245896),(144,4006951485453719178),(151,166695),(152,27824827531),(158,10281332988987913),(160,21381065870),(166,20217631100425),(167,10278584881795109),(172,20075359784997),(173,44124717),(174,30646816933),(175,15691170269828),(176,31316855428),(177,16860746438821),(178,31870771877),(180,10347922430381574),(181,10351220965264902),(182,10351222039006726),(183,28495637022),(185,12735560883846),(186,4006810749039628455),(187,15828877659782),(188,4439755275993698454),(189,15829952974470),(210,16448025613962),(228,15420583092760),(232,1990149329749390343049784),(234,10492441102145579),(235,10492233332577802),(236,5372203513187933706),(238,12805221734026),(239,16105367754923),(240,16103756617354),(241,16105367230090),(242,16105367754378),(291,22279223282185),(293,8423243593356422),(296,13689750181400079),(301,5378642594998538279),(303,34135409192),(314,8635867705732787),(315,25012299410),(316,32529542323),(317,32528492178),(318,32529540754),(319,16655125669522),(324,17486880005263),(325,32795871380),(328,16792295131284),(336,31752735),(340,28504847017),(341,10844765996215828),(342,32927468164),(348,15143297181332),(350,10915890251713558),(354,17005032070793),(358,32944525480),(359,31327619716),(360,17626477186711),(374,7825800233827993),(380,4511425704498366509),(382,61182147),(387,1995749638349062213764),(391,16037456470680),(393,2310319821285005871),(394,21585984250922),(395,51304497719),(396,59080857),(397,9022685866682424),(433,17480564685979),(455,24275185621052),(456,3681701507733946399),(457,11406618723912196),(458,1515747497146862084),(459,11406619798702596),(460,6849983360657556027),(461,8812350436919),(462,55939717),(463,28509049029),(464,30253357679),(465,14595962014340),(466,15490524213401),(467,28506688165),(468,15696548432516),(469,27425327748),(470,4476743355244603),(471,942191609002984492550),(473,7190827285659712),(474,12528182919734),(475,3147480184113214822980),(476,11978427105838),(477,17620673816636),(480,7895894081202784),(481,34279360187),(485,3176313734648058376),(487,13238136269744713),(488,21381067406),(493,17620690885289),(495,16042559885449),(500,4187377981426866377),(501,15489718126728),(503,8177645703238280),(505,56000555540),(511,16386830994574),(512,31871060173),(513,16108059989642),(517,14389265904260),(518,950988462411171185104006),(519,22841335521357),(521,2189946124224068679322),(522,16311525660298),(524,2310108438563426872),(525,8812409389685402),(535,4511995237005337),(536,26130605176365),(537,2784589848002070),(538,8807926494740),(539,5391537022465591),(540,6849983433271192124),(545,16383207118022),(546,14321487269511),(547,16383207117966),(548,2198916836179791387780),(549,16383071587470),(552,2310317757284254268),(553,3811435706829984263705),(554,28879257640521),(563,29583818393),(568,4476745099029048),(571,8952115813512346),(577,11970670340647492),(578,23376050819604),(579,55918233),(580,12527379213848),(583,16797136956100),(584,15146924716692),(585,8743779887201),(587,31870799048),(588,595841864647958121852769412),(589,13238136269230136),(591,4060003876428070425),(592,16449771231375),(593,2310319755122225211),(594,7588219999861902358),(604,26883461766),(612,1182775521026582541880),(624,21237908033),(625,62246572),(626,22343102517285),(627,16309646347919),(629,5660818100069358106),(630,290638987776135951605304324),(631,30254925972),(632,295536007888346133676176406),(637,3843905319561938073),(639,17067967031),(649,25855734886455),(661,12393708111573072),(662,17622442811081),(664,34418833609),(665,34418833616),(666,15691842407049),(667,16317309628629),(674,32944531656),(697,5588619149530911263),(698,16260560937),(702,6777925769841639991),(710,34150089337),(711,8213862748890262),(714,8142874722520726),(715,151305),(721,14045660893772),(723,4403021346264126598),(727,16042292241063),(729,61182120),(730,13766485398046),(733,26130601244731),(739,7467899247161364),(741,4617465059608910379),(746,10351839844781577),(749,1967268544432590345),(753,62232748),(754,59091664),(756,1182883714620425795128),(759,965210179613279607864856),(763,59082433),(766,34154060974),(767,17626476174523),(770,9023998812868724),(787,7367579016694916),(790,132011080019599662562564086046133252),(797,4511927725485588),(801,125652),(802,64345812),(804,16383207119558),(806,4511926108057119),(808,51438987835),(810,2069716193338273583135),(812,4583130487890435668),(815,4041639283470139961),(816,65631907),(822,30118814285),(824,4186426006747558548),(825,1182775521852833964088),(826,16797136160921),(827,12956659806667309),(829,13238136261865001),(835,8847113526539938),(836,31325254321),(843,26130611492924),(844,1050361397559950229449862),(846,14595412521561),(847,33200091784),(849,12736898866825),(850,16447755603590),(852,26268053335150),(853,17622435721897),(854,67224272),(859,17626477227246),(869,108628),(885,7732335187937758230),(886,203559),(887,28636689032),(888,2310319546407098927),(891,207625),(895,207631),(896,7472856982415944),(897,6147102886848636936),(898,3753199043803634218),(899,27295046827),(900,26212352577),(901,12530075127439),(902,2310315899168517677),(904,201509),(905,203557),(908,10384342939601924),(910,3898195765886259332),(912,32125833383),(913,199467),(914,201515),(917,217901),(918,217903),(919,10383794401466408),(921,57779864),(922,213813),(923,25924455919151),(925,5588623342226664982),(926,31998188233),(928,215863),(929,8813154168345),(930,211771),(931,213819),(932,3176526907431739439),(934,22962928639502),(935,32808217236),(936,6777925770114281557),(937,1108916030425909963273),(938,2996169743513440806),(940,222017),(941,32125832847),(943,201541),(944,203589),(945,207685),(946,208709),(947,923708835994003573764),(949,16262666825),(950,4620002197474668589),(951,213837),(952,2198483185216870440456),(953,215929),(954,8811378329097365),(955,16041757743241),(956,13238136269746241),(957,8635318493599909),(959,17549415705644),(960,14664681484441),(961,30255718093),(962,45154860),(963,34418825881),(964,61164169),(966,7444104811786046486),(967,16454074603663),(968,7083676930625537058),(969,199535),(970,208745),(971,23380216818244),(972,12428895843301436),(973,10492233063878159),(977,220001),(978,48849579),(979,13764332950150),(980,6556823552086183),(982,13238136261880375),(984,16792291452984),(985,51730597),(986,30244114476),(987,13378874562888252),(988,217969),(989,15490524221588),(990,5588935808879710742),(993,2202022051672520760),(995,4403828865601927213),(997,13769690620480),(998,4439367835569164935),(999,1182775169182860341303),(1001,195449),(1002,15147331818117),(1004,2309849960703854460559),(1005,2309931074535594569),(1006,21585846884890),(1007,1182883749943451889744),(1008,26268053335087),(1013,6060520997410847),(1017,32805065412),(1028,4293630999095958058),(1042,13414054901096525),(1043,26327490779674),(1044,26130612798011),(1057,605581067611619371022392),(1059,10315903189158404),(1061,10386267629963785),(1062,2310319824111181389),(1063,59063829),(1067,27431622765),(1073,7261818006876815),(1089,34284603067),(1091,2309849960703845282948),(1097,6062166098865708),(1104,55937177),(1105,16248049867459),(1106,6556824222386820),(1125,10386267629963780),(1137,16245767640260),(1149,942587290595264055817),(1157,30249677465),(1160,32531375765),(1169,7259952758676495),(1179,12668317526588),(1187,26336759674939),(1194,8597655107172915),(1200,16792295131186),(1205,5851883828957705),(1209,9023997977327673),(1210,31730014915),(1212,2069716404444506119199),(1214,4618171372370163753),(1224,605635974511324186832409),(1225,12529533252153),(1227,32936923333),(1231,8743637002808),(1234,17478134841902),(1236,32945580236),(1238,26336769914939),(1239,17077415992),(1242,15490522110117),(1243,7472512982379072),(1258,8315629300906029),(1260,16255839775),(1266,45659499028),(1275,7931148401453188),(1276,17624981915776),(1281,17077415991),(1282,13273313110421552),(1283,17077414455),(1285,3826102568693828160),(1296,53821076),(1303,4512343256755734),(1320,27694538374),(1326,542601793734157381156251688),(1329,8949360035687976),(1330,2051487103507484191878),(1331,16383072345223),(1335,13378874560788540),(1336,61179560),(1338,17482581367950),(1339,13378873889699897),(1340,4511996444964884),(1341,34156178102),(1342,32123738283),(1343,16037454372007),(1395,32928516740),(1420,51022955067),(1435,8986886527348377),(1442,23932512403),(1449,13378873080182843),(1451,15348110280749),(1453,32123213455),(1455,8328098127892),(1457,16247773284397),(1461,2310317482807160351),(1465,2310143488586459668),(1472,24206461151824),(1474,53565575),(1478,14821433013202985),(1480,3885349735819536011844),(1493,4265433515727416),(1497,15695473642133),(1499,1182883749944928280141),(1502,30115967007),(1525,4257390680574286350),(1544,17616119867520),(1551,3530186827579677259864),(1554,4265433515728952),(1555,15418974089240),(1556,16386971770940),(1558,10915477798539807),(1563,22007429492272),(1564,13768637633187),(1565,16447756654218),(1566,16248989605436),(1588,15416541864489),(1589,13414050598776880),(1591,11840996278828),(1596,16792295131252),(1600,4367733418503521409),(1601,30115987585),(1605,12006675715223600),(1606,4403828452479785005),(1618,57767572),(1626,4617890172271352362),(1667,31319218341),(1668,17273598334602),(1669,4620286972878451250),(1671,4511425704497870507),(1677,7894105629704243),(1680,47011495),(1683,31870785704),(1684,32529540757),(1685,34157218490),(1687,27017947271),(1691,28502748312),(1692,13414058129642009),(1701,108661),(1709,4512343406452301),(1714,51028194861),(1716,4512343271725148),(1717,9023586199196209),(1720,10280714513697284),(1721,32528492181),(1722,59853357),(1724,30115183736),(1725,32945580204),(1726,13238136269205017),(1728,32944540872),(1731,34418825929),(1732,15489718391438),(1733,16383207117454),(1734,27836912270),(1735,8330919835192),(1736,13973452838538),(1738,213845),(1740,27026076295),(1741,13353362459780),(1743,17273598859435),(1744,31327604873),(1746,17271987721866),(1747,41757838),(1748,16935246204054),(1749,16311526184591),(1750,32946901716),(1751,17209454057099),(1752,25817546809),(1754,27702431825),(1755,6415121025106489),(1756,63530651),(1757,10351220562611727),(1758,12806297311397),(1759,26486067365),(1760,23129574020),(1761,121509),(1762,32932193938),(1764,10351221367918095),(1765,31317905573),(1766,61723304),(1767,25816291471),(1768,61167781),(1769,30646815364),(1770,64313509),(1771,44912805),(1772,46485157),(1773,2310319753507403320),(1774,8354875116201114),(1775,199463),(1776,32932193941),(1777,32928518309),(1778,14664679641753),(1779,16034633436815),(1780,17693045019310),(1781,30645766788),(1783,4241209726855632538),(1784,26268053336635),(1785,1913118077396995599),(1786,193335),(1787,32140282028),(1788,23395376774),(1789,34556714127),(1791,62227115),(1792,28639063705),(1793,34284612289),(1795,33612203679),(1796,24876765327),(1797,64349417),(1798,64349421),(1799,151333),(1800,31871062732),(1801,32931145362),(1802,27425592964),(1803,10386271933336068),(1804,14678217186379796),(1805,25012299413),(1806,31319215759),(1807,20493313791503),(1808,67493568),(1809,16042568016551),(1810,31870771879),(1811,16036111404687),(1812,16106306754186),(1813,4511425704497862283),(1814,125675),(1815,969825696179090625028),(1816,32944540840),(1817,32932195507),(1818,28642218644),(1820,12805221734031),(1821,26130477267009),(1823,16448965925035),(1826,196477),(1828,215893),(1829,213885),(1830,6836921314907270),(1832,26268053337143),(1833,55915673),(1834,211839),(1835,196449),(1836,9024755801114828),(1838,7929841245044377),(1840,26268053337135),(1842,31871062700),(1844,4617890167421950501),(1846,8330919845944),(1847,16042292236455),(1849,8319470992134716),(1851,11795577820454447),(1854,16105367754383),(1855,13272624706380822),(1856,27425576073),(1857,51304791607),(1861,13238136269744696),(1862,193365),(1863,1299467443392221702),(1864,16452052139151),(1865,4511996444964372),(1867,28636704409),(1869,26130612795451),(1871,64346828),(1872,5912986078203382852),(1873,1182775521026990442552),(1874,195393),(1875,7083500592413560869),(1876,53577388),(1877,196465),(1878,34418833561),(1880,4618591518413066812),(1881,34418833624),(1882,13238136266059289),(1883,25013085842),(1884,26268053304887),(1885,4512342859356686),(1887,13484419342954544),(1888,27694538377),(1891,55674485),(1892,17485003862208),(1893,13273320775530556),(1894,6777925769841634857),(1895,59087561),(1896,51304524910),(1897,2273154701721233337481),(1898,4511927725498388),(1899,8670227180917398),(1900,4476745906681912),(1901,23800393865),(1903,67224265),(1905,24070674603),(1907,10281058111080964),(1910,46484105),(1911,51304791670),(1912,100204153),(1913,6903813594526815258),(1915,2002345782588218886),(1916,32945591468),(1918,14045661966473),(1919,4601497697045280410),(1920,4511425704498387076),(1923,31329723048),(1924,13764333998724),(1925,89172505),(1926,16040811909257),(1927,48053902),(1928,23395376777),(1929,4620001234596689965),(1930,27425578628),(1932,4511583450197530),(1933,30655221957),(1935,13238136269746201),(1936,8328091299895),(1939,34150383769),(1940,14868144796296),(1942,55391380),(1943,41759374),(1945,7226149638835332),(1946,28507738309),(1951,16383207118025),(1956,64344776),(1957,17624968786492),(1960,4476745910104120),(1961,7443260248609551898),(1963,591072403952642679733540960),(1966,67224280),(1967,21381065743),(1968,4617925490458523684),(1969,67224217),(1972,13238136269197849),(1973,8425176210956967),(1975,2365785584796439774370),(1976,26130605189691),(1978,27025822361),(1980,31452649643),(1982,59063956),(1983,130177),(1985,2310108438966072888),(1986,4511926107270676),(1989,15146779488402),(1990,55932564),(1993,4511930544058388),(1994,34139075191),(1995,30106267768),(1997,8952248132759136),(1998,8949357888204312),(2001,3735817413582200452),(2002,29979405486),(2003,12006684051421244),(2004,24206461153357),(2005,125635),(2006,32946890917),(2009,4439755275993715350),(2011,32928516757),(2012,125603),(2014,16240626391589),(2015,12393708110520397),(2018,67224277),(2019,31854776485),(2020,23801711241),(2022,15418168782906),(2023,8597646757357077),(2026,8174891812573229),(2028,31326309001),(2029,26268053304879),(2030,24206461153360),(2032,32140282060),(2033,15487834337940),(2035,11439874102266884),(2037,10280714513697289),(2040,32792146453),(2042,15415752863784),(2043,10351839440555526),(2044,9292596612697092),(2045,20218434833935),(2046,10492576929961482),(2049,10351839440555529),(2050,15828877659785),(2052,7893273884278830),(2053,12530342776463),(2055,10492439491008010),(2056,31320526473),(2057,1958964517782580133918),(2058,8385998717784711),(2059,16037454370953),(2061,31317904009),(2062,16036111405223),(2063,16036514058407),(2064,25010198699),(2065,4511999672232468),(2066,11567326368388),(2067,62217387),(2068,8210145443139237),(2069,17475181265439),(2070,31871060141),(2075,59091651),(2076,32808217284),(2077,16799276025964),(2080,99942009),(2081,2310319755393814616),(2083,25140472974),(2085,17077414420),(2086,32140284584),(2087,26267917517371),(2088,26268053302831),(2090,3811562970976408865814),(2093,30256766665),(2095,4476741740692027),(2101,14537478889829919),(2108,7085277397200020),(2109,26887656070),(2116,2254762350482360162346),(2118,4257602202076471341),(2121,13273320775538780),(2124,7507624615810182),(2128,13378873893107777),(2129,26887647849),(2130,13414058129674296),(2135,64072345),(2136,13766487773828),(2137,13767695733380),(2139,12527371316255),(2143,31863169701),(2145,7893822558204441),(2146,4258587777631851652),(2150,27426903684),(2151,31854774916),(2153,16311526185131),(2165,7893822558205471),(2167,8811240487490714),(2168,62232753),(2171,31870785736)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25067,get4 s25067 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25067 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3688731217c98e21740bf06a80bd4dec54245b52473d993691e9c70e1c4924516adf8a36542e31e9810107fc1fe0b885a94ddc50a03a537312992554d9c8c6324536312c92514d3c82e20f89f94d0d1da107533b16c93914ccc32a62b532b12c92314b0c26205e80454aacbae34d526f7229fb5426cc9e2eb8cf235e909932cccb22f58bda567524b68f83ee638492b2828cfa1968929491c89601051f704197a939dc24a33f865a0374d3733c8cae0769ca23f18fca7258e8234a8d3653b8e753a7ca827dc8e9d29bc9aa74f8a6e3a749cb2728965476c0760b0516b0ab82a214551575ee990a0cc9a9d44ed836674852666f4ce73298ce5382ce0a45583de44e515763d8e0a0f598b144ed98a0f499d52e5d96a44e8b9667a513b73483d663148871c387122218041445d3aa445913a0f583f2625513b62e83e662051174ea9f7a0fda1193fec1260f14ff70499c5139bc432649452301c80761484db336c982a660852665b4db336c982e142997136cc53e14398252d8cb1e2d84c9b0cd98e92cac4be47549f72caa009132ddbe23444bf13284d245589f619b867a3269fea058815247691de12f920236591ee47ea0a226088ba72b9f7d326c9f619e866e1bc84ca13491fe7e291da47784be4808d9639b8a3527dd1561bc84ca13491da47889f67e28d96445868612f92023289fb527dc4d247891564698ffa3fd84ca1ba9fea47e89f6365913a47791fe36c8c9944ec4ca1ba84d23fe8ff627d8d962608a02478868612f920247f8cfe3278fbe054913927ddd2e27d515f7e29ec607251571bc91567b186921a08676134915d455c6921a086761349156457c4be47892024778e8645c5157020869219d84d212f91e248091fa7ed8fd23d18152243913a5c08d95454c08647f51472eb91ed44ec8ba47b5137080861527cc9f235a889544bd12e0ca833662d512f672832263951273728a65445d1e247791fe4ec91a5310dda27558c41440c8c62878a653d5ca1233c8d8217d8c9e31b9d9674545c33d59b6e17044f713d912654445ef66099863319979170c5ee17093953a7e0725d98e9d43ed84e43e82920a191c943ed2ae0a291b9412c48a028887a3d7c1320624f573d5932a6db93393d5cf5652d85d65364f571719b6e5304f3321e88d12cbc0ce2cba0053adcabe0cc9ae1276cda62764ea74f88aea4cd4e5f2c19be52adcf6269490a527ad7b65ee8d1a5ec49db22e904a2dd496374f9e9524acf3229545bb16e856123ccdc275647db0058101192ceb665145631399a01151c48271c44f717d91264d0431b2e19df10b6c87a6fd42c72c984920bd423f10b9ff9083cbaa10d831239740d75b889ee27a88f223d820e19284f615f80d65b485465aa9b865bc823e3c48c325bb423f15196aa01d96de23a88f608e81ca14b969d08ec96a253823d083c8f223d84fa5b696e215196aa23a820d085c37a0b0420f1469f5a5bd40d715196aa10385465aa80d66f190fa5a685465aa80d67db969e01282fa0d1836e0dd96ce5b796ee0248b0608396ea1e4892a3799bbe0b6855e15882c65b6420f1518f665aa40d743e85465aa96f6083823a0be83460db83765b396de5bb8ab633382165bb8b065a680925ba80521e48b4a3d58f5e6ef8dee0b685ba035423b151807e5aa420f15196aa08396de0db823a6e596ed08ed69e15196aa08396de0db9b7e5ba890243e896a2538232258894e43e8b361f6969a5ba879223a82064f3420f43e969a5a7804a15196aa23a896a25385ae083823a0c682fa0d183765b396ee0248b062ad8cce3a996ea1d3877a276431b43e969a08385465aa88ea6df96ea24093320c683425b396ee118a05143ec5465aa9f92151840e5aa50e727b9e592eac4362ea454743985465b840670898065414c79241450e75bd88ea32150e331e8c7254d50d72e18bf5433c7ca83d50cb02380d1430d0c25b083e65aa50c30fd83de5bc50bf253a1dd21fdff638f8dfe05b412f221812e21f50bb29c8a762fc50b700b803a06050b34ae88ba4b1487f291896221f89f9424cd824c14f633d890927f8981a14e9861429d0a649b98f1429d2aa4b050933d89fe214a8532607508f2c291f5191c64668747e30d687e1420c4b2493500340a84b240049772eb9219125c11e21e80b212540bb25d80b941fc44677b4737368873541dc43a49150530149c5d411cad2753492733c892533bca1233b47ef01787ed1cac05e1ca500736790513ffc5be7904fc33648fc130ecc3a6b54fb72818fb5259cad225943970f683953e2c6ee3554f6f2e19cc92b2c38e786405b2b280593d6c36680f4c573159c150d2c4860d24efb53a80413bcc40e683441b1069f8d39cc13e6c84d8f4518041353cc9e82a4cef2629d45320cdaa33b4c032699e3d2f8cda23bc4a9335d9ad1297cda28504a372628f5925fcd7e3db496f2849ee1259c05e1cb492b08380d51fbcad242382b11f8c0aa352477f1b080821b346bf2b19ae10e5c42a043a01d) (ReplayFast.packedGroup 6 0x7ae8d5a1aa895e26a89b609c9e6a19da08e1a8811e01c9e1205597ba69f97365cf88d214488766ab864666781ce039417b05e809a1a681dd07dcfa629741df05e809a19d817a02681de594825a59981f672986aa597966a2838cf27789c8a21c41f759995d64f085d62dd41df05e809a09681de72986aa3219ab231c969657f89fe5a341df2dd85de4ce409f2c4809e0b5417b51b91c905cc3ce055410b0f384e1036dd626a7409b0369736093809a7ae8d5a2889ec625789aa26d82720a09e6a01c811e69f9e125088f3205597ba05f898e6ab83ce0428172667817a1b0855e07399ea137840e10582fa6429aaa2b1908e65185861659a4a1419a25073c42e4908d961c6923d05ec68202087b680581e505ccb9e73e410b0938a2209c80727ae895e0a0811e356815626d8f326ab9736508898e05f9ec678497ba26a86921ad8d0673e999e04280e703999e9042d33e1928d9648c923648e40e70f384de10384160be990a6aa827a3018e1e6a79bbe39194fe1b2409b0b180da02686ae0429a8e05c809a07d92ae039908267a84de7ba839249392fe17d93023278fc105cd2da22d90b1026c0e607d810a6a392ae1b0817e7978422215824e02688b64b6410b07d80e6237877a042817a05f9e5e1ab8422215824e026d8025cc973a0a092fe0739f3646689a64a4930249ca09e3f28ee63a0894a026817105ec17e79786ae58395d64f08e8659a417307585d675a8cf615e8b3a1d7410b03981f609386c207e828251a924d039c0e607d810a1ad9a8e0e492ae50d92fd042c0e61ae81f61ad924e077810a3c78262594410b07d86ba039924e1ad88de22681de05c8f1e098817a04242636ab924e170908267a92fe32f9a4a0e183566a781e63019b566aa410b447912257596664f08ca617589a650b8a16421810a3198b4e59741df237876209398020a089f2168994610c843e67a8f4a66740e707d80e607882624b686b60779a8e22d905e415881a42c41df07882621ad80e60939ca679786ba07d973622688de3c789be76b8c9632d82f6077935256441df6519aae79781e610d82aa73e99ea2a684de72681dd4d4d57e56c954e56985ca04241f707d82c72359a8e33692d907dd3521a0869207d9a8e0e4930251c929107dc69209386824c080822f69aae21e98020a081f60b1994610f843266799ea71f83fe1ba943e12f54733a192714d4d2da4bf890e4d48d9551acf1e6ab8bda4c04bdf2f793d5186d1ba48e81664a945c3170861a6924ef75a180865a547231c88ef54f1df8a79a9a7e7b1946a4f14cab32a91fd51bc2f24bf546b0a194651c8c7224ac53c74708d961c691bd4efd3be02193c5519d19e021918d516d1be2cf91cd50dc5f62ddc61269249634fe969658d8e8657f464b109842a10b86490bcc0864b640db03689620bc80da2dd9ec650d80864bf54371a196265a093b257a4b770bc80da7b192da021969658d8b762eb8fa26aa9caa8789d061be860257f53532eb8c6e6aa93526ac42f303682f2258dec650d9aaa25894a50bcc0da7b182f1514cc7a6ac46cb12d99450bcd2da0219af1036c2f203694521b291c9514c0da0bc86ca2d1d2da0219f2d1b2df8a76f9eba256944e6aa8bc687b9cb22d187b62bb86c92d1cbc687b87b62d1541731ba149036d0fa7e294165149dbe47091ce36580da46f54530a1937b4de919d505d0fa454df8a5059dbe79a9151505d2a27e29dbe79a9a7e0219415508db6a2349a8d454cef669f4b6b28594dd0bcd4220bc9f8a76f9e6a69f8b6a4d49ab23658c6e4b7871a4b24b6b76f9aaa25d9aaa67a8c323049a9e6ab8b162d58ae242e848610742f350894520bca1e26aa46cb6a781062da915645442f32889d66257895a76f8a6625d8bae0bc84c61b242f35cd973e0bc8b472d19a9d514d4225139aaa51499ea2f19f8a1ed9dbe79aa1ee0419a9e5ee8b6a2d19d620cf808653954532f19f8a1eda17e12f9dbe87b8106455544f7e29dbe25d87b651381062d999ea5ee9a9e0cf914525dcbb225d544f12f9f8a1ed9dbe50cc1062d9840e455542343e94324c09f9a87886fa508867e49c9d723f19c962dd92d9508c5ae46686ce17f9421383ce0e6f7543350c9aa950fda4a64292fa0ca87e25ee54372eb948d50ccbae4b6542f2eb96513bde02651b47f71fd9c5133ac9b23d98ef633a542b63f850668654234c092924bf91fa2698b426ed4f7b3f28e823de541f33c8cfa58f541b1bb86f26714e9b73b8e99502c4b246b464b6ab864a60053f733399d94f7df662d552373688c6e2628ca617293aa26484b248d53ab172940a2be4fc312c9d7e3f045db29385d9205c07a20549932848991228ca16228533f4d892b1037ccfe03748932218891170c6d217047332848731399c9e6399496b262933d02ec96a02e4eb70138eb50b9c0b20b9459f01e859d3ecc476748410b36681093e7c1422f149933688991291ca123e748a336088a1263ca463ec48a726988a51e7cd9a1e74733)) (q (ReplayFast.packedGroup 6 0x4815667a990a0c8804e20288422129a8e69f8ad21e387ee1c983ce2e58eca37c90ca034980202489ce651415767a9aaa02e99ea6aa990a0fb97ba01383221af8c126ab8e1e391809a05598020e5999e12194f9055d90a67a83ee5ad84966679946109849a481409b0548013026801208f817a018815508fdb8605e823e6a380620989c2a2e588ba486426305e823e6a3990a67a82ea0f38c266ab82620bea099098c2621de9fb269f88ba1fb423f64299ea2f18a523bb9a9e0c9889a2e983ce102999e08f9aae3c788de600877a1ee842a0439a7e0a7872a1fb8e1e28097023918f3e0eb8ede2e0882108fceee3079a9d055c4163e7815505ee1e26e199ea05e9a8e08f82eb30f9a9d08fd9ea2b59fc26a381cf3099aad05ed7ba67a990a294817a6a788de1de81ce3ad83ce2e59c2a049a04e20a801601c9866608854e6ac869670941cf0c8804e38a8dee4328c1e6008f1e6ab417b64299ea2b5817a0f381cd05ec59e69f8ad229488de1de889a0c8804e2e99fd61ca87ee3878e2a28097026ef8e4637b8f3e4328ede60088223c787ea6ab823e2ea999e651847e8134013026801205e9dda0189aaa5cd973e64282ea0be85926a7832e0c29a4a651822276d80aa089822a53285826084593294990a1649a8e0be80625cd9fb269f881209887ce3039aae22b943e4b4822276b8c566ac8fe66a545930be80625cd973e3bb9a9e0cb830a69299460889db602a822a04094ca1eb857b16489790badaaa018a19a66783e2294857a6a3864a7ec9a7e0ba877a098457b018a19a66783e23bb9a9e23787ba69f857a18642c308881021eb87c634c417b6aa99ea004809a05e82c202e42eb20487ed0b0c7ca118417b0ba82626a34013004807605e840e0b087530be9b810b0d7ba6aa8ef26a7840e01da19a055999e0478b7a60082c26ec994610f8bb63d99a7d0b0d1d60d18e5e651417b00480765ee809a67a817a0be833e0b09a9d1c8c3ce6e8417b67a9aaa05e84611b2daaa6a78c3267a417b67a9aaa05e80b910bc8124ae417b67a80765ee8a521679a7e01488de1de842e60090ca3798e460e5817910bca525ee88de1f087aa1de859e69f805201d8f1e6ab8182651835238e41830248e322ea417b1d5999d004d7ba6aa809a642801267a817a11880ba01383ee0c8827a38a8dee1de90ca600811e3878e4629497325ce889a1679a7e1fb872a281880e26097023ce8f423b98f1e6ab8182667823e10b81167a983a9060cb3601383ee0c8827a38a8dee1de90ca6008e1e6ef97365cf8baa6518b2202c847e6f381827138b521a081fa4f7933e3258ea105ec09a0048179118cc326a7417b02682ea67a9aaa02ecc366a3401364297ba6aa80ba0f8999e00491560c1832a6519a4a1148f59004daaa64280ba0f8999e04983ce61d9aae294817a1189a8e00485df3019a9d004e19a01e9a7e1de812661d9aae1ea88d61778e7281084da225867600445df116845260099467fd904638d44630f8999e04983ce61d8c0e6ab417b294817a2379a8d05ec12661d9aae3039aa902ed90a5ee804e29485de6a380ba09e817a38a859e37b9a9e118877a3019aae3c790ca60044636a382eb29488dd02ed90a5ee97365cf82fa45583060ca994669288d62378b2278380ba1d8897a16484620ba417b69f9a8e29497ba237877a05e9a9e747808e6008f1e186cc066ab417b747808e0248179177d90a5ee85de69f861a0be91560c18ade6518b222d6461b22697ba013827a38a8dee1868ade192cc2e6a7461b01e97ba78d87521de89ae034808a0238092600994670e84661f794a1177d90a5ee878e20487ee0be91560c1832a6519a4a3038b226ab846a80e858271893f1170c3ce3d945a32bb841229a45970f39f9115ecf1e1f89802651830a1288e1e0ac43b70f3a19d0b1c78a1c9426322e82610a0c3ce2f1426322f92b9073cbc22e48b9505ed80270e9945039d7ba64291560c18ad62d79945026c17a02680e60738bc66aa826213880ee67a42637b1944d073c1ce0989dbe0a099ea7b181065ee82c60c883120cf990a6519a9e2bb9cdd0b1c2827b18106288825a5cd973e6ee9c222099a9e75891e90a0d9ea0ed8281098c1ce0ed8422188841666783ce7b19aaa0ea8e4e3899dbe0f381065ee840e642827a2d99155073dec607384d667a8bc603b944e6aa41cf7b18a2209681ce67a826276f81065ee97365cf9bba70888266a79d620cf91e9098c26207399ea0a0dec66aa9dbe04197ba451833e4d09a9d098c40a07399ea7b19aaa76f82621019909098c1065ee832245141cf7b184de76f943212f40e705e809a098867207380e6454426305e82620a08d561be428309899ea026817a0399ec60b191ba4cf93be24f92a1098c09a05e80e628882820b182620b1809a05e82820399f8a79a872269f42c702681ce05e40db0dc837603642831348bc625d9aa9098ca5a063861a60041cf03981cd077cbde4c441cf76f93c5039dec6288825a) (ReplayFast.packedGroup 6 0x1a6861107dccf232781f62f845134b8808647444e336584b72848871128d19e0a191cd126d2ca032919d125d46645b449322e92a1123c58e15e446b09386c5118c0223d3445300584ed069c126740414705181a50d4c3521f2806a858442b2b282222c742c70b18e91109c8da53388dd106cc1630a9aa1105d97668f83e263840070018413366840b36992fd0f0c3c23aa99390f0c3c20c192d663843c35d883025e743bf02c8f5d0ebc0b252843270c99a910ead7625ec83e25e043970d798ce14298190d7c50614d98410bbc2ee6a1434b35b8bfe6cf432763e83e2663431f5f483e25f742ef66283e263d42eb36890910b4cd9a4ac42cb0f383bd07bca4e24c41e707b9b4d073c1e6073405b3b080590b1c2c65f784265f642c710a8e6d0b0dec62888f62429826a0669f8a7c542bf01aa0490a7deba26a8c8509ec9562568b327b740f72c680f5098dec676f8105097d34a80495b508fc6b643e421f39184b5079cda236b92fd073d2b236792ad069dc9a799411b0fb9a91045c0aa01882c1036c4367fb40bb2c08b0a64f409b28b8241022c2aa3439a11019da1a147985d004c47a3d64007001809a019808a16884122bb97ba6839a9e00482fa0c782be651800e35240130018066022801216897ba202884a3bc841a69f9a9e0d1836e0368aba014848e6519a4a3ae8ec63b280922c18c59022c09a0018066004990a02282fa02e97ba1f899460c2a09a6a740e7018822102ed90a2e180c60c1915603999462c59c3a6c69ed5022c0660268006004808a5ee811666787e2651990a10580ba6008f6e6a78b06069825e6dd40bb1058b8611d9e22250869242e8bbd022d90a019801202e99460229a8e024804e202884a69f8ad21e38ecd045c0660268006117a04d02ed90a02680662e18006004846a2c990d62fc87f2022888a0bb82f60d5869e692853a14d85066ac98666f09a25022c11a019c09a00180126aa80666a780ba6428076103875202e990a103808a7e497b9022c0ba642840e202808a65181ce045999e202883a69f905210f980211d8fb21448692136408b031846a2c983460bb9b7e0229a7e758848e0149fcd02ec11666783e202e97ba1f899460c287e26518b06045999e0f88b7a6f9980211d80a2528887a073cc2e6a340bb2028eb638a8ec61239a7e30b883a6a34067026800600480ba6518b166aa880a3bc990a045999e2de83e207382fa50f83065ee9c1260080960438f3639380661ef9a7d019c05e01941cf3bc990a045999e0f88ac62c581ce60084a2387827a0ac97ba69f838a1ef41cf3bc990a11d81e6692817a5ee838a073417b0139fd638a8dee05e41e70e181cf2ca84dd05ec0927fc41171178b9a04540bb0268006004846a0d78152135409b0049aae026817a001809a0b280b905ec17a6a741a72af880a210884a6a39a7e01782c502edaae02e9a9e026801205ec8423069a8d02ed90a02e809a6ab8006004880a2b59c4a651817a07988422129a8e69f81ce5ee821e0e28c9206984d64be846e600885a47c41cf2b4805e0c180921e39c2e7fb41a71ba84e105ec09a02e8b9273240673b082961bf896600288fa06581a6019986502ec09a1058005026c0060049aaa02683ce02e817a66783e27b0417b28b83ce04997365cf845609040bb6ab9aaa00180ba3bc85dd02ed7ba6ab9aaa642823e65185de6ab8b0a0c19aaa02683e266783ce00480ba6009ff638d81ce69f883a05e41cf3af9aaa2b182962dc880a1bf89663c888fa31a8c526d69ab102ec006004973e5cd81ce1168e7202e91c5073c45a04981cd02ec45a02e423f6aa990a6ab85de02683ce6aa83e2667812600184520f08a8629d9c45073c846090409b6ab9aaa02685dd045c4027bc409b0268ef2001409b6aa9aae001809a5ee811605ecc0e6a341170e29b41026d90a2b19aae0018012026999e045994607980920c18b0a42582d5045c04e2b1880a70e835e6009c3e3938ec23039a8e20e9a7e259872631e877a1669ab1026cac600180125cd973e100809a65183067f58e1e6efa0067fd8c0e10898026a380bb39c9c7220f8645026c006100835e11491d680e832a08f400705e9a8e0019a9e30f99e9001c0ba05e9a8e67a82ea6428006073809a0f38f6d026c012026800607399ea04599460bf8b16202884a69f87ee1de892d045cb160da8115073c17a6a381ce67a423f1619a4905ec11a001c0061b24117124a009040c3ce6e0400700180bb3c48099027c0a204040076aa99ea02e9aaa67a809a004880a20e9a7e118990a0179aaa67a83ee5cc973a2cd815665182fe1af87ee2728e1e2619bbe3918c126ab817a667841e10991d6807809e0e380060459a4905ec89a03197325ce8126412980210c80966e4809e0b48b0e1e68ed23c6856e0d29a25055c0aa0da90cd026c09a6e18155046c842004409b6aa815667a809a6e88461045cac23878e2a6ef8e463b182d280783aa1cb856a15981160468a1233e89e1055d7ba))) (q (q (ReplayFast.packedGroup 6 0xe49f3a73693ad155c68216b860a243869236686ee32185de5318c726ac94ba196896a53440eb0be802a1a080ea18544af49692924a188ba33940eb243808236686ee1ba8c8631c84ae67f402b155802a17f91fe203855600a85fe18087da03a8d727e29dbe0988c8612692966a5857103ac60246780ea4a581d64bd480f155802a1809f2d155cd9a155457319697b5155c572269855600a85fe18087da16b880e70188e2251935e48049472d0865a2698a526ed851276781062d992ce03297ad238c9aa2698a5246d929a0218c727a892862f58f064a2480f1f6802a17f8572203885f0758d95203d1e23659a967b49d1a785457315580ea00a87da17f860215785ae3658952460865a33e8945155c02a1558d9a1f6860217f85722039462504865a2ba8152523480f1f6860217f889615cdf9a3678c724019a727fa455700a85fe18087da15593ae19681523a9455716b87da00a860217f9f9a3678c7240188e27fa41d733e885d00ac57200a80eb1bb9f8900ac02a03a9f2d00ac57203a87da16b802a0759c062f2889a15585ae269935e49e45577e28d7226a8a5228a937e4c2939a0219be24e18fca76783a24e041d700a91b203a880e00ac57228a80ea1f6897226689ae10281d67e28d7270189aa32985ae3008c723e08e6a72591b6139865a517855674d9a22068820628594f65e6802a52549af70187da26993b25019299266c5727e28d7270180ea1f685ae266930e24e931d266c5727e28d727018a5203a87da02193b24e893b67679406267939d25cc9721f6888d25cc0ea1f685ae186cca66c79f9915cda6e03ac0ea857914272981be7dc9f562bc81520529e3612dda5e6cd40eb48580e9102dc3615c40eb10287da26684b668d94a65a3865a0928a1231e844e03a44b708084b6196844d12dc5ae186897257d8b4233e865a12d461b329865a4ec861a526499b51896361af8152589440b18285ae26689ae49d840a273ca0a47389cb0929a9678c49af1048ffe24b91dd266c7da36992961f6925a1f681522658a263e48f467d49285263cdc600149777dc9169217c65a2174453114914925cc97217f860a4e449734cd860252f495345c860247749474678d9a2d084b524fc65a514493b517893a4d7493334897c124bd00631c88e35c68fad223d29287591c9208c98a23847e723e9a964b78bae5b947db19b87e61f69216185481b20692791f9c67619c866e19e87e628b8a2a20887da16b888e249d4a652a896a526488f097811203d88273bd882622348bf4fe931602193e1223d5fe25a95f51f9c8221f6867a19b8152652811244d87e5044c11222247e747281a216b825e1f981a216b8616058825e03d882622395fd1f9d3fe58096960588ca62b996921f98e7d1fac7ea4bf489705482022d1425f56c825e4bc488f7cd8b8d222ccaa504482319c867619b882121cc28a46c482321c87da16b8616058888a2238822530488f35f9d063f28ee647f8996289488b16b888a2089275222cd7e16b887a4948826473487b25a8d9521cc7da185816221c867a480487319e927a03d881b47493064958d966169bea28d47fb1fe8c8649d92326a592662068bae69399f9212cc9e30048473278cf235d8c6e8499d1520ac99650148270768f7a7414823265935d206cb4212b99f1203e16e49c47fb12b92311f6cf8a1f6457b473857a4b747f746c808649947db18286767cb87da19e8b191f6c6761f647ef265935e4c747e3265940681547db19e860a17f87da1f894a6512931a52b8a0a2668cf232b815252488ba3ef47e31f685fe182867a1f8969657f81525a0857b2eb85791f8c1520a294024e593e628292a91f6c60a19e85ae1f687e24c594aa1fac9a64d747e331c892647447db17f860a19e85ae1f880861f689a64c0940605495e91f6c5ae17f860a1f687e3054828a7ce839273647df3299cfe28947db02181524f847c742d8ef91f0cb3e5c88f41009c0261f6479f329879d1ebcc6e60f47ab2cd8ce11e6d41a692478f2f69da11d8d29682592991d7d1e24778ffe47f47574e98ffe4fa452b4b99a4911fd3064a59d7249d42432548241118c5ea11843631fe87f5045c362045406f01b8c4d0efcd923f0435f14a835d0ebc47e0ef434f11983ad0afc34e0af40e70e080e51d4ca1a29b412f04b888d1cbcd7a310444f35c8005091c3a633f84a62f69fb63f18fce3a38e5a275844e0919ebd1cacbb212a8c451b2c24a3ee46c7366919d090c94e0909b3e6d7456f3c2856d1afcd9a021456b35e85691a5ca161c6898631e9f4e241464b3668d7a500461b31b8a127458fa65a945df2848d95118c9a6284846107cca4207c402b3ea9c6a00a80fd118c1aa7858e0602f40a727f8d9500ac0a602b9b51003c00e00b8971003c972118800e00a80a207945a32cf8945163c58e461459b28e9321164cd96068a095163c5ea4ac458326e9e5112dd41612d457b2858d3515bd21a3f591a915acbae2da456745f828646c451f) (ReplayFast.packedGroup 6 0x2780f503ac15202186820bc80ea054808600a8682027866e0449d2e28282360a291c246f91d206c91b508dd18a46391a246081b322c8759044ca0a2658d9631b81b233c8c9e77887da2a48fbe3f19b2a241878a10b40eb05480861a082f20218682027866e03a81120a291d220a91b5044d18220a91a103ac996021809e19b802a07a9c0226f82360688d9621a8761027c686021c0ea49d802a0218a2205080ea04481521a2824e09c814a027869249e819f26985ea4d7409f02790de4369cba4e5409f067809e4e082ce4e18ed64e3419f1a48a2282d819e4e293864269399044c0ea0448d9a49d411303a927602180ea29481521fd40eb03a86927bf8086288814203a81520938272052811212b82ce09781a21a493064b28d9633c89a21f944af0978a221a4815282d867650793064b792ee32b9ab5097ca220938272068814a054814232985d67c9825e36582cf81b8bca3a781b618588d1097ca221a4815282d867626985d6329825e0b3909a3a192890b3ce864a1425f4b89f064a6411302180ea052868a00a8112097809e467425f288a0b6067919d044c08603a8ca6044409f26e9ec6176809d044ca22052824e1a28692054802a290825e19d88ee04482ce0279ec50b3d17a463918a2f68bae2cf88b61cb409f797858272e86f261c809d097ca2282d8042044819e463909a464419f4319e5d044c692468906e72e40eb0218a5212d81520b384be03a9efe294847e12b825d03ac02a2949c061a38dc276f80ea0448806203819e4ae86be4b2411303a85ce1ed8b6600a8112698a1464b242cf05484b600a8086294874a7b180361778d7211f8cf27418fc672582ce6a58bae34a42cf35c82ce47044bf1b1849512dc0862888a5219e81526529efe068847e12d84967418fc67259b2a3b78cf232b8a2212f8a162eb976e34a8c661348d9631b890a4bba0b64b244d326a8bca247889a20744bf12b92dd12dd94a0688162365a09615e447f1449305114ce764a443930e49ca50b3ce764a141b34b88fb64b3419f0be85ce03282ce04197723d48e428058ee1044c02a03a87b617380ca47d40eb00a84be1be4087044808628a80ea0678a4e054824e050827219d814a06d869203d88ee020896206c941e097960643695ee0799f4618995f1097d3063a1929506cd08a4e5940224493e60799f463788755067c19e03ac11206c86761a480f603a825e86187ea4c0425f4e493fe4eb85be24e41b306c8b1a097927209781b2114847e52a84af26985d64d7447f114825e22544530978112114425f11f8872097447f06c847e0a285d6265935e474447f06c811211f85be1fb447f04487e206cc1b219e84b5114c15222f41b306c887206c825f044917d06cc11206c85d619e861906cc11219e8ffe460419f0449f2d021c11200a819e06c84d237180f60218676097847e32193266a59a7506cc19e044802a1be8d7206c8676174825f180896106cc112067802a1be8d72021c152097873a0219f2d067c19e00a867a06c419f00a86fa19e869235c815212d84ae114411300a811206784d21be8d7216d857217986025a595fe5a396363289d05180cc8631c9f3617786021969d366918fa216f9caa7779601180d63a223896a58b45e700a84d216d86fa35c85d303a847f1809a9611f935a4a540eb03a927a20a925903acffe03a45b70549bc915cc69204484b61a4802a06784d21be8d720448572114ca0a1144573044815212bc99612b9266496865a27644af31c8ca63ff85be15c419f00a8152174819e04481b1114d1ce49d89ca4a541b3321840e238419f00a819e1a38dc61be419f00a81120529f4a05485d232184ae1b3824e79781e204788e20a89bd61148a7629f9a56067822e08e826e06c860a27e419f0289c9a06744af32186fa35c869212b888a16d98d26748c7231e968d174e15e3c09ca67dc9f560e444af1be869235c86021d787fa12b89ce4a544af2d085d224b84ad044c02a054816219d81121ed867a35c825e1798739021dde23f28ee61f780865118a3652647df57a8a3636545e7365927250392fd097cd966a58602321825e46c91ce47485be21e425f260825e33c89463f18fd26ca9c963d18f2e34a8a5620492de5019265097c98249e93060768c7616f9f9e1f7411319c8676058815219e80f604485de6a58d96206898233c89463f18fca3f49b2a7258ee63d18f2e34a970220491ee4b79d9a499411304485b6249882609745b717985b657f49477419de249d481b20692010f2ce0e0f248e34299c363d8488f57285be58d482b8209005203cd9a473480736692511f6cc9e31ba0851cecef652a46177d181e5182d2c220146032808d9517fd29a4a5928636180850bcc2f247245735d59285155c9a64d7851112dc88e4bf439306f873a12d40eb4a5882a4a6402b0e4802a1f680ea1a4898e196929503ac0ea0e4c02a48586823e2861503ac7da00a815203a85561a085ae1a4898e1968392269935e4a64393)) (q (ReplayFast.packedGroup 6 0x69021050ca0a26581f5006c41e405801a05089760e8842f06f81a233e9d26365441f03f801a05083960968a522a982a22a082ae0e89ca63238dce4fc43a30e88019054c15202143a30a48fdd050cdae006c01a00f81420e890a21aa86b643d90d21cd91610e8c5424584143006803600f80fe0a882ae7dc90a618480360e8828605043a31ad8fe90e5cd0a330401b03f801a408403f03f9021006d05641b801a03f803e0e59e4e41e439706790a900fc28600f4143150908900fd05603f86323f7401b00f801a7be915e03f8dc9027c09e0e54113107911602140ff00a845e2a982aa0a882ae044814244580fe1bb9c1a42940ff00a80fe1174143044802a11786f203fc66a03f41132a982a22a082ae04486ea4298c8e1bc9f89044c02a1178a9e0aa82a22a08bbe44540ff00a845e0aa82a20ab844e6429a266678b9614183d21ba8799010c6f20b3402300782f600880b2079403b050808500bdd723f18e8e00a845e19584e618a83a6020401f007a06e417801e1c29142384902a00b801e81b905d00bc02e007870a4508a5210b402f0078a2a2a68aa219d86923459c0d007c47636a9d8e010811200e9ec6007802e2888a5a03f8a7e2a38b562a88c7e1c29ace5f29abe1e4903500ec03a1228a7e2a6a05900ec1120108a9a36383a217e88ca00e9bd222143a311d86d237281123638aa229f8c7e01087d20e884ba44f8bae38091066a9865243a44bb0448d8e11d86d237283a244184761c284ba1948bae7399a7a1c6915912ed0fe3b590f10e8ca7e04480421f484762a88c7e0e8914e44c8b3e6a6865244190ed122dd520448a9a29f8bbe363447711d8bee044447711d936e44a447711d848a12e84f644444bb04480422a68a7e2878d8e2318bbe00a9125122c112010870e12e9366359848912ec4ba11d81122a88a7e31f8a9a4448bba00a8dc242b9ad912ec47635c848a366914d122c4ba0444477202856e00e84f612f403b29f8a9a2ee8112010870a007871200e87d62329b121f4888611d848a538837e862456f29f880a2a68bba0448aa231f80421c284f612f8bae1f587d240094e20e299f912fd12a4468ed6442411312f8dd229f81122a68bba6418aa231f9d8e6b68bae40f43a331c914d044ca9a29f880276384be37499062a88a7e31f9ada0078a7e05480860e899fe136811266e83e26e9992112fc4be14491661e0802a2a88a7e31f80422a68a8e13d8bbe4ba88c27ab451300a8bb211744bf00a84be117856e3718a9a29f8bbe2a88c7e2ec851115bc02a2a68a7e2ef84be11784f64ba8786226906a28289962958f3e7259aca407455733399f9144dd8e6b644f700a9d5112fcaa229f8a9a2aa8a8e64044bb440804112bc4ae1b686de68f44af67786d6673442f5de8ff10e8c4ba40a408748a83a210b808648b86b648286aa3ff920d117c08648b842e1a0845e0e8920a4838ffe48a445f1aa842f02183a246a922e0a3921210b867a483442f0e891aa48a808648b828e4848ffe3bf40df17a8c723e140870e880860a284be4848f0a46a868219d84ae482408745d842e36584be4849c0248284be484842e3658162700845e076920e0928f0a4839d723f28e8232b842e36581be8578a2a33a9c6613980de021857512fc3a20a4828e45d845f46a842e2438d9510bc42e12f84f6509442f10b869a117442f48a851210b921214be09e3f19c961cc451354884f710b92120e884d32608a0207d44bf10b92120a383a112dcf423b98f3e7258f3a72a87ad10bc42e117d20a48a83a2260940510bc3a219b922a20a920d0e8c3a24898f6a261899e2688d9610b93550e8cf0a48a92260e88f6a117922e2cf87d912bce86483447f284898a07d445f489845e484847e00d98dd11fc03628886aa09386b609c84f6068922a3c283a204a9f0a7249506118cfae1cc445f48980367018dc219e8d963da8f0a4388c8624f9346548846217a80ca18d8d5647543a336583a22f29f8a2868a4223a824e233827245d81c64438d5e067922d0e8cd9610b89aa2868f0a3da9f8a2f2889a1178f0646a9176487854217a92120e88dc222a922d117ca5215b442f06f8f6a0d7877a3dd435f2f2883a27742f30fc83da663999a33399750b3de260b3991e0f998a10b3c3de0fd99b5097c3e65f34237810911506cd24a6714113117845a1e940f719685b903ac76e242409f06180870d7852e140981100ac0861a19efe00a809e02186861a091ce06791d1027c02a021809e19f8a521a0866e1a1815217f847e03a925204492dd03ac5ea155402b0278142021802a19f8a521a0866e1a187c603a80f67f19c020688d961d8815211fa0964b792ca196869503dd19e46091a24628c7226785a103aca521a09d9e11f84be7f1874a6cc81a23659c9a8259061027c09e03a80861a091cd027c0f602780ea4bf411333c865a4a39cc1027c28a02780ea021802a46793067008cf219b92960928d962828c866a5865a53c937669140eb03a80f7) (ReplayFast.packedGroup 6 0x8ec01e1509025053c01e409814e3f885f6368905a1bf8d423278dca33b85a9053c01e18c9059007d05a419814e40386823fb86be366903a007907219b8036701901a2178fe1007d06676790322678d9a1a08fee28f8fda2398702327801e3f881d22528fca22a8d521d09041007c01e1649fc5053d05a1bf88e61c08a22419823a365898a05390721a488f23708fee3f89dbe3568a3e22990322268ed2750414f416906608e8d9626288e61c08d8605396d63fb414f4198d8608e8d9626288e61c08676053901a1668fe108ed0663f688e61c09c0600790727bf8fe226996d61668fee19d9019072c40e16585be08e807623a88f607290e516fc40e0db89e627b807e09c44871139ab111ec5d200a43d316f80290f3c6423d8408742e80850edc3b617043430d087950c6c6f200a847a1b182822108e0a18a8b8a1d884860c683d25ab83ce1b79c6a6c09faa30f8c1a40499e20f798bd1b1c6f200a83d25ab847a1bb802a3d890a609b83ce3189221190d2224294487213828111ec6f204440ff23580fd11dc75e28887b50c7ca766ba42ef1b589f9030c95625780c1097d7d60c783f609740ff03f82ee11d83e60fd988d11dd9a20f7990d0f1d75a0f99769097c25e5f540f300a80f209083c61bd82820fa861a288807a01c89de65286410f1c0f200a84762889eba76f8d5a0fb895623483c60fa44771ba82410f1c02a11d845e12184821ff424300a8282044861a0498a2201e80721eb89de65283c62a58c8a6dc851503cc02a16b82422888282044845e186847629d8a861f1867e11e80f24c942431bc8241190c7862a58c8a2ad44771cb825a1eb43271cb8325090c2420fbc28200a424300a82421339dbe2d984560c9c32633482cd090c2420fb4033195864600c424300a8a220909eb90fbc02a0b38cd23329dbe7b19f8a0c983ee7a4991a0f983f662743ef00a85ea79a83aa08485120fb9a790c9c4760c942431eb8642090452b1d680290eec52a4b99a3a3319a4500cc6561b19c560ee401700c801605c47c7018807208b462700a862608d47b7139827113dc4a619383a613d47af09c807218646db1bc9c410e4cd7a0e4456f35d884912fca1221143630d8802910ac2a615b44171b680290abc2ae31784bd053c14e7b1424736482450e3c38e10a43ef365918e1c69189059d2ee473816649443eb10583ea62183f665f43eb0f783e663a43e30f896b25b083f25ae43e30f883ea0fd97050f8d7260fb96fd035d0c203597260f896b91e9c9ea1e989325f247a73478d265f140276c58026224455715593ed1e6c7a61eb879a5d747af0fb83f25d847a75e4976a0fa97b11e6c3f65e243b32df810e0ec456f04780b2011450744b879a0cc98a906ec1ba1418f9a15b479b0cf912d127c586127841d161c8ba4ab449f12781ee39e8491127d65239e81ef4ab88ae4a941c7161849d02dc1c623a855607980b607b42df319a15e0b745cf00a85ce1be45c317088511e2c84235645bb7be81fa6d381b6071811e6d480b601143cf0f385b91e1c3ce3fe409b0f38099021c3ce6fb402b00a80851e0c3ce78a42430f382411dbc3ce6e747630f389c51d7c3ce5c2434b0f38349069c3ce06943630f38361022c3ce022475b0f392451d5d342021474b0f393691cec3ce6ea472f0f3a041151c3ce151431b0f3831903bc3ce03b407f0f3807d1c4c3ce443470f0f38a691c2c3ce25046df0f39af51b6c3ce71446d70f39a111b1c3ce6cf46970f39c71195c3ce39c46370f395cd18ac3ce77c46270f3a1a5186c3ce70a46170f3a035183c3ce80b460b0f39b95180c3ce71f45ff0f396b517ec3ce7db45eb0f39df9179c3ce77145df0f38e15176c3ce6de45d70f39b49174c3ce6e944071018085103c40e021414b05280850ffc3fe021440310080850aec3ce0ae44d70f384d50eec3ce0ee44db0f384d90f1c3ce0f144c71318085081c06201c97b2081985d13dc3ce81099510d7c632374414f1a4801a13d8dc5051c14e051401f857914206f801e0d7932d0f4c0d617483d60f496b9174d6fe0f796b1173c5521bb83ce49185bf19a800516ec07209a8836780449b12691fd16dda3e3339a91122c48a16d83e63e393f667145b7659994e3339959087dbbe087409b049809a5c245a329d845d15ec44e6aa457709b8ee90e4c3927ed89d2413439349b8861007c01e0e445730079f4507cc01e07c4147007814509ec01e09e408b007808907bc01e07b41e700781e515bc01e1834557007a131149c01e79945070079c9913dc01e72e44e70079b3512fc01e2ab40470078045037cc9e33c866a03744bb0f5a111122d9ee15599cd11dc47664483de66944770fd83e6624411b11d98fa04699d911dc4760fa83f667b447764483f262d445f00a8ff508dc02a08d845d010c11200a8042117441f3e592ad0e8c40e0d182b907dc1f60e89a0a1499a690e8c1f614f850a68c41f761a9846143985503fccda03f88ae4b640ff33692d1006c0fe)))) (q (q (q (ReplayFast.packedGroup 6 0x1e18a9619f84f1070dc5a1e141bf07381f502bc1ea23a81be28a914274b89b259b81c2181823202b82e1073c1ce0f68db1091c38204240c337080c108fcc724ea41cf073913907bc34214141cf073853e14299c1073d83a1439831053c2a20aa811103dc8420a040df497819203780362889b62184808605386aa49f840a03d414f4ac8ca636681924ac803602189a631c8a5233787663e09c9605341930648632037c0de4ac419302192b206792b503aca0e03a416305890f9037c1ce4ab80de49f819210b819203782464a88a2e07392ae26581ee365a15e71a8922319825507bc8fa037927e37481ce165419331c80de49f92ae163865a3ff9db2497823e4ad40df07b8c8628a819228a81ee096827202192ae408891643e86aa1a692b653d80de00e80b507bc1ee365a15e09741ef37481ce31c974e5d292ae282899609e81a20b281ee29542cb3cf8f4212d9b2a3b992b6241869e1c5925e3299afa33d879e3378cd602191e64a785ae1ea41ef4ab81ee107849e1249b1a05485fe1c299ba67f83d6121427b09692ae5afa09607b84924ad87f228b9dfd097cc7237481ce1639a7614790f9095c41e4a787161f09fb9091cbae366927e09186324ab85862658929091cbae366927e02189a609192ae1618929091cbae2028d9a49f8a521d982563659f8a0918dc9095ccfa427a045091d27e0219efa1ad81b613b861203d925d03ee02a03e423701d8781032c0ca4b3420b0ea83c60fd83de5e140cb48080ca02141fb19992b1072c292086418711d8029059dec676f8499030c1661ba80c1059c166063818619e868e08d418f01d8479059c0c21ba80c200a816614a8076040c552040416729d81861178111035c49a1e940c30fe80360308a7607e81861a381ca00a83ea29e867a03583262b68ab5035c1ca1a381860308a7607e869200a80d62878a66231818e059825d035c68e00a86fa0308a7229d81fa061868607284d60359f8a29e867a1a48a4a1d780162889eba76f8d5a0bd9bf213f895617a88d227c839a17c8a8a14841cb00d80760309f8a1a1868e0618a7607e867a1a4802a2888d5a072817200582567c541cb2b88af629d8a7200a88c62fd818e176820a072816660197f614c97f1072c3ba07283e617b99aa33299ad082c02a08283ba0729a160f9851a1409981082c18e059820a091980e14697ed091cd223059809082d7fe5fe8d1a60041fb19e802a1a382c9061c78a0fb40c300686fa0618a1e07e80c20e88ef209e9d65030cd6a03041cb0728eda69a8cc669641cb0729ada3339ac5072ccd23329ac1030c18607e802a1c381ca2878692292868e7598a661358fb20d180c201d84e61c441fb0618a1e07e869200a868e29988c6210818e0b3825e3668165061deba253895e26d89ba26a8186082802a1a386863568a4a234875e17a84d62fa82f64f78399082c67a35b86863408c7e23841870619eb907ec67a00a86021a38349061c94e00a8a4a0e88ef201d827a05c8a2235a8121027c09e06141af2e68b86044414f0828151021c1ae461814e46880861ae937906bc14e468868e021414f053918600a866a053918600a8bb2053918600b808606b8fa272a81fa4609d7219f917d07ec086053867246141af00b8d2e31c919d053c14e45f81fa4de414f18b8fce3dc814e086919a28886d235081ae4648bd644981522268c8106bca221b488c6449414f00b821a463866215a8fa272a862e45f81fa125408745e8246468802e0e49186086919a28881ae2f680e23f38f72021918e2eb814e31240870e4918609191a206b917a2f6815219984da2ec99e202199dd0e4c246468802e45e802a12a919a4678c9e2f683921e391823f386763dc84961ca9d9e2cf918912ac02a19a919e09191a28208c7225f424709184aa1a4918512ad19e09186aa09191821cd86b645f4247091802a4de9185091d17a12a82450fec95a7ae424745b917a09191821b28e963959182197917a0e98bb20fe42474de867a46141fb00b81fa1ab869a45e91827ed82463f181527259632463421b0868142467423b1348d95086c6d2294802e350821a08e890e1a68d9611f8dce1659295011c0a20114597321893d08ec28e05091cd086c28e282823a46c862e3f19c960869c7508ec90e365814227f9275076c5ca25a402f3509efd007d0661669026165907200b801e28c88e61c18d8a08e8d9628081da16a866e40645ab0928cfe7799be1076c01e08e8d961659072362899600b870240381da3538f7e28d423b1659072327801e3628996166902608e802e28c88e61c09c0240381da3758fd20589d72406459b00b828e007459700b801e165828e409459719e901a007906600a823a00b88e61c18a0a367a0d61978fa208696a508ec02e007828a3f8402f3fb906600b90721658692409402f419801e3628fee00b8142409402f1a0900e19d802e406401f0079065053c89a449401f0539072007902608e8fee165c6b640386aa1cd9019) (ReplayFast.packedGroup 6 0x23843a2f380963878e226ef8e6203684c265082f200484ad025ceb60ac9a921679a79019c11668f401700299de005801f3099a85005c00a2f38016007836a0bc401f00582fa018800a044812667797fa63f8bce5c9972a65080960368e3638880e605c8a2e20b8032191801e09a825275b8065039c2b269e859e0bc4017018800a67797fa63f801665080960bf80da38d8e2203982b269e87ba2058105039d8fe00299de65082fe5fe80960368e363af8112049814e2f397265ca817203b80422028a2e20b9a7a0178ad200c8726139877a0088425005c00a2f381560bc400b5fe98fe5c9972a00297b20188016100999270f8e4e3898dda0399a8604080fe650815685981166a487ba68f8abe69e832e0179ae1040c2fa0d6810103fdff60c29b426a440e700297b2005840266497fa70f8c1a6a4838a3938dda2f380d201898fe5c9972a13780e62c8a02285987b21f3848e718a075039d7fa5c9972a6509ff60c09a3e0398aca344858a76940172f3800a5ec80d204280160e29851034c6f204f9aaa0e28165005c00a5ec97fa63f8296183810a0919a920be835a68f8abe2c099427fd8e36392801e06980161d7999201b8b7e0ec9a7a18886fe3c88c5213e9429007da3e63f97265ca882e81d853650a985e0668c5e13e863e15d400b03181365ec98fe5fe808e06180d205a810a0028456136400b0be98fe01397fa023999203f880a00288562169a8620e88da69e877a2b48ecd002c44604382fa00798fe013808e0a5811a05b994237e8df60d5800a3929a3e065818d03fd7fa664844604382fa023801603f811a05b994237d83563929a3e063c3b250aa0761889b8903fc85603f416b1008152664907e215885a2359a85034cd720238a5218c8086034810a1008152664810e1119c3e3948dfe05a82760a18765034c63202180d20be804e0849a3e0e183566a499422af84da4659ff5034c2fa013808e2f38422131821268f83860d59a9261499420a68e3e37b80d21de879269e804220e9992234810e2158119061d7fa2f3857a18c80860638186042418f15e808e1008152664907e215885a1329a85061daaa0849a3e0e181671069a9104fc6f2098857904ec10a04dc6f20088579046c096112887d040dff665040f31828405035cada0ab40cb0c4809210d8b2d027c33e0c89a9218298fd020c00e374407f2e88575011c0620478045010c83a01e8619008c02a19a800e7e2802200a9aea010807e03280d6154808202740d700a80226ba800e0b040cb003829d027c02a03c81660988209020c02a0b380c26c38f0e04187a60358d76032407f04984160039f8a00a8c860089aea2a583ce1ba800e7e2802200a86fa15482ba0108112049841606b802a6e6811a30e841a67a4023003802a008875a020807e15480c22bd8aee2b88a7629c86fa1338bf26a58c09020c022006808201d8185020c0c2008802a1d68a7a0068a1e3c39d66256807608c9efa65282b614985ce15481fe13386cd008c022010c3ee0038a1e00a80f6299402300380427e28a227568e6632180222bf40437e28a22298873e29940230039f8a2989d5a030802a2908b6615486fa008838a01083ea0828212192406b0038dcd00cc6460bb402329d841604e813e00a803219189fa1a39a55003c6ee0038022020806a00a85a2174408300386f2097845e2e88b9e00a83e25b181ce15d809d008c00e09786f2008802a0f896c60208072186826e09a836227e8b9e1174083020802207381020279f1a154410300881ce00385160708029020c6f2020800e008868a19d8625020c6ee003825e1bc802200a879a11780826e6811a07b91fe0909d9e85140831bc825e008800e049845e2e78ba2040802a1e69fea06c80820fd83f262a8212021410300a83e25b1814e08b8d3e09b826a42f81b9020c0820c88c99020d9ce0ca98b9008c02a003831e117400f00386f21bb81021a0868a097811200a80220ad87220e740230448076053802229c9ae9003c102093825e1bc8112053802a00387a208d80a2051400f04086f209781120af800e00a825e1bc8112040868a06385121bc810202082c6097802a04d83d65f8843264a418f01d82367608a2e1fc88c20ed413704086f209780821a2811201d802a657993610f84425fa99f608d9d820b6888228b83b5040c6f21bb8102097802a06386f2097811200a873a1bc825e00a81360aa8279063df2e044807618d87220b8410300a825e1bc81121d6825e1bc8112040802a17e86f200a818e6a58279063da960aa410328886f2097811209c81020638a7a6dc410309786f20448076053818600a82ca040811201d814e061802a0b28c8606f42f36779a923079aa10b8c48a0aa82f212e85b50b2cbca20e874909ecf8e09e99f90aacf8e0fc83d666c427b0f99965097dbfe6e18319095c0b26fc41cf0739bfe0c642336dc82720669f1507dc54a15398fd073c6f2044863a07341b306c83364cc41cf1bc811200a8626)) (q (ReplayFast.packedGroup 6 0x10c14259d403332985ca3688c6e7c2896a61281a222794424b8402b578847e5764027009890e1ad86aa498928232985ca2648d95009c02200986b600a40070038dd2001402b57782924e040271aa873658682924e74023008802600a92be17d947e00c9486368804650e869e01040472848da232980bd010c1d651540332f5882100ac5f63689efa068802a00c9f0a36540330038da200c95da1a686ae3728cb22fe96161949aad00cdefa068a09604a95e2724869a3eb8732587402b7be81a21ad802a576812a1aa9c9211895bd00adefa06885f63689f0a1aa87365854027003863234e8da24f3931231b9efa068a09604a93da6ca86b63e08afa4e0402300389aa2869d9246f89aa23a8a420939eba2f288d2357934d005c03a05f814a079400f008800e0f440132ec800300480026a8801611c99de009802a6aa9ec61b486e27bf9a3e1ac8611005c01600ac0120009aa20099aaa7bf80c20b44027359801f0038dc9005c0026a886d20058da27109aa9005c0026a8936236a99de1b69aa9004c57a00380026a8857a3598dcd002d1ba12991ad000c00a6a18002013400b00780125ec8002677889a005800a00a844e00c802647991fa0a382924698086797890e0b98d96650898228097020328f3e012805270c40272268002004801e00a802600cc44e5ec9a3e12b82124ab808608b8dde0688d9676a92b100ac0125ec801e00a9a3e0848632021402b000800a2f3807608582f1009c00a2f3837a0bc401f0008016003857a6aa86fa030802e3e29201004c00a0008bce004837e0bc401300480a20008bce43382f1004c002009800a677801e6508352004401f5fe99de6648b7e005800a2c2801e6f9402700284060028002677801f18580133079a91000c136002800211584da0ff4003664800a00a800a00497b2005836e0dd834668f80ba650821202484420b58e3e37b8086033800237780521de874e69e40130028372004401700582fa00a8009005c2fa00299de00597b20cf809e6a484061d54017002807667780165fe82fa0a88bce00782be04199420c59a9203c87ca03e9a860099075007c00a0be9bae0079a3e08a82fa002807608899de0058bce5c9972a66480326a4831665080aa27d81c653240330079a3e089985e08a82fa0028076088855a6a980165fe97265ca8ae2182838e70f87be2d88e4e69e877a016401f002807667782fa5c9972a0ce83360c39a925ec99420afa02285889be07a87b21698979005c00a00597b20be801e677802b04e840d007c2fa0cf91da6a4401700282fa00499de00780166a4401f0ce831668f82e665040174768009004c13e042840d002d8fe0028012005801e5ec80a20be97265ca90ce6a4830a0cb8066650401f0cc83220c18031005c016044801200297265ca801e015802a65080420528429010c3ae21d8256690804209b968900ac056007800a01197b200a9e21011c016677801263f8baa707809500ac0160078056002814e677802a12b84362c2811200498fe5c9972a0288046760885621d804220f806e09b9a7a5a282b218e857e3879cfa1df8f262db8d422f9402b677843600a800a044801222697265ca820e5ec80a27889d8221d804220f806e55d8a2228a826e69e844e55f957a617890223f871e7df405700581121208009007c00a005811212098fe00280120079a7a017811e04499de5c9972a1a585d60269bf2099869a4d385de1e081a6650820603297b1010c13209f86460f2401701080165ec801200298fe2f3805600a80961008e1e38b99923ca821e65082a602c9c3a0d382566a48abe2c084de0d5841a6aa80622d28dd268f802a5ec88ca160821217893b9018c11e1de879269e883a01e874615588dd015c136136404311b8009007c83a01e8781005c00a0058bce034801200298fe3518382091985e01584de119845a65099920879b423879dce6a440130028bce00497b200780620e0804261440636a1804f30999dd010cd4661797265ca80620e39c6207d9aa500cd9de6a49c3a650401f00280125ec801768f98fe50a8536006985e0668045004c00a63f80c600799de005987a70e80126509a3e0f0817a2ac8ad22b39a7a6a9942a14d8c5e6179bc26b9891a13a4013005801e677800a63f9c3a65080121009991004c30600a804e0048202187401700799de61e80165ca800a11697262f38132195809a0629e7e3449a3e1799429005d8fe0029c3a65083060139992004821268f838604e4013110a00638f8dee02480cd002c00a677801e5fe800a67780165ec98fe0c8804e023811204997265ca801208080ca033994237a8e2202580e668f8c1e14e9a926a9942a14d8b222b6985e035808a01f40135fe800a67780165ec98fe0c8804e023811204997265ca808600480420849a3e0399942036818238d877a3af80ee01c817209b826a20b803103bda7a61781aa3658966277880a23740e700299de3079a920d98c2203b800e6aa40136778322) (ReplayFast.packedGroup 6 0x13840170098099004c002014801201980561af8a5202440130158002014800e1af800e285809a36789967df80963cf9c9674d869e0174003000855e025800600082ea0048292072808641b890e7978d9600592e20548146510866605d81a24dc93ca16c9915005c90e36581e2157800e1729f2a7c28832068807200840130008012029890e021819e003401309d906e4c0802e26a8039000c24e00f80021ad809a0048a520a48dae07280864a69ca6365806a16540131ad8032026400300f8062496900a194804e021829249c8a2200a927a012807a00492662288bae49a80020108015013c0620279272072927a001806100fc69a018803e07286aa49e403f1a6806249c8a221aa86a201e9efe49e923222684b22f680e23f38f723128c822eb81524994033003801f0068542472869a1ad92924c0a09e194815e3f28d963b9890e15b8085006c09e0218286006801e7e28039001c01a1988005002c00a021829200685421aa91c9002c25a7298d96262809e10486aa6a585e21508662472803e1a7876a3298a467368cee4ea8812002803100fc03e1ac804d00fcdba29482920a3806e01d808617886ae0b7803d01dca52013806a36e8292021866201f9ca66a5877501bc292021828e09686a2729823a474404f1ae828e1a991b646c8ca61729b1d00fd1b647291d22658bd1006c01a00a403b0038d9631b803a7be81a204a9b2a7248f823eb804e00a839600f8732405404f0278086288800e0268d9a00785f624d8a622cf802100ecd960278086003805217d803a4748f5612f86662eb803100ecfea00a403305491c100bca2200a801e759402b009800e00b8db6027808617d803232e869e1ac802a365828646d940a19498d61cc402b0038db6027808617d828646d91ae502865200a86e64708eae07c8ee65168c7224d4033027808600c828646d873646c40331a9809e1598db60278086269877212c866208f402f7be800e009809e02185f61ad86aa1ae81a200c802e36540337be8a2229088ea26a9f8a3578d6204880b500bcdb604a9f0a3c5932a4968eb219486e5009c0261ad8095009c0aa00b8a520229d9e027808601481d20118a220088032018869e017886601388c61fc80264404033157809500bc6b2025400f0198076027800e4c1802e1ad84a100bc00e4c1802e1aa803900bd2764a5803a019802e01d809e02185c600393061ae815249492de36a802900bc0760278086019800e4c1802e4a5828647386ba494806e13d402f01d809e003930601986aa128400f01d809e021806600b803200392761718cae0a191ce38692961a8925202883bd003c032019803a1a686ae787808e4a58546003925100ec076019809e128403300b8076288906202091ce7be803a052815206881e64b7815a02c8c9632b92761a686ae16e92964948d9633f9fb63a68fc64bb9b2a82d803102cc0824738076052906200e81e605681524b79efa068802e2889d764bb857282d81b60088d961c688b603a408301d809e0218286019407702c92fe1048066270829209380861e89ca61ae86aa36580764a58982020865227699ea4b7808e05440b34bf80660729305024c092015400f19383a61299951002c00e00240ab00382d1028c00e07e409f0038631026c00e064409700380dd024c00e161408f003876d022c00e1d9407f003846901ec00e4494077003933d01cc00e83c406f00384d9019c00e4ac4063003925d017c00e49f405b00392ad015c00e4a8405300391b9013c00e4a9404b00386c1011c00e48e4037003816100cc90a00840273598d5e04b402301380261aa9282014802601192c600d80320128652008403301285ca00c402301380464b19efa009862201480220159c361584057003803618440470128dbe0138052009829246286ba2438046365896e752986d013c04e46f40530089261013c04a0a380264b180360178049009c0264b34043003828228b80f6449402300992ce0128042150804a01080221ad804e4c480524b180561a794560128daa075947e26a8f061d4947a2eb8001015c662012404f00386b60128daa0d780ae1a7947e1659455010c0421ad9481010c04200d804d010c042012404701284b248f40270038d4237292ca0119f8a01580260968a221648271015cd820124027015800e3508046288912618c804a01688c6009805f150804f01393d5016c00e0118a5218c81de3508dca7e2804a0139482515947a82f947d015c00e0118d42288912601292821948056004c1522108011015c00e012865240b8d42288912623492ba58c8bae3e8800272a82827ed801648f40470118049014c292012404f0a1804b003929d011c1ca4b140430a392c500cc5c64f5402b194963212c98d5009d482008d1be00892be009802a00c967a06793d100cc0264af802200a81420a493d900ac00e373890e00a869a00c8042368847e165961d00cd67259e852e586402b243802a5779672076967900ac90e00a8032))) (ReplayFast.packedGroup 3 0x480060a1800600480020a4801647240070048002021800a003801a021800a0278006004800249c930227f8036365401b021800a006809e001800200791ca49c84524c0401f021800a0048002003c21a0a391d1002c00e00780120008542008800a46d40230018002004854221b91b1007c00e000809e4728542004401b0278411001c012003801e0018012150800207291d1005c01a004c012054800e00080520268096005805a104869e0178cfa092865e1ac80463ee828a3a280863e880ae)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2170:=zu 41 0 [43,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  intro h8 h16 h26 h56 h62 h70 h72 h78 h90 h94 h95 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u31 := (R u95 (m.sepC 30 (by decide)) 95)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u120 := (R u56 (m.sepC 55 (by decide)) 56)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25067 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (R (zp true [7,22] [32] 0 1 (by decide)) u8 8) u72 72),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u70 Z1124 70),(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨(R Z190 u72 72),(zp true [28,62] [32] 0 1 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u26 Z1308 26),(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2175,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z2175,Z2175⟩,bk109.2.2.2.2.2.2⟩,⟨⟨Z565,(R (R (zp true [7,19,62] [] 0 0 (by decide)) u8 8) u72 72),Z565,Z565⟩,⟨Z1445,(zp true [26,47,62] [] 0 0 (by decide)),Z1445,Z1445⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 11 0 (by decide))⟩,⟨⟨Z991,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u8 8) u72 72),Z991,Z991⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,bk49.2.1.2.1.2.1,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R (R (zp true [7,38] [32] 0 0 (by decide)) u8 8) u72 72),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1161,(zp true [14,26,41] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨(R u70 Z1985 70),(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,(R u56 (zl 55 0 [54,53,51,63,39] (by decide)) 56)⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zp true [35,62] [32] 0 1 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u26 Z1324 26),(zp true [22,26,37] [] 0 0 (by decide)),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R Z617 u80 80),(R (R (zp true [7,22,37] [] 0 0 (by decide)) u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u95 Z1506 95),(zp true [31,35,37] [] 0 0 (by decide)),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 18 5 (by decide))⟩,⟨⟨Z1009,(zp true [11,21,26] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨Z1775,(zp false [51,57] [40] 1 0 (by decide)),Z1775,Z1775⟩,(R u56 (zu 51 0 [55,59,19] (by decide)) 56),(zb 47 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zp true [11,47] [32] 0 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u95 Z1188 95),(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨Z2038,(zp false [17,20,23] [] 0 0 (by decide)),Z2038,Z2038⟩,(R (R (R (zl 57 1 [56,59,61,49,25] (by decide)) u90 90) u124 124) u126 126)⟩,⟨⟨(R Z347 u72 72),(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1388,(zp true [22,35,37] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨bk43.2.1.2.1.2.2,(zp false [20,27,57] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(R u62 (zu 63 0 [62,61,31] (by decide)) 62)⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [7,28,35] [] 0 0 (by decide)) u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u95 Z1604 95),(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 26 2 (by decide))⟩,⟨⟨Z1032,(zp true [11,26,35] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨Z1841,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z1841,Z1841⟩,bk49.2.1.2.2.1,(zb 59 1 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [26,28] [32] 0 1 (by decide)),Z139,Z139⟩,⟨(R Z1222 u8 8),(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2076,(zp false [17,23,57] [] 0 0 (by decide)),Z2076,Z2076⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨Z500,(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u72 72),Z500,Z500⟩,⟨Z1418,(zp true [26,28,37] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk45.1.2.2.2.2.2,(zp false [23,24,57] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zu 63 1 [62,47,31] (by decide))⟩,⟨⟨(R Z933 u90 90),(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u95 Z1620 95),(zp false [17,53] [40] 1 0 (by decide)),(R u95 Z1620 95),(R u95 Z1620 95)⟩,⟨bk49.1.2.2.1.2.2,(zp false [51,53,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 33 2 (by decide))⟩,⟨⟨Z1091,(zp true [11,31,47] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1880,(zp false [3,53,57] [] 0 0 (by decide)),Z1880,Z1880⟩,(R (zl 53 1 [52,55,49,37,21] (by decide)) u120 120),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R (R (zp true [7,26] [32] 0 1 (by decide)) u8 8) u72 72),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1134,(zp true [14,19,47] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z1955,(zp false [9,17,24] [] 0 0 (by decide)),Z1955,Z1955⟩,(R u56 (zu 55 0 [54,53,23] (by decide)) 56)⟩,⟨⟨bk1.2.2.2.1.1,(zp true [31,37] [32] 0 1 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨(R u26 Z1312 26),(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2179,(zp false [17,51,53] [] 0 0 (by decide)),Z2179,Z2179⟩,bk109.2.2.1.2.1⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [7,21,31] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(zp false [24,27,57] [] 0 0 (by decide)),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,(zb 14 0 (by decide))⟩,⟨⟨Z995,(zp true [11,14,35] [] 0 0 (by decide)),Z995,Z995⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [24,57] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,bk49.2.1.1.1.1,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (R (zp true [7,47] [16] 0 0 (by decide)) u8 8) u72 72),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1175,(zp true [14,28,31] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z1990,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),Z1990,Z1990⟩,(m.sepC 56 (by decide))⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zp true [37,62] [32] 0 1 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u26 Z1329 26),(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u31 31)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R (zp true [7,22,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u62 Z1523 62),(zp true [31,37,47] [] 0 0 (by decide)),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨Z2435,(zp false [27,39,53] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 20 4 (by decide))⟩,⟨⟨Z1019,(zp true [11,21,47] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1782,(zp false [3,6,27] [] 0 0 (by decide)),Z1782,Z1782⟩,(zu 51 1 [49,35,19] (by decide)),(zb 48 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [11,62] [32] 0 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u95 Z1192 95),(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨Z2047,(zp false [17,20,51] [] 0 0 (by decide)),Z2047,Z2047⟩,(R (R (R (zl 57 1 [59,61,49,41,25] (by decide)) u90 90) u124 124) u126 126)⟩,⟨⟨(R Z351 u72 72),(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1395,(zp true [22,37,47] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R u56 (zu 63 0 [62,55,31] (by decide)) 56)⟩,⟨⟨(R u16 Z796 16),(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u95 Z1608 95),(zp true [41,47,62] [] 0 0 (by decide)),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨bk113.1.1.2.1.1,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 28 2 (by decide))⟩,⟨⟨Z1036,(zp true [11,26,47] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨Z1853,(zp false [3,23,53] [] 0 0 (by decide)),Z1853,Z1853⟩,bk113.2.2.1.1.1,(zb 59 4 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(zp true [26,47] [16] 1 0 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1238,(zp true [19,28,62] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨(R (R Z2098 u72 72) u120 120),(zp false [17,24,53] [] 0 0 (by decide)),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,(zu 59 0 [63,51,27] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u72 72),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1422,(zp true [26,31,37] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk45.1.2.2.1.2.2,(zp false [23,27,57] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(R (R (R (zl 63 1 [61,59,55,47,31] (by decide)) u120 120) u124 124) u126 126)⟩,⟨⟨Z957,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72),Z957,Z957⟩,⟨Z1625,(zp false [20,23] [40] 1 0 (by decide)),Z1625,Z1625⟩,⟨bk49.1.2.1.1.2.2,(zp false [53,54,57] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 35 0 (by decide))⟩,⟨⟨Z1096,(zp true [11,35,47] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1884,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z1884,Z1884⟩,(R u56 (zu 54 0 [55,50,38] (by decide)) 56),(zb 62 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u72 72),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1148,(zp true [14,21,41] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨(R Z1967 u6 6),(zp false [9,17,63] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,(R u56 (zu 55 0 [54,63,23] (by decide)) 56)⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zp true [31,47] [32] 0 1 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R u26 Z1316 26),(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2203,(zp false [17,57,63] [] 0 0 (by decide)),Z2203,Z2203⟩,(R u62 (zu 61 0 [63,53,29] (by decide)) 62)⟩,⟨⟨Z599,(R (R (zp true [7,21,41] [] 0 0 (by decide)) u8 8) u72 72),Z599,Z599⟩,⟨Z1466,(zp true [28,37,41] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(zb 17 1 (by decide))⟩,⟨⟨Z1001,(zp true [11,19,22] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1746,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z1746,Z1746⟩,bk113.2.1.2.1.1,(zb 42 4 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(R (R (R (zp true [7,59] [16] 1 0 (by decide)) u8 8) u72 72) u124 124),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨(R u95 Z1179 95),(zp true [14,28,47] [] 0 0 (by decide)),(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨Z2018,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),Z2018,Z2018⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z318,(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),Z318,Z318⟩,⟨Z1362,(zp true [22,28,38] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk107.1.2.2.1.2.1,(zp false [20,23,54] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R u95 (zu 62 1 [63,58,30] (by decide)) 95)⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u62 (R u26 Z1532 26) 62),(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),(R u62 (R u26 Z1532 26) 62),(R u62 (R u26 Z1532 26) 62)⟩,⟨(R Z2484 u80 80),(zp false [27,51,63] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(zb 23 1 (by decide))⟩,⟨⟨Z1023,(zp true [11,22,28] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨bk107.1.1.2.1.2.2,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,(R (zl 51 1 [50,49,59,35,19] (by decide)) u124 124),(zb 51 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [14,47] [16] 1 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1201,(zp true [14,41,62] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨(R u56 Z2052 56),(zp false [17,20,63] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,bk43.2.2.2.1.2.2⟩,⟨⟨Z459,(R (R (zp true [7,11,62] [] 0 0 (by decide)) u8 8) u72 72),Z459,Z459⟩,⟨(R u95 Z1403 95),(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨bk43.2.1.1.2.2.1,(zp false [20,39,53] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R u62 (zu 63 0 [61,59,31] (by decide)) 62)⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u72 72),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u95 Z1612 95),(zp false [9,23] [40] 1 0 (by decide)),(R u95 Z1612 95),(R u95 Z1612 95)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(m.conC 5 (by decide))⟩,⟨⟨Z1041,(zp true [11,28,37] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨Z1864,(zp false [3,27,53] [] 0 0 (by decide)),Z1864,Z1864⟩,bk113.2.1.2.2.2.1,(zb 61 0 (by decide))⟩⟩,⟨⟨⟨Z175,(zp true [26,62] [32] 0 1 (by decide)),Z175,Z175⟩,⟨(R (R Z1253 u72 72) u120 120),(zp true [19,35,41] [] 0 0 (by decide)),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zl 59 0 [58,57,51,43,27] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,19,28] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u26 Z1426 26),(zp true [26,35,62] [] 0 0 (by decide)),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u45 Z2312 45),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(m.conC 11 (by decide))⟩,⟨⟨Z970,(R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u72 72),Z970,Z970⟩,⟨Z1643,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1643,Z1643⟩,bk113.1.2.1.2.2.1,(zb 37 0 (by decide))⟩,⟨⟨Z1102,(zp true [11,37,47] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1890,(zp false [6,20,53] [] 0 0 (by decide)),Z1890,Z1890⟩,(zu 54 0 [62,38,22] (by decide)),(R (R (zp true [7,11] [32] 0 0 (by decide)) u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (R (zp true [7,35] [32] 0 0 (by decide)) u8 8) u72 72),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1154,(zp true [14,26,28] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨(R u70 Z1976 70),(zp false [9,23,24] [] 0 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,(R u56 (zu 55 0 [53,51,23] (by decide)) 56)⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [35,37] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u26 Z1320 26),(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨bk43.1.2.2.2.1.2,(zp false [18,23,51] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R u62 (zl 61 0 [60,63,57,45,29] (by decide)) 62)⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1489 u31 31),(zp true [28,41,62] [] 0 0 (by decide)),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [24,53,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 18 0 (by decide))⟩,⟨⟨Z1005,(zp true [11,19,41] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1768,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),Z1768,Z1768⟩,(zl 50 1 [51,54,58,34,18] (by decide)),(zb 44 4 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(R (R (zp true [7,62] [32] 0 0 (by decide)) u8 8) u72 72),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨(R u95 Z1183 95),(zp true [14,31,41] [] 0 0 (by decide)),(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨Z2025,(zp false [9,57,63] [] 0 0 (by decide)),Z2025,Z2025⟩,(R u62 (R u26 (zu 57 0 [59,61,25] (by decide)) 26) 62)⟩,⟨⟨Z341,(R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72),Z341,Z341⟩,⟨(R Z1381 u31 31),(zp true [22,28,62] [] 0 0 (by decide)),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨bk107.1.2.1.2.2.1,(zp false [20,24,57] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(m.sepC 63 (by decide))⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R u95 Z1600 95),(zp true [35,41,47] [] 0 0 (by decide)),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨bk113.1.1.1.2.1,(zp false [27,54,57] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 25 4 (by decide))⟩,⟨⟨Z1027,(zp true [11,22,47] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,18,27] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,bk49.2.2.1.1.2.2,(zb 55 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [22,26] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u56 Z1210 56),(zp true [19,22,62] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2060,(zp false [17,23,39] [] 0 0 (by decide)),Z2060,Z2060⟩,bk43.2.2.1.2.2.1⟩,⟨⟨(R u78 Z486 78),(R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u72 72),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1414 26),(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk107.2.1.2.1.1,(zp false [20,53,57] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u56 (zu 63 0 [59,55,47] (by decide)) 56)⟩,⟨⟨Z906,(R (R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z906,Z906⟩,⟨(R u95 Z1616 95),(zp false [17,23] [40] 1 0 (by decide)),(R u95 Z1616 95),(R u95 Z1616 95)⟩,⟨Z2522,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z2522,Z2522⟩,(zb 31 5 (by decide))⟩,⟨⟨Z1068,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z1068,Z1068⟩,⟨Z1873,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z1873,Z1873⟩,(R u62 (R u56 (zu 53 0 [55,61,21] (by decide)) 56) 62),(zb 61 3 (by decide))⟩⟩,⟨⟨⟨Z183,(zp true [28,41] [32] 0 1 (by decide)),Z183,Z183⟩,⟨(R Z1302 u90 90),(zp true [19,37,47] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,27,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R u62 bk45.2.2.2.2.1.1 62)⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1431,(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),Z1431,Z1431⟩,⟨bk109.1.2.1.2.1,(zp false [23,51,57] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 3 5 (by decide))⟩,⟨⟨Z986,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u72 72),Z986,Z986⟩,⟨(R u95 Z1660 95),(zp false [20,53] [40] 1 0 (by decide)),(R u95 Z1660 95),(R u95 Z1660 95)⟩,bk113.2.1.1.1.1,(zb 37 4 (by decide))⟩,⟨⟨Z1110,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1110,Z1110⟩,⟨bk109.1.1.2.1.1,(zp false [6,27,51] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(R (zl 54 1 [55,52,50,62,22] (by decide)) u120 120),(R (R (zp true [7,14] [32] 0 1 (by decide)) u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (R (zp true [7,26] [16] 0 0 (by decide)) u8 8) u72 72),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u70 Z1127 70),(zp true [14,19,31] [] 0 0 (by decide)),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1939,(zp false [6,51,57] [] 0 0 (by decide)),Z1939,Z1939⟩,(R u56 (zu 55 0 [54,53,51] (by decide)) 56)⟩,⟨⟨(R Z192 u72 72),(zp true [31,35] [16] 1 0 (by decide)),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u26 Z1309 26),(zp true [21,26,28] [] 0 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2176,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z2176,Z2176⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [7,21,22] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1447,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),Z1447,Z1447⟩,⟨bk45.2.2.1.1.1,(zp false [24,27,51] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 11 1 (by decide))⟩,⟨⟨Z992,(R (R (R (zp true [7,59,62] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z992,Z992⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp false [23,53] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,bk49.2.1.1.2.2.2,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (zp true [7,38] [32] 0 1 (by decide)) u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1164,(zp true [14,26,47] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R u70 Z1987 70),(zp false [9,24,53] [] 0 0 (by decide)),(R u70 Z1987 70),(R u70 Z1987 70)⟩,(R u56 (zl 55 0 [54,53,51,63,23] (by decide)) 56)⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zp true [37,41] [16] 1 0 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u26 Z1325 26),(zp true [22,26,38] [] 0 0 (by decide)),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨Z618,(R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72),Z618,Z618⟩,⟨(R u95 Z1507 95),(zp true [31,35,41] [] 0 0 (by decide)),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 20 0 (by decide))⟩,⟨⟨Z1016,(zp true [11,21,28] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1779,(zp false [53,57] [40] 1 0 (by decide)),Z1779,Z1779⟩,(R u56 (zu 51 0 [55,35,19] (by decide)) 56),(zb 47 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [11,59] [16] 0 0 (by decide)) u124 124),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u95 Z1189 95),(zp true [14,35,62] [] 0 0 (by decide)),(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨Z2043,(zp false [17,20,27] [] 0 0 (by decide)),Z2043,Z2043⟩,(R (R (R (zl 57 1 [56,59,61,41,25] (by decide)) u90 90) u124 124) u126 126)⟩,⟨⟨(R Z348 u72 72),(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u95 Z1391 95),(R (zp true [22,35,59] [] 0 0 (by decide)) u124 124),(R u95 Z1391 95),(R u95 Z1391 95)⟩,⟨bk43.2.1.2.1.2.1,(zp false [20,27,63] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u56 (zu 63 0 [62,59,55] (by decide)) 56)⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u95 Z1605 95),(zp true [37,47,62] [] 0 0 (by decide)),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 26 5 (by decide))⟩,⟨⟨Z1033,(zp true [11,26,37] [] 0 0 (by decide)),Z1033,Z1033⟩,⟨Z1847,(zp false [3,20,53] [] 0 0 (by decide)),Z1847,Z1847⟩,bk113.2.2.1.2.1,(zb 59 2 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [26,31] [32] 0 1 (by decide)),Z141,Z141⟩,⟨Z1228,(zp true [19,26,62] [] 0 0 (by decide)),Z1228,Z1228⟩,⟨Z2077,(zp false [17,23,63] [] 0 0 (by decide)),Z2077,Z2077⟩,(zu 59 0 [57,63,51] (by decide))⟩,⟨⟨(R u78 Z503 78),(R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1419,(zp true [26,28,41] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk45.1.2.2.2.2.1,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(R (R (R (zl 63 1 [62,61,59,55,47] (by decide)) u120 120) u124 124) u126 126)⟩,⟨⟨(R Z934 u90 90),(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u95 Z1621 95),(zp false [17,53] [46] 0 1 (by decide)),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨bk49.1.2.2.1.2.1,(zp false [51,53,63] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 33 4 (by decide))⟩,⟨⟨Z1093,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1093,Z1093⟩,⟨Z1881,(zp false [3,53,63] [] 0 0 (by decide)),Z1881,Z1881⟩,(R (R (zl 53 1 [52,55,61,37,21] (by decide)) u120 120) u126 126),(zb 62 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (R (zp true [7,28] [16] 1 0 (by decide)) u8 8) u72 72),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u70 Z1137 70),(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1964,(zp false [9,17,27] [] 0 0 (by decide)),Z1964,Z1964⟩,(R u56 (zu 55 0 [54,51,63] (by decide)) 56)⟩,⟨⟨bk1.2.1.2.2.2.2,(zp true [31,41] [16] 1 0 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨(R u26 Z1313 26),(zp true [21,26,62] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2197,(zp false [17,51,57] [] 0 0 (by decide)),Z2197,Z2197⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨Z589,(R (R (zp true [7,21,35] [] 0 0 (by decide)) u8 8) u72 72),Z589,Z589⟩,⟨(R (R Z1463 u90 90) u124 124),(zp true [28,35,41] [] 0 0 (by decide)),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(zp false [24,27,63] [] 0 0 (by decide)),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,(zb 14 3 (by decide))⟩,⟨⟨Z996,(zp true [11,14,47] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1731,(zp false [27,51] [40] 1 0 (by decide)),Z1731,Z1731⟩,bk113.2.1.2.1.2.2,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (R (zp true [7,47] [16] 1 0 (by decide)) u8 8) u72 72),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u95 Z1176 95),(zp true [14,28,35] [] 0 0 (by decide)),(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨Z1996,(zp false [9,27,53] [] 0 0 (by decide)),Z1996,Z1996⟩,bk113.2.2.2.1.2.2⟩,⟨⟨(R (R u70 Z296 70) u72 72),(zp true [41,47] [32] 0 1 (by decide)),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R u26 Z1330 26),(zp true [22,26,62] [] 0 0 (by decide)),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨bk107.1.2.2.2.1.2,(zp false [20,23,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R (zl 62 0 [60,58,54,46,30] (by decide)) u31 31)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [7,22,62] [] 0 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1524 26),(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨Z2456,(zp false [27,39,57] [] 0 0 (by decide)),Z2456,Z2456⟩,(zb 21 3 (by decide))⟩,⟨⟨Z1020,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),Z1020,Z1020⟩,⟨Z1784,(zp false [3,17,18] [] 0 0 (by decide)),Z1784,Z1784⟩,(R (R (zl 51 1 [50,49,55,59,35] (by decide)) u120 120) u124 124),(zb 51 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [14,21] [16] 1 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1193,(zp true [14,37,62] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2048,(zp false [17,20,53] [] 0 0 (by decide)),Z2048,Z2048⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z406,(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u72 72),Z406,Z406⟩,⟨(R u95 Z1397 95),(R (zp true [22,37,59] [] 0 0 (by decide)) u124 124),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zu 63 0 [62,47,31] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (zp true [7,28,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u95 Z1609 95),(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),(R u95 Z1609 95),(R u95 Z1609 95)⟩,⟨bk113.1.2.1.1.1,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 28 3 (by decide))⟩,⟨⟨Z1037,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1037,Z1037⟩,⟨Z1858,(zp false [3,23,57] [] 0 0 (by decide)),Z1858,Z1858⟩,bk113.2.2.2.1.1,(zb 59 5 (by decide))⟩⟩,⟨⟨⟨Z165,(zp true [26,47] [32] 0 1 (by decide)),Z165,Z165⟩,⟨(R (R Z1250 u72 72) u120 120),(zp true [19,31,37] [] 0 0 (by decide)),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R (R Z2099 u72 72) u120 120),(zp false [17,24,54] [] 0 0 (by decide)),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,(zl 59 0 [58,57,63,51,43] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,19,21] [] 0 0 (by decide)) u8 8) u72 72),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1423,(zp true [26,31,47] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zb 0 2 (by decide))⟩,⟨⟨Z959,(R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u72 72),Z959,Z959⟩,⟨(R u16 Z1637 16),(zp false [20,23] [46] 0 1 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.2.2.1.1,(zp false [53,54,63] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 35 2 (by decide))⟩,⟨⟨Z1097,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z1097,Z1097⟩,⟨Z1885,(zp false [6,17,53] [] 0 0 (by decide)),Z1885,Z1885⟩,(R u56 (zu 54 0 [55,62,38] (by decide)) 56),(zb 62 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (R (zp true [7,31] [32] 0 0 (by decide)) u8 8) u72 72),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1149,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1149,Z1149⟩,⟨(R Z1968 u6 6),(zp false [9,20,24] [] 0 0 (by decide)),(R Z1968 u6 6),(R Z1968 u6 6)⟩,(R u56 (zu 55 0 [54,39,23] (by decide)) 56)⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(R (zp true [31,59] [16] 1 0 (by decide)) u124 124),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R u26 Z1317 26),(zp true [21,28,62] [] 0 0 (by decide)),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2204,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z2204,Z2204⟩,(R u62 (zu 61 0 [57,53,29] (by decide)) 62)⟩,⟨⟨Z605,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u8 8) u72 72),Z605,Z605⟩,⟨Z1471,(zp true [28,37,47] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk109.2.1.2.2.1,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 17 2 (by decide))⟩,⟨⟨Z1002,(zp true [11,19,26] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1754,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z1754,Z1754⟩,bk113.2.1.1.1.2.2,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (R (zp true [7,59] [32] 0 0 (by decide)) u8 8) u72 72) u124 124),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1180,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1180,Z1180⟩,⟨Z2020,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),Z2020,Z2020⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z320,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),Z320,Z320⟩,⟨Z1368,(zp true [22,28,41] [] 0 0 (by decide)),Z1368,Z1368⟩,⟨bk107.1.2.2.1.2.2,(zp false [20,23,57] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R u95 (zu 62 1 [63,54,30] (by decide)) 95)⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u62 Z1534 62),(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R Z2485 u80 80),(zp false [27,53,54] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,(zb 25 0 (by decide))⟩,⟨⟨Z1024,(zp true [11,22,37] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,17,51] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,(R (R (zl 51 1 [50,55,59,35,19] (by decide)) u120 120) u124 124),(zb 54 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [14,47] [32] 0 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1203,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1203,Z1203⟩,⟨Z2054,(zp false [17,23,24] [] 0 0 (by decide)),Z2054,Z2054⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R u26 Z469 26),(R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u95 Z1404 95),(zp true [22,41,47] [] 0 0 (by decide)),(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨bk43.2.2.1.1.1,(zp false [20,51,53] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R u62 (R u56 (zu 63 0 [61,55,47] (by decide)) 56) 62)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u95 Z1613 95),(zp false [9,57] [46] 0 0 (by decide)),(R u95 Z1613 95),(R u95 Z1613 95)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 31 0 (by decide))⟩,⟨⟨Z1044,(zp true [11,28,38] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1867,(zp false [3,27,54] [] 0 0 (by decide)),Z1867,Z1867⟩,(m.sepC 53 (by decide)),(zb 61 1 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [28,31] [32] 0 1 (by decide)),Z176,Z176⟩,⟨(R u26 Z1255 26),(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(zp false [17,27,51] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,(zl 59 0 [58,63,51,43,27] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u26 Z1428 26),(zp true [26,37,41] [] 0 0 (by decide)),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 3 0 (by decide))⟩,⟨⟨Z983,(R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u72 72),Z983,Z983⟩,⟨(R Z1647 u31 31),(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),(R Z1647 u31 31),(R Z1647 u31 31)⟩,bk113.1.2.2.2.2.1,(zb 37 1 (by decide))⟩,⟨⟨Z1104,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z1104,Z1104⟩,⟨bk45.1.1.2.2.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(zl 54 0 [52,50,62,38,22] (by decide)),(R (R (zp true [7,11] [32] 0 1 (by decide)) u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (R (zp true [7,35] [32] 0 1 (by decide)) u8 8) u72 72),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1155,(zp true [14,26,31] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨(R u70 Z1979 70),(zp false [9,23,27] [] 0 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,(R u56 (zu 55 0 [53,39,23] (by decide)) 56)⟩,⟨⟨bk65.2.2.2.1.1,(zp true [35,41] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u26 Z1321 26),(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨bk43.2.1.1.1.1,(zp false [18,23,53] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(R u62 (zl 61 0 [60,63,53,45,29] (by decide)) 62)⟩,⟨⟨(R Z614 u80 80),(R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1490 u31 31),(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [24,57,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 18 1 (by decide))⟩,⟨⟨Z1006,(zp true [11,19,47] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1771,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),Z1771,Z1771⟩,(m.sepC 51 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(R (R (zp true [7,62] [32] 0 1 (by decide)) u8 8) u72 72),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1184,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1184,Z1184⟩,⟨Z2026,(zp false [17,18,23] [] 0 0 (by decide)),Z2026,Z2026⟩,(R u26 (zu 57 0 [59,41,25] (by decide)) 26)⟩,⟨⟨Z343,(R (R (zp true [7,11,21] [] 0 0 (by decide)) u8 8) u72 72),Z343,Z343⟩,⟨(R Z1383 u31 31),(zp true [22,31,37] [] 0 0 (by decide)),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u62 (zu 63 0 [62,61,59] (by decide)) 62)⟩,⟨⟨Z724,(R (R (R (zp true [7,26,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z724,Z724⟩,⟨(R u95 Z1601 95),(zp true [35,41,62] [] 0 0 (by decide)),(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨bk113.1.1.1.2.2.1,(zp false [27,57,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 25 5 (by decide))⟩,⟨⟨Z1028,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z1028,Z1028⟩,⟨Z1833,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z1833,Z1833⟩,bk49.2.2.1.1.1,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [22,31] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u56 Z1214 56),(zp true [19,26,31] [] 0 0 (by decide)),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u56 Z2061 56),(zp false [17,23,51] [] 0 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,bk107.2.2.2.2.2.2⟩,⟨⟨(R u78 Z492 78),(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1415 26),(zp true [22,47,62] [] 0 0 (by decide)),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk107.2.1.2.2.2.1,(zp false [20,53,63] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R u56 (zu 63 0 [59,55,31] (by decide)) 56)⟩,⟨⟨(R Z930 u90 90),(R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u95 Z1617 95),(zp false [17,23] [46] 0 1 (by decide)),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨bk49.1.2.2.1.1,(zp false [33,51,57] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z1070,(zp true [11,28,62] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1875,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z1875,Z1875⟩,(R u56 (zu 53 0 [55,37,21] (by decide)) 56),(zb 61 4 (by decide))⟩⟩,⟨⟨⟨Z187,(zp true [28,47] [16] 1 0 (by decide)),Z187,Z187⟩,⟨(R Z1304 u90 90),(zp true [19,41,47] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(R u62 bk45.2.2.2.1.2.2 62)⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1432,(zp true [26,41,47] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk109.2.1.2.1.1,(zp false [23,53,54] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 6 1 (by decide))⟩,⟨⟨Z988,(R (R (R (zp true [7,41,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z988,Z988⟩,⟨Z1669,(zp false [20,57] [40] 1 0 (by decide)),Z1669,Z1669⟩,bk113.1.2.2.2.2.2,(zb 38 0 (by decide))⟩,⟨⟨Z1113,(zp true [11,41,62] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨bk109.1.1.2.2.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(R (zl 54 1 [55,52,50,38,22] (by decide)) u120 120),(R (R (zp true [7,19] [16] 1 0 (by decide)) u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (zp true [7,26] [16] 1 0 (by decide)) u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u70 Z1131 70),(zp true [14,19,35] [] 0 0 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1943,(zp false [6,53,54] [] 0 0 (by decide)),Z1943,Z1943⟩,(R u56 (zu 55 0 [54,53,63] (by decide)) 56)⟩,⟨⟨(R Z193 u72 72),(zp true [31,35] [32] 0 1 (by decide)),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u26 Z1310 26),(zp true [21,26,37] [] 0 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2177,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),Z2177,Z2177⟩,bk109.2.2.2.2.1⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1456,(zp true [28,31,37] [] 0 0 (by decide)),Z1456,Z1456⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(zp false [24,27,53] [] 0 0 (by decide)),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,(zb 11 4 (by decide))⟩,⟨⟨Z993,(zp true [11,14,26] [] 0 0 (by decide)),Z993,Z993⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [23,53] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,bk49.2.1.1.1.2.1,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (R (zp true [7,41] [16] 1 0 (by decide)) u8 8) u72 72),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1167,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1167,Z1167⟩,⟨(R u70 Z1988 70),(zp false [9,24,57] [] 0 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,(R u56 (zl 55 0 [54,53,63,39,23] (by decide)) 56)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zp true [37,41] [32] 0 1 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u26 Z1326 26),(zp true [22,26,41] [] 0 0 (by decide)),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2225 43),(zp false [18,57,63] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u31 31)⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,22,41] [] 0 0 (by decide)) u8 8) u72 72),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1517 u94 94),(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 20 1 (by decide))⟩,⟨⟨Z1017,(zp true [11,21,37] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨Z1780,(zp false [57,63] [40] 1 0 (by decide)),Z1780,Z1780⟩,(zl 51 0 [50,49,59,35,19] (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z88,(R (zp true [11,59] [16] 1 0 (by decide)) u124 124),Z88,Z88⟩,⟨Z1190,(zp true [14,37,41] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2044,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z2044,Z2044⟩,(R (R (zl 57 1 [56,59,49,41,25] (by decide)) u90 90) u124 124)⟩,⟨⟨(R Z349 u72 72),(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u95 Z1393 95),(zp true [22,35,62] [] 0 0 (by decide)),(R u95 Z1393 95),(R u95 Z1393 95)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zu 63 0 [62,59,47] (by decide))⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [7,28,38] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u95 Z1606 95),(zp true [38,41,62] [] 0 0 (by decide)),(R u95 Z1606 95),(R u95 Z1606 95)⟩,⟨bk113.1.1.2.2.1,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 28 0 (by decide))⟩,⟨⟨Z1034,(zp true [11,26,38] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1849,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z1849,Z1849⟩,bk113.2.2.1.1.2.2,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [26,37] [16] 1 0 (by decide)),Z161,Z161⟩,⟨Z1229,(zp true [19,28,41] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨Z2080,(zp false [17,24,27] [] 0 0 (by decide)),Z2080,Z2080⟩,(zu 59 0 [57,63,27] (by decide))⟩,⟨⟨(R Z509 u90 90),(R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1420,(zp true [26,28,47] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk45.1.2.2.2.1,(zp false [23,27,51] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R (R (R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120) u124 124) u126 126)⟩,⟨⟨Z936,(R (R (R (zp true [7,35,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z936,Z936⟩,⟨(R u95 Z1622 95),(zp false [17,57] [40] 1 0 (by decide)),(R u95 Z1622 95),(R u95 Z1622 95)⟩,⟨bk49.1.2.2.2.2.2,(zp false [51,54,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 33 5 (by decide))⟩,⟨⟨Z1094,(zp true [11,35,37] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z1882,(zp false [3,57,63] [] 0 0 (by decide)),Z1882,Z1882⟩,(R (R (zl 53 1 [55,49,61,37,21] (by decide)) u120 120) u126 126),(zb 62 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (R (zp true [7,28] [32] 0 0 (by decide)) u8 8) u72 72),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u70 Z1140 70),(zp true [14,21,37] [] 0 0 (by decide)),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z1965 u6 6),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R u56 (zu 55 0 [54,51,39] (by decide)) 56)⟩,⟨⟨bk1.2.2.1.1.1,(zp true [31,41] [32] 0 1 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R u26 Z1314 26),(zp true [21,28,37] [] 0 0 (by decide)),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2201,(zp false [17,53,57] [] 0 0 (by decide)),Z2201,Z2201⟩,(R u62 (zu 61 0 [63,57,53] (by decide)) 62)⟩,⟨⟨Z593,(R (R (zp true [7,21,37] [] 0 0 (by decide)) u8 8) u72 72),Z593,Z593⟩,⟨(R Z1464 u124 124),(zp true [28,35,47] [] 0 0 (by decide)),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk109.2.2.1.1.1,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 14 4 (by decide))⟩,⟨⟨Z997,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z997,Z997⟩,⟨Z1742,(zp false [27,53] [40] 1 0 (by decide)),Z1742,Z1742⟩,bk113.2.1.2.2.1,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (R (zp true [7,47] [32] 0 0 (by decide)) u8 8) u72 72),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1177,(zp true [14,28,37] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z2006,(zp false [9,27,57] [] 0 0 (by decide)),Z2006,Z2006⟩,bk113.2.2.2.2.1.1⟩,⟨⟨Z300,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z300,Z300⟩,⟨(R u26 Z1333 26),(zp true [22,28,35] [] 0 0 (by decide)),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨bk107.2.1.1.1.1,(zp false [20,23,51] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zu 62 1 [63,60,58] (by decide))⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u62 (R u26 Z1526 26) 62),(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨Z2482,(zp false [27,51,53] [] 0 0 (by decide)),Z2482,Z2482⟩,(zb 22 3 (by decide))⟩,⟨⟨Z1021,(zp true [11,21,62] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,17,20] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,(R (R (zl 51 1 [50,49,55,59,19] (by decide)) u120 120) u124 124),(zb 51 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zp true [14,35] [16] 1 0 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨(R u95 Z1194 95),(zp true [14,41,47] [] 0 0 (by decide)),(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨Z2049,(zp false [17,20,54] [] 0 0 (by decide)),Z2049,Z2049⟩,bk43.2.2.2.2.1.1⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u72 72),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u95 Z1398 95),(zp true [22,37,62] [] 0 0 (by decide)),(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R u62 (R u56 (zu 63 0 [61,59,55] (by decide)) 56) 62)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u72 72),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u95 Z1610 95),(zp false [3,20] [40] 1 0 (by decide)),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 28 4 (by decide))⟩,⟨⟨Z1039,(zp true [11,26,62] [] 0 0 (by decide)),Z1039,Z1039⟩,⟨Z1862,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z1862,Z1862⟩,bk113.2.2.1.2.2.1,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R Z2100 u72 72) u120 120),(zp false [17,24,57] [] 0 0 (by decide)),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,(zl 59 0 [58,57,63,51,27] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u8 8) u72 72),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u26 Z1424 26),(zp true [26,35,41] [] 0 0 (by decide)),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(m.conC 2 (by decide))⟩,⟨⟨Z960,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u72 72),Z960,Z960⟩,⟨(R u16 Z1639 16),(zp false [20,24] [40] 1 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.2.2.1.2.1,(zp false [53,57,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 35 3 (by decide))⟩,⟨⟨Z1099,(zp true [11,35,62] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1887,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z1887,Z1887⟩,(R u56 (zu 54 0 [55,62,22] (by decide)) 56),(R (R (zp true [7] [16,32] 1 0 (by decide)) u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u72 72),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1151,(zp true [14,21,62] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨(R Z1969 u6 6),(zp false [9,20,27] [] 0 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,(R u56 (zu 55 0 [53,51,63] (by decide)) 56)⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R u26 Z1318 26),(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2206,(zp false [18,20,53] [] 0 0 (by decide)),Z2206,Z2206⟩,(R u62 (zl 61 0 [60,63,57,53,45] (by decide)) 62)⟩,⟨⟨Z611,(R (R (R (zp true [7,21,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z611,Z611⟩,⟨(R Z1487 u31 31),(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [24,51,57] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zb 17 4 (by decide))⟩,⟨⟨Z1003,(zp true [11,19,31] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1755,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z1755,Z1755⟩,bk113.2.1.1.2.2.2,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (R (R (zp true [7,59] [32] 0 1 (by decide)) u8 8) u72 72) u124 124),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1181,(zp true [14,31,35] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z2021,(zp false [9,53,57] [] 0 0 (by decide)),Z2021,Z2021⟩,(R u26 (zu 57 0 [56,41,25] (by decide)) 26)⟩,⟨⟨(R Z321 u8 8),(zp true [47,62] [32] 0 1 (by decide)),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1369,(zp true [22,28,47] [] 0 0 (by decide)),Z1369,Z1369⟩,⟨bk107.1.2.2.1.1,(zp false [20,23,63] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R u95 (zu 62 1 [60,54,30] (by decide)) 95)⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (zp true [7,26,38] [] 0 0 (by decide)) u8 8) u72 72),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u62 (R u26 Z1537 26) 62),(zp true [31,47,62] [] 0 0 (by decide)),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨bk49.1.1.2.1.2.1,(zp false [27,53,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 25 1 (by decide))⟩,⟨⟨Z1025,(zp true [11,22,38] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨bk107.1.1.2.2.1.1,(zp false [3,17,53] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,(R (R (zl 51 1 [49,55,59,35,19] (by decide)) u120 120) u124 124),(zb 55 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [14,59] [16] 1 0 (by decide)) u124 124),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u56 Z1205 56),(zp true [14,47,62] [] 0 0 (by decide)),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u56 Z2055 56),(zp false [17,23,27] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,bk43.2.2.1.2.2.2⟩,⟨⟨(R u26 Z475 26),(R (R (zp true [7,14,21] [] 0 0 (by decide)) u8 8) u72 72),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1410,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),Z1410,Z1410⟩,⟨bk107.2.1.2.1.2.2,(zp false [20,51,57] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R u62 (R u56 (zu 63 0 [61,55,31] (by decide)) 56) 62)⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u72 72),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u95 Z1614 95),(zp false [17,20] [40] 1 0 (by decide)),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨bk113.1.1.1.1.1,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,(zb 31 1 (by decide))⟩,⟨⟨Z1064,(zp true [11,28,41] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1869,(zp false [3,27,63] [] 0 0 (by decide)),Z1869,Z1869⟩,(R u62 (R u56 (zu 53 0 [52,55,61] (by decide)) 56) 62),(m.conC 7 (by decide))⟩⟩,⟨⟨⟨Z181,(zp true [28,35] [32] 0 1 (by decide)),Z181,Z181⟩,⟨Z1293,(zp true [19,35,62] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,27,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zl 59 0 [57,63,51,43,27] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u26 Z1429 26),(zp true [26,37,47] [] 0 0 (by decide)),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk109.1.2.2.1.1,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 3 1 (by decide))⟩,⟨⟨Z984,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),Z984,Z984⟩,⟨(R u95 Z1656 95),(zp false [20,33] [40] 1 0 (by decide)),(R u95 Z1656 95),(R u95 Z1656 95)⟩,bk113.1.2.2.2.1,(zb 37 2 (by decide))⟩,⟨⟨Z1106,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z1106,Z1106⟩,⟨bk45.1.1.2.2.2.1,(zp false [6,23,53] [] 0 0 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,(zu 54 1 [50,62,38] (by decide)),(R (R (zp true [7,14] [16] 1 0 (by decide)) u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (R (zp true [7,37] [32] 0 0 (by decide)) u8 8) u72 72),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1158,(zp true [14,26,35] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨(R u70 Z1982 70),(zp false [9,23,57] [] 0 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,(R u56 (zu 55 0 [51,63,23] (by decide)) 56)⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [35,47] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u26 Z1322 26),(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R u62 (zl 61 0 [60,57,53,45,29] (by decide)) 62)⟩,⟨⟨Z615,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u72 72),Z615,Z615⟩,⟨(R u95 Z1503 95),(zp true [28,47,62] [] 0 0 (by decide)),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 18 2 (by decide))⟩,⟨⟨Z1007,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z1007,Z1007⟩,⟨Z1772,(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),Z1772,Z1772⟩,(R u56 (zu 51 0 [50,55,59] (by decide)) 56),(zb 47 0 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zp true [11,14] [16] 1 0 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨(R u95 Z1185 95),(zp true [14,35,37] [] 0 0 (by decide)),(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨Z2032,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2032,Z2032⟩,(R u62 (R u26 (zu 57 0 [61,41,25] (by decide)) 26) 62)⟩,⟨⟨Z344,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u72 72),Z344,Z344⟩,⟨(R Z1385 u31 31),(zp true [22,31,41] [] 0 0 (by decide)),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨(R u107 Z2241 107),(zp false [20,27,51] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u62 (R u56 (zu 63 0 [62,61,55] (by decide)) 56) 62)⟩,⟨⟨(R Z750 u31 31),(R (R (zp true [7,26,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z750 u31 31),(R Z750 u31 31)⟩,⟨(R u95 Z1602 95),(zp true [35,47,62] [] 0 0 (by decide)),(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 26 0 (by decide))⟩,⟨⟨Z1030,(zp true [11,22,62] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨Z1837,(zp false [3,18,51] [] 0 0 (by decide)),Z1837,Z1837⟩,bk49.2.1.2.2.2.2,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [22,41] [16] 1 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u56 Z1216 56),(zp true [19,26,41] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2063 56),(zp false [17,23,53] [] 0 0 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R u78 Z496 78),(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u26 Z1416 26),(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk107.2.1.2.2.1.2,(zp false [20,57,63] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(zu 63 0 [59,47,31] (by decide))⟩,⟨⟨(R Z931 u90 90),(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u95 Z1618 95),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u95 Z1618 95),(R u95 Z1618 95)⟩,⟨bk49.1.2.1.2.2.1,(zp false [33,53,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 33 0 (by decide))⟩,⟨⟨Z1089,(zp true [11,31,35] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨Z1876,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),Z1876,Z1876⟩,(R (R (zl 53 1 [52,55,49,61,37] (by decide)) u120 120) u126 126),(zb 61 5 (by decide))⟩⟩,⟨⟨⟨(R Z188 u72 72),(zp true [28,47] [32] 0 1 (by decide)),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1305 u90 90),(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2155,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2155,Z2155⟩,(R u62 bk45.2.2.2.1.1 62)⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1433,(zp true [26,41,62] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨(R u109 Z2328 109),(zp false [23,53,57] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 6 2 (by decide))⟩,⟨⟨Z989,(R (R (zp true [7,41,62] [] 0 0 (by decide)) u8 8) u72 72),Z989,Z989⟩,⟨(R (R Z1677 u80 80) u94 94),(zp false [23,27] [40] 1 0 (by decide)),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,bk113.1.2.1.2.1,(zb 38 2 (by decide))⟩,⟨⟨(R Z1119 u6 6),(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨bk109.1.1.2.1.2,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(R (zl 54 1 [55,52,62,38,22] (by decide)) u120 120),(R (R (zp true [7,19] [32] 0 1 (by decide)) u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (R (zp true [7,26] [32] 0 0 (by decide)) u8 8) u72 72),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u70 Z1133 70),(zp true [14,19,37] [] 0 0 (by decide)),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1949,(zp false [6,57,63] [] 0 0 (by decide)),Z1949,Z1949⟩,(R u56 (zu 55 0 [54,53,39] (by decide)) 56)⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [31,37] [16] 1 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u26 Z1311 26),(zp true [21,26,38] [] 0 0 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2178,(zp false [17,39,53] [] 0 0 (by decide)),Z2178,Z2178⟩,bk109.2.2.1.2.2.1⟩,⟨⟨Z579,(R (R (zp true [7,21,28] [] 0 0 (by decide)) u8 8) u72 72),Z579,Z579⟩,⟨(R (R Z1461 u90 90) u124 124),(zp true [28,31,47] [] 0 0 (by decide)),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk45.2.1.2.2.1,(zp false [24,27,54] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 11 5 (by decide))⟩,⟨⟨Z994,(zp true [11,14,28] [] 0 0 (by decide)),Z994,Z994⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [23,57] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,bk49.2.1.1.2.2.1,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (R (zp true [7,41] [32] 0 1 (by decide)) u8 8) u72 72),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z1172 u31 31),(zp true [14,26,62] [] 0 0 (by decide)),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R u70 Z1989 70),(zp false [9,24,63] [] 0 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,(R u56 (zl 55 0 [53,51,63,39,23] (by decide)) 56)⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u26 Z1327 26),(zp true [22,26,47] [] 0 0 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨bk107.1.2.2.2.2.1,(zp false [20,23,27] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u31 31)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1521,(zp true [31,37,41] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [27,33,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 20 2 (by decide))⟩,⟨⟨Z1018,(zp true [11,21,38] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1781,(zp false [57,63] [46] 0 1 (by decide)),Z1781,Z1781⟩,(zu 51 1 [50,35,19] (by decide)),(zb 48 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [11,59] [32] 0 0 (by decide)) u124 124),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u95 Z1191 95),(zp true [14,37,47] [] 0 0 (by decide)),(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨Z2046,(zp false [17,20,39] [] 0 0 (by decide)),Z2046,Z2046⟩,(R (R (zl 57 1 [56,61,49,41,25] (by decide)) u90 90) u126 126)⟩,⟨⟨(R Z350 u72 72),(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1394,(zp true [22,37,41] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk43.2.1.2.1.1,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zu 63 0 [62,59,31] (by decide))⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u95 Z1607 95),(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),(R u95 Z1607 95),(R u95 Z1607 95)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 28 1 (by decide))⟩,⟨⟨Z1035,(zp true [11,26,41] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1850,(zp false [3,23,51] [] 0 0 (by decide)),Z1850,Z1850⟩,bk113.2.2.1.1.2.1,(zb 59 3 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(zp true [26,37] [32] 0 1 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1232,(zp true [19,28,47] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨Z2086,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z2086,Z2086⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨Z512,(R (R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z512,Z512⟩,⟨Z1421,(zp true [26,28,62] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk45.2.1.1.1.1,(zp false [23,27,53] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u124 124) u126 126)⟩,⟨⟨Z941,(R (R (zp true [7,35,62] [] 0 0 (by decide)) u8 8) u72 72),Z941,Z941⟩,⟨(R u95 Z1624 95),(zp false [18,20] [40] 1 0 (by decide)),(R u95 Z1624 95),(R u95 Z1624 95)⟩,⟨bk49.1.2.2.2.2.1,(zp false [51,57,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 34 5 (by decide))⟩,⟨⟨Z1095,(zp true [11,35,41] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1883,(zp false [6,17,20] [] 0 0 (by decide)),Z1883,Z1883⟩,(m.sepC 54 (by decide)),(zb 62 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (R (zp true [7,28] [32] 0 1 (by decide)) u8 8) u72 72),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z1143 u94 94),(zp true [14,21,38] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1966 u6 6),(zp false [9,17,57] [] 0 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,(R u56 (zu 55 0 [54,51,23] (by decide)) 56)⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zp true [31,47] [16] 1 0 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R u26 Z1315 26),(zp true [21,28,38] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2202,(zp false [17,53,63] [] 0 0 (by decide)),Z2202,Z2202⟩,(R u62 (zu 61 0 [63,57,29] (by decide)) 62)⟩,⟨⟨Z594,(R (R (zp true [7,21,38] [] 0 0 (by decide)) u8 8) u72 72),Z594,Z594⟩,⟨(R (R Z1465 u90 90) u124 124),(zp true [28,35,62] [] 0 0 (by decide)),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 17 0 (by decide))⟩,⟨⟨Z999,(zp true [11,14,62] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1745,(zp false [27,57] [40] 0 0 (by decide)),Z1745,Z1745⟩,bk113.2.1.2.1.2.1,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (R (zp true [7,47] [32] 0 1 (by decide)) u8 8) u72 72),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1178,(zp true [14,28,41] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z2017,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2017,Z2017⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z315,(zp true [41,62] [32] 0 1 (by decide)),Z315,Z315⟩,⟨Z1360,(zp true [22,28,37] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk107.1.2.2.2.1.1,(zp false [20,23,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R u95 (zu 62 1 [63,60,30] (by decide)) 95)⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u62 Z1528 62),(zp true [31,41,47] [] 0 0 (by decide)),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R Z2483 u80 80),(zp false [27,51,57] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,(zb 23 0 (by decide))⟩,⟨⟨Z1022,(zp true [11,22,26] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1807,(zp false [3,17,23] [] 0 0 (by decide)),Z1807,Z1807⟩,(R (zl 51 1 [50,49,55,35,19] (by decide)) u120 120),(zb 51 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zp true [14,35] [32] 0 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1197,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1197,Z1197⟩,⟨Z2051,(zp false [17,20,57] [] 0 0 (by decide)),Z2051,Z2051⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z455,(R (R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z455,Z455⟩,⟨(R u95 Z1399 95),(zp true [22,38,41] [] 0 0 (by decide)),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R u62 (zu 63 0 [61,59,47] (by decide)) 62)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u95 Z1611 95),(zp false [9,20] [40] 1 0 (by decide)),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 28 5 (by decide))⟩,⟨⟨Z1040,(zp true [11,28,35] [] 0 0 (by decide)),Z1040,Z1040⟩,⟨Z1863,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z1863,Z1863⟩,bk113.2.1.2.2.2.2,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1252 u72 72) u120 120),(zp true [19,35,37] [] 0 0 (by decide)),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R (R Z2101 u72 72) u120 120),(zp false [17,24,63] [] 0 0 (by decide)),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,(zl 59 0 [58,57,63,43,27] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [7,19,26] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u26 Z1425 26),(zp true [26,35,47] [] 0 0 (by decide)),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 0 4 (by decide))⟩,⟨⟨Z968,(R (R (R (zp true [7,37,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z968,Z968⟩,⟨(R u16 Z1642 16),(zp false [20,27] [40] 1 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.2.1.2.2.2,(zp false [54,57,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 36 4 (by decide))⟩,⟨⟨Z1100,(zp true [11,37,41] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1888,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z1888,Z1888⟩,(R u56 (zu 54 0 [55,38,22] (by decide)) 56),(R (R (zp true [7,11] [16] 1 0 (by decide)) u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (R (zp true [7,35] [16] 1 0 (by decide)) u8 8) u72 72),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1152,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1152,Z1152⟩,⟨(R u70 Z1973 70),(zp false [9,20,57] [] 0 0 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,(R u56 (zu 55 0 [53,51,39] (by decide)) 56)⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [31,62] [32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u26 Z1319 26),(zp true [21,37,62] [] 0 0 (by decide)),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,(R u62 (zl 61 0 [60,63,57,53,29] (by decide)) 62)⟩,⟨⟨(R Z612 u80 80),(R (R (zp true [7,21,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1488 u31 31),(zp true [28,41,47] [] 0 0 (by decide)),(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [24,51,63] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zb 17 5 (by decide))⟩,⟨⟨Z1004,(zp true [11,19,35] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1756,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z1756,Z1756⟩,bk113.2.1.1.1.2.1,(zb 44 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (R (zp true [7,62] [16] 1 0 (by decide)) u8 8) u72 72),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u95 Z1182 95),(zp true [14,31,37] [] 0 0 (by decide)),(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨Z2023,(zp false [9,53,63] [] 0 0 (by decide)),Z2023,Z2023⟩,(R u62 (zu 57 0 [59,61,41] (by decide)) 62)⟩,⟨⟨(R Z323 u8 8),(R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1374,(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),Z1374,Z1374⟩,⟨bk107.2.1.1.1.2.2,(zp false [20,24,27] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u95 Z1599 95),(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u49 Z2505 49),(zp false [27,53,63] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 25 2 (by decide))⟩,⟨⟨Z1026,(zp true [11,22,41] [] 0 0 (by decide)),Z1026,Z1026⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,18,23] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(m.sepC 52 (by decide)),(zb 55 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [21,37] [32] 0 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u56 Z1208 56),(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u56 Z2057 56),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R u26 Z479 26),(R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u72 72),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1413,(zp true [22,41,62] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk107.2.1.2.1.2.1,(zp false [20,51,63] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R u62 (zu 63 0 [61,47,31] (by decide)) 62)⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u95 Z1615 95),(zp false [17,20] [46] 0 1 (by decide)),(R u95 Z1615 95),(R u95 Z1615 95)⟩,⟨(R u113 Z2521 113),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 31 2 (by decide))⟩,⟨⟨Z1065,(zp true [11,28,47] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1870,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z1870,Z1870⟩,(R u62 (R u56 (zu 53 0 [55,61,37] (by decide)) 56) 62),(zb 61 2 (by decide))⟩⟩,⟨⟨⟨Z182,(zp true [28,37] [32] 0 1 (by decide)),Z182,Z182⟩,⟨(R Z1301 u90 90),(zp true [19,37,41] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [17,27,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(m.sepC 60 (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u72 72),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1430,(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),Z1430,Z1430⟩,⟨bk109.1.2.1.2.2.1,(zp false [23,51,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 3 4 (by decide))⟩,⟨⟨Z985,(R (R (R (zp true [7,38,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z985,Z985⟩,⟨(R u95 Z1658 95),(zp false [20,51] [40] 1 0 (by decide)),(R u95 Z1658 95),(R u95 Z1658 95)⟩,bk113.1.2.2.1.2.2,(zb 37 3 (by decide))⟩,⟨⟨Z1108,(zp true [11,41,47] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1913,(zp false [6,24,63] [] 0 0 (by decide)),Z1913,Z1913⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120),(R (R (zp true [7,14] [32] 0 0 (by decide)) u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u72 72),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1160,(zp true [14,26,37] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨(R u70 Z1984 70),(zp false [9,24,27] [] 0 0 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,(R u56 (zu 55 0 [51,39,23] (by decide)) 56)⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u26 Z1323 26),(zp true [22,26,28] [] 0 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨bk43.1.2.2.1.2.2,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(R u62 (zl 61 0 [63,57,53,45,29] (by decide)) 62)⟩,⟨⟨(R Z616 u80 80),(R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u95 Z1505 95),(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 18 4 (by decide))⟩,⟨⟨Z1008,(zp true [11,19,62] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨Z1774,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),Z1774,Z1774⟩,(R u56 (zu 51 0 [55,59,35] (by decide)) 56),(zb 47 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [11,28] [32] 0 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1186,(zp true [14,35,41] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z2035,(zp false [17,18,51] [] 0 0 (by decide)),Z2035,Z2035⟩,(R (R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124) u126 126)⟩,⟨⟨Z346,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u72 72),Z346,Z346⟩,⟨(R u95 Z1387 95),(zp true [22,31,47] [] 0 0 (by decide)),(R u95 Z1387 95),(R u95 Z1387 95)⟩,⟨Z2242,(zp false [20,27,53] [] 0 0 (by decide)),Z2242,Z2242⟩,(R u62 (zu 63 0 [62,61,47] (by decide)) 62)⟩,⟨⟨(R u95 Z764 95),(R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u72 72),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨(R u95 Z1603 95),(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 26 1 (by decide))⟩,⟨⟨Z1031,(zp true [11,26,28] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1840,(zp false [3,20,27] [] 0 0 (by decide)),Z1840,Z1840⟩,bk49.2.2.1.2.1,(zb 59 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [22,41] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u56 Z1219 56),(zp true [19,26,47] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u56 Z2066 56),(zp false [17,23,54] [] 0 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R u78 Z498 78),(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1417 26),(zp true [26,28,35] [] 0 0 (by decide)),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk107.2.1.1.2.2.1,(zp false [23,24,27] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(R u56 (zu 63 0 [55,47,31] (by decide)) 56)⟩,⟨⟨Z932,(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),Z932,Z932⟩,⟨(R u95 Z1619 95),(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),(R u95 Z1619 95),(R u95 Z1619 95)⟩,⟨bk49.1.2.1.2.1,(zp false [33,57,63] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 33 1 (by decide))⟩,⟨⟨Z1090,(zp true [11,31,37] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨Z1879,(zp false [3,51,57] [] 0 0 (by decide)),Z1879,Z1879⟩,(R (R (zl 53 1 [52,55,49,61,21] (by decide)) u120 120) u126 126),(zb 62 0 (by decide))⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1306,(zp true [19,41,62] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2170,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z2170,Z2170⟩,bk45.2.2.2.2.1.2⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (R (zp true [7,19,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1444,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z1444,Z1444⟩,⟨Z2329,(zp false [23,57,63] [] 0 0 (by decide)),Z2329,Z2329⟩,(zb 6 4 (by decide))⟩,⟨⟨Z990,(R (R (R (zp true [7,47,59] [] 0 0 (by decide)) u8 8) u72 72) u124 124),Z990,Z990⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,(zl 49 1 [51,53,57,33,17] (by decide)),(zb 38 3 (by decide))⟩,⟨⟨Z1122,(zp true [11,47,62] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(R (zl 54 1 [55,50,62,38,22] (by decide)) u120 120),(R (R (zp true [7,21] [32] 0 1 (by decide)) u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
