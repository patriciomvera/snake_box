import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s40194 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 7674728331454972461094) (lf 57349)) (node (lf 8633859947400709554314) (lf 954875282128011340) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217785703672605851654) (lf 8265096202707324796972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 116011630624824) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187370117) (lf 3342663) (lf 855780690384846896) (lf 110511187370117)) (node (lf 131403384971407) (lf 136351119769646) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432133) (lf 1135007170112225334) (lf 14027432133) (lf 14027432133)) (node (lf 1135037413930598572) (lf 1153055659991761012) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10268876933) (lf 3342709) (lf 1062957271447273532) (lf 10268876933)) (node (lf 35737953558553) (lf 8264852997332330070040) (lf 35737953558553) (lf 35737953558553)) (node (lf 680007) (lf 1062972116733624328) (lf 680007) (lf 680007)) (node (lf 16980549875) (lf 9445669789237164769288) (lf 16980549875) (lf 16980549875))) (node (node (lf 158336117375000) (lf 16643981379) (lf 158336117375000) (lf 158336117375000)) (node (lf 106115691372719) (lf 9150359766565317345310) (lf 106115691372719) (lf 106115691372719)) (node (lf 8389402717) (lf 1004417077253636134) (lf 8389402717) (lf 8389402717)) (node (lf 139105067245805) (lf 7010528450110397169700) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1204363) (lf 3326247) (lf 8560081977201117233194) (lf 1204363)) (node (lf 11068532865974057410596) (lf 138551552360572) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 57729259970569) (lf 7084387489496965791790) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 129756532932668) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624500363) (lf 3375445) (lf 8781532981377116962864) (lf 13624500363)) (node (lf 11879702701) (lf 113262180548666) (lf 11879702701) (lf 11879702701)) (node (lf 113813078204559) (lf 9150485886046581620800) (lf 113813078204559) (lf 113813078204559)) (node (lf 131407076245678) (lf 747672308692598792) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10671546503) (lf 3539325) (lf 7674728344649111994430) (lf 10671546503)) (node (lf 94905178124558541550665754) (lf 7527055291976643887128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826967) (lf 1004417075643023374) (lf 1826967) (lf 1826967)) (node (lf 16712130743) (lf 6494019603950962294798) (lf 16712130743) (lf 16712130743))) (node (node (lf 1351813) (lf 1135014318682636312) (lf 1351813) (lf 1351813)) (node (lf 4362592317) (lf 7084387480700872769566) (lf 4362592317) (lf 4362592317)) (node (lf 1153045214564909264) (lf 1004407181917274154) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 70927023841345) (lf 1098968476816965668) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1220741) (lf 3195187) (lf 882798990016872490) (lf 1220741)) (node (lf 61026184060971) (lf 95668115193886) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560226109437932765320) (lf 9298077843139431333934) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 1071979319612260414) (lf 7449976939) (lf 7449976939))) (node (node (lf 113811198697611) (lf 3375457) (lf 9003074055346641010738) (lf 113811198697611)) (node (lf 133603213631667) (lf 116561655005256) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510223433) (lf 1135019264740130892) (lf 6510223433) (lf 6510223433)) (node (lf 8657936433) (lf 9002776794681489833992) (lf 8657936433) (lf 8657936433))) (node (node (lf 118757524684936) (lf 11544059948) (lf 8707908152260916215888) (lf 118757524684936)) (node (lf 35738222026797) (lf 9150422813661565763608) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101272277) (lf 1004393987374891044) (lf 15101272277) (lf 15101272277)) (node (lf 141303956300021) (lf 882783596854083598) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 8486322024707295297670) (lf 864786796906020910) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140750441922736) (lf 9298077834343338311710) (lf 140750441922736) (lf 140750441922736)) (node (lf 1876131) (lf 1004400585250062384) (lf 1876131) (lf 1876131)) (node (lf 8657838145) (lf 8707908128071660404772) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10134610055) (lf 3244349) (lf 8560226092389193351210) (lf 10134610055)) (node (lf 91277957943849737030778894) (lf 109962706092076) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535388921925) (lf 7084387493895012302902) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 1062977070374420584) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 3342697) (lf 1153029265336860728) (lf 12013707411)) (node (lf 34638307680295) (lf 123159530176596) (lf 34638307680295) (lf 34638307680295)) (node (lf 1990867) (lf 950350789967396872) (lf 1990867) (lf 1990867)) (node (lf 16443662515) (lf 1044909887320457224) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080595983) (lf 13423108168) (lf 2080595983) (lf 2080595983)) (node (lf 35738356146207) (lf 9150539907251877609496) (lf 35738356146207) (lf 35738356146207)) (node (lf 679963) (lf 1062972118612672548) (lf 679963) (lf 679963)) (node (lf 16980599019) (lf 8560081965106489327636) (lf 16980599019) (lf 16980599019))) (node (node (lf 127555161325704) (lf 1008913531397734458) (lf 127555161325704) (lf 127555161325704)) (node (lf 112713432342661) (lf 7527091331768779194412) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 1098994319367241776) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 8707655927592038826022) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3293473) (lf 8707800042780114944038) (lf 155655)) (node (lf 26941055131685) (lf 112163273293900) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503843527) (lf 9150593961442522431532) (lf 15503843527) (lf 15503843527)) (node (lf 7047274567) (lf 130856044576824) (lf 7047274567) (lf 7047274567))) (node (node (lf 1138699) (lf 3457353) (lf 1153018270220484656) (lf 1138699)) (node (lf 131404458745999) (lf 105565330604086) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 9298023806540972556346) (lf 1695823) (lf 1695823)) (node (lf 1135037413527748780) (lf 7674485120582419595272) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1745045) (lf 3424633) (lf 1071971067906097212) (lf 1745045)) (node (lf 1405158271937331224) (lf 6862963498122637312024) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 974871) (lf 950349690858405902) (lf 974871) (lf 974871)) (node (lf 16980582645) (lf 9445795890026731372552) (lf 16980582645) (lf 16980582645))) (node (node (lf 417827) (lf 16913031292) (lf 417827) (lf 417827)) (node (lf 105015911309471) (lf 6862972508620426952734) (lf 105015911309471) (lf 105015911309471)) (node (lf 1826911) (lf 1062972118746890278) (lf 1826911) (lf 1826911)) (node (lf 140754468946156) (lf 8781415881189735350308) (lf 140754468946156) (lf 140754468946156)))) (node (node (node (lf 7158066364012550996100) (lf 3260715) (lf 9445525692740786323498) (lf 7158066364012550996100)) (node (lf 11611234469) (lf 100065759117336) (lf 11611234469) (lf 11611234469)) (node (lf 99135754527527676485861384) (lf 9150422825756193669166) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8121032807) (lf 134154579509308) (lf 8121032807) (lf 8121032807))) (node (node (lf 1679493) (lf 3490133) (lf 8707908134668730171440) (lf 1679493)) (node (lf 105564995961004) (lf 138550948364346) (lf 105564995961004) (lf 105564995961004)) (node (lf 8781650092566125265038) (lf 1008911878103760960) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449976913) (lf 7674593206973476683784) (lf 7449976913) (lf 7449976913))) (node (node (lf 1253401) (lf 3441023) (lf 8560226103384309628990) (lf 1253401)) (node (lf 105015911276699) (lf 9297942723055982067736) (lf 105015911276699) (lf 105015911276699)) (node (lf 9076798002143725928598) (lf 1071979316391034894) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2039929) (lf 7674611224670521081870) (lf 2039929) (lf 2039929))) (node (node (lf 10847144912193109418018) (lf 878304192522305566) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 35738222010417) (lf 9297996769550045495326) (lf 35738222010417) (lf 35738222010417)) (node (lf 1153045214564909264) (lf 1004417077522071594) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 8658083937) (lf 936838887815741476) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 1071950177185005610) (lf 13221666949)) (node (lf 61026184060943) (lf 109961766567966) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663051) (lf 9150512897748741242926) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 1044951125180874820) (lf 7181262891) (lf 7181262891))) (node (node (lf 113811198828687) (lf 3490145) (lf 127550328635448) (lf 113811198828687)) (node (lf 16443138197) (lf 13422805064) (lf 16443138197) (lf 16443138197)) (node (lf 123709085556937) (lf 1135020364251758670) (lf 123709085556937) (lf 123709085556937)) (node (lf 7047094321) (lf 7674638242969750470664) (lf 7047094321) (lf 7047094321))) (node (node (lf 1302683) (lf 11677491246) (lf 9445804936808404729936) (lf 1302683)) (node (lf 1423172670715281452) (lf 8265006119719660945432) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 15101272265) (lf 1004399484933111844) (lf 15101272265) (lf 15101272265)) (node (lf 141303956185305) (lf 1071934784022216718) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 11879637129) (lf 1116988376039227438) (lf 11879637129) (lf 11879637129)) (node (lf 565315) (lf 9150539910550412492830) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 122607358148656) (lf 1892515) (lf 1892515)) (node (lf 141303956119745) (lf 9003074047650059616292) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 8781695107665167712298) (lf 13356032135)) (node (lf 131403519221931) (lf 123156845821996) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827939109294114947140) (lf 837769594705231926) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693645) (lf 1099005867393450088) (lf 7315693645) (lf 7315693645))) (node (node (lf 46730922074131) (lf 3342701) (lf 1071986461069115448) (lf 46730922074131)) (node (lf 93696104730989123407855654) (lf 136354475212896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632900) (lf 1004399483054063624) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 1152996279987961864) (lf 2007157) (lf 2007157))) (node (node (lf 105014031999119) (lf 13690830915) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576148511) (lf 1008889887871205400) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827027) (lf 1153037514090479652) (lf 1827027) (lf 1827027)) (node (lf 1135045111048913082) (lf 1062930883168108564) (lf 1135045111048913082) (lf 1135045111048913082))) (node (node (lf 90067113590792198824411146) (lf 918841539252813888) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 117111747289221) (lf 7600896322462261133356) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 116010422599730) (lf 7852564549) (lf 7852564549)) (node (lf 3178761) (lf 855775192826708006) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 9003074048749571244070) (lf 1138821)) (node (lf 59926403964965) (lf 1135023667417153620) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 6863008546213539004462) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 140752454680632) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033517067) (lf 3457357) (lf 1044931877553012784) (lf 5033517067)) (node (lf 8781505959783715618958) (lf 116560447045686) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100948774286038799349235726) (lf 9150485882748046737466) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8523735087) (lf 666607515668217864) (lf 8523735087) (lf 8523735087))) (node (node (lf 3691192343) (lf 3187075) (lf 1099005860212703292) (lf 3691192343)) (node (lf 1531963) (lf 7600833261072361553944) (lf 1531963) (lf 1531963)) (node (lf 1777863) (lf 1004396184921784334) (lf 1777863) (lf 1777863)) (node (lf 16980549845) (lf 666610814203101198) (lf 16980549845) (lf 16980549845))) (node (node (lf 1466531) (lf 1597566) (lf 1466531) (lf 1466531)) (node (lf 864796144299327662) (lf 8264925058224903012382) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 778271) (lf 1004399485335765034) (lf 778271) (lf 778271)) (node (lf 115457138711704186634616894) (lf 792723698397610020) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4630585349) (lf 3522861) (lf 882798990016839722) (lf 4630585349)) (node (lf 130304007577765) (lf 112160387203096) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147913) (lf 864786794422992942) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016103) (lf 140746079068220) (lf 16712016103) (lf 16712016103))) (node (node (lf 43433863667727) (lf 3473751) (lf 9003074054247129382960) (lf 43433863667727)) (node (lf 11289920813158002606098) (lf 113262583201856) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53331750412365) (lf 9298077857433082495048) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449944113) (lf 765686707202113544) (lf 7449944113) (lf 7449944113))) (node (node (lf 31337759285257) (lf 1335363) (lf 9003056047545201262654) (lf 31337759285257)) (node (lf 102816351084699) (lf 8264961083723387158552) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901717) (lf 950356288330924052) (lf 8120901717) (lf 8120901717)) (node (lf 70926621122617) (lf 9002776797980024717326) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 12282355879) (lf 1116999920575774750) (lf 12282355879) (lf 12282355879)) (node (lf 70922862567473) (lf 7600923336363444011038) (lf 70922862567473) (lf 70922862567473)) (node (lf 876647) (lf 1062972119015325738) (lf 876647) (lf 876647)) (node (lf 70926889590881) (lf 1153011673150750756) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 2617319431) (lf 3178809) (lf 7674701312056231444522) (lf 2617319431)) (node (lf 34637770743823) (lf 123155906297886) (lf 34637770743823) (lf 34637770743823)) (node (lf 7181295691) (lf 9298113871936450363438) (lf 7181295691) (lf 7181295691)) (node (lf 15906726091) (lf 1099000917779185732) (lf 15906726091) (lf 15906726091))) (node (node (lf 927837191354310794) (lf 3228003) (lf 140746078781496) (lf 927837191354310794)) (node (lf 16376021140) (lf 136353133035596) (lf 16376021140) (lf 16376021140)) (node (lf 123159329751244) (lf 9298276029010826690656) (lf 123159329751244) (lf 123159329751244)) (node (lf 13577380159482921353264) (lf 74770817679368) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 10671579283) (lf 13087719478) (lf 9445795942803289505896) (lf 10671579283)) (node (lf 1564735) (lf 9150485864056349065240) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 116009483075620) (lf 14564270233) (lf 14564270233)) (node (lf 1121531563521933528) (lf 9003056021156922195982) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 15637815461) (lf 954870335600754742) (lf 15637815461) (lf 15637815461)) (node (lf 1630403) (lf 1008893186406088734) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 950373882396278832) (lf 1990851) (lf 1990851)) (node (lf 141304157438144) (lf 765703200144965670) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1188989884648439812) (lf 3522881) (lf 9003074050948594499626) (lf 1188989884648439812)) (node (lf 105015240155279) (lf 100067235512366) (lf 105015240155279) (lf 105015240155279)) (node (lf 12249124504285601153092) (lf 9298077847537477845046) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 68726792233005) (lf 1099008065611399276) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1243039678052057092) (lf 3408241) (lf 936853181466918972) (lf 1243039678052057092)) (node (lf 105015642841255) (lf 16644030584) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704738771093) (lf 122604673794056) (lf 134704738771093) (lf 134704738771093)) (node (lf 66528306045013) (lf 8707718961494147710984) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 999903581552427150) (lf 13826023502) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823216705567) (lf 6420241643651337650206) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056403) (lf 950356289538883622) (lf 2056403) (lf 2056403)) (node (lf 68727329366077) (lf 1153002877057728532) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 90068884532267569981440010) (lf 1135014321366990912) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8412670170696942895236) (lf 7600977387255553949740) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 1044951123972915250) (lf 16443580645) (lf 16443580645)) (node (lf 3326217) (lf 936839987327369254) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 792726996664057898) (lf 1138823)) (node (lf 59927477755949) (lf 123156242088032) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729796874309) (lf 8264961095818015064110) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 116012436029500) (lf 15638257831) (lf 15638257831))) (node (node (lf 1663115) (lf 3440975) (lf 1153018270220517424) (lf 1663115)) (node (lf 3288719405) (lf 12214845494) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967755) (lf 1008908579568877626) (lf 131405666967755) (lf 131405666967755)) (node (lf 131407344877774) (lf 738665109706276872) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10268893319) (lf 3416479) (lf 1153051255569743932) (lf 10268893319)) (node (lf 33539064487963) (lf 774702707247513624) (lf 33539064487963) (lf 33539064487963)) (node (lf 2023635) (lf 116008006680590) (lf 2023635) (lf 2023635)) (node (lf 8121147447) (lf 8560027918612425900046) (lf 8121147447) (lf 8121147447))) (node (node (lf 10773348923200854310916) (lf 878304192119652376) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 860289795624386718) (lf 7084369466302363254814) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1843297) (lf 122606955462698) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 8781442902787499622436) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1122437) (lf 3178801) (lf 1071950177184972842) (lf 1122437)) (node (lf 1433647) (lf 136349643374616) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 9298059828740921819182) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 1004417078864248894) (lf 15638241481) (lf 15638241481))) (node (node (lf 9961593105864873598982) (lf 3391835) (lf 1062947375842525234) (lf 9961593105864873598982)) (node (lf 16308953267) (lf 138551351017536) (lf 16308953267) (lf 16308953267)) (node (lf 6510223439) (lf 1135017065716875336) (lf 6510223439) (lf 6510223439)) (node (lf 8657936489) (lf 7674611221371986198536) (lf 8657936489) (lf 8657936489))) (node (node (lf 84122707067016) (lf 10940039198) (lf 8781587035567761784900) (lf 84122707067016)) (node (lf 1126004372998078618) (lf 7379535382582227583000) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510288921) (lf 1044957719029415956) (lf 6510288921) (lf 6510288921)) (node (lf 113643749955258445950943288) (lf 8707655914397899292686) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15503646887) (lf 878307491996762156) (lf 15503646887) (lf 15503646887)) (node (lf 8657575985) (lf 8265042151815214858270) (lf 8657575985) (lf 8657575985)) (node (lf 1892581) (lf 1099000916034355242) (lf 1892581) (lf 1892581)) (node (lf 70926889394241) (lf 9445588739837034741796) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 9445588743135569625130) (lf 9597689991)) (node (lf 61027123585063) (lf 95669054717996) (lf 61027123585063) (lf 61027123585063)) (node (lf 15772278987) (lf 1008901982499110958) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 1071972723750453328) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422724115) (lf 3178857) (lf 1153025966801928248) (lf 3422724115)) (node (lf 31339772796967) (lf 123159127523406) (lf 31339772796967) (lf 31339772796967)) (node (lf 696403) (lf 116009886015530) (lf 696403) (lf 696403)) (node (lf 8255348851) (lf 1062924286098341896) (lf 8255348851) (lf 8255348851))) (node (node (lf 12550627467) (lf 12885426211) (lf 9003083094431732973676) (lf 12550627467)) (node (lf 69823350956091) (lf 918817895323631640) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007709) (lf 950373881590972452) (lf 1007709) (lf 1007709)) (node (lf 8523849851) (lf 8707628896098669903892) (lf 8523849851) (lf 8523849851))) (node (node (lf 127555161342116) (lf 107214598553654) (lf 127555161342116) (lf 127555161342116)) (node (lf 97926681079912863791333380) (lf 7084333445201925619756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 1062965522348212272) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 8707628905994274553894) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10268778631) (lf 3260741) (lf 8560090987698906873904) (lf 10268778631)) (node (lf 96218744414351) (lf 112161863598126) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 9150593966940080570422) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 1099009165123027054) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14295408787) (lf 3506545) (lf 1098982770468175932) (lf 14295408787)) (node (lf 1107989974220161190) (lf 6715326495137909162008) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1098997070630109332) (lf 936823495659749384) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13724936103172250566740) (lf 8560226073697495678984) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 6510092319) (lf 15033720928) (lf 6510092319) (lf 6510092319)) (node (lf 69823216607263) (lf 7527046288075924013086) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056347) (lf 122606687060006) (lf 2056347) (lf 2056347)) (node (lf 114852675792889672121417788) (lf 747687702123823140) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 129205167038635) (lf 1008916280780783688) (lf 129205167038635) (lf 129205167038635)) (node (lf 6912811079) (lf 9298077842039919706156) (lf 6912811079) (lf 6912811079)) (node (lf 15906676933) (lf 14160461880) (lf 15906676933) (lf 15906676933)) (node (lf 3195157) (lf 1153012772662378534) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 90117) (lf 3473695) (lf 8560172046994641551398) (lf 90117)) (node (lf 8633913990596238000266) (lf 954875284275494988) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893181639) (lf 9150539918246993887276) (lf 13893181639) (lf 13893181639)) (node (lf 9003074085041038983332) (lf 116012436029496) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13490004101) (lf 3375433) (lf 1044931877552980016) (lf 13490004101)) (node (lf 105015105872015) (lf 138550143057966) (lf 105015105872015) (lf 105015105872015)) (node (lf 15906513101) (lf 7822284280641524072506) (lf 15906513101) (lf 15906513101)) (node (lf 1067481769849749676) (lf 6272532570977943535624) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14295441557) (lf 3252619) (lf 1153029265336860732) (lf 14295441557)) (node (lf 66524816023607) (lf 9150296712871999160344) (lf 66524816023607) (lf 66524816023607)) (node (lf 974931) (lf 1071979315988381704) (lf 974931) (lf 974931)) (node (lf 16443662549) (lf 8707908112678497615880) (lf 16443662549) (lf 16443662549))) (node (node (lf 303139) (lf 16644595832) (lf 303139) (lf 303139)) (node (lf 106115691372703) (lf 9297933719155262193694) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 1044951123167608870) (lf 6241820749) (lf 6241820749)) (node (lf 141304224719085) (lf 7674611236765148987428) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335435) (lf 3162411) (lf 8707655929791062081578) (lf 1335435)) (node (lf 97318390292645) (lf 86871619387416) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874249) (lf 7379535394676855488558) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 129757338239036) (lf 15503777959) (lf 15503777959))) (node (node (lf 1417355) (lf 3391829) (lf 8560226095687728234544) (lf 1417355)) (node (lf 106114751783085) (lf 116560715481146) (lf 106114751783085) (lf 106114751783085)) (node (lf 8781650092566125297862) (lf 9150512907644345892928) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1076488969238724782) (lf 747672308961034248) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12282224791) (lf 3359103) (lf 8560172060188781084734) (lf 12282224791)) (node (lf 94905178124558541550600218) (lf 7822203197156533583896) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023623) (lf 1044957718626762766) (lf 2023623) (lf 2023623)) (node (lf 16577880247) (lf 765690005736996878) (lf 16577880247) (lf 16577880247))) (node (node (lf 1876133) (lf 107212585287704) (lf 1876133) (lf 1876133)) (node (lf 35738356228145) (lf 7600896314765679738910) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709958062288) (lf 950367284923760682) (lf 123709958062288) (lf 123709958062288)) (node (lf 8658083961) (lf 1153011673150717988) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 1351813) (lf 3227955) (lf 936842186350624810) (lf 1351813)) (node (lf 34637904994343) (lf 100066161770526) (lf 34637904994343) (lf 34637904994343)) (node (lf 8560262138234951729288) (lf 918829989951537198) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742795) (lf 1099000917376532542) (lf 7315742795) (lf 7315742795))) (node (node (lf 96217938911367) (lf 3408225) (lf 104457765879864) (lf 96217938911367)) (node (lf 8929061901273685835922) (lf 123158724870216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858317001) (lf 954876379156611150) (lf 114912858317001) (lf 114912858317001)) (node (lf 7315529777) (lf 9445498652451324379144) (lf 7315529777) (lf 7315529777))) (node (node (lf 118757524668552) (lf 11543273516) (lf 8781695128555888640080) (lf 118757524668552)) (node (lf 68723839311931) (lf 9297996766251510611992) (lf 68723839311931) (lf 68723839311931)) (node (lf 14564368585) (lf 950352990869733412) (lf 14564368585) (lf 14564368585)) (node (lf 141303956300009) (lf 936826793187835918) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 11879637157) (lf 878307492130979886) (lf 11879637157) (lf 11879637157)) (node (lf 17181450430) (lf 8265069173412979130398) (lf 17181450430) (lf 17181450430)) (node (lf 1925351) (lf 116010288349232) (lf 1925351) (lf 1925351)) (node (lf 141304224751841) (lf 8781695104366632828964) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 11208351879) (lf 3277117) (lf 8707800044979138199594) (lf 11208351879)) (node (lf 97318524510375) (lf 112161729380396) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551710789) (lf 8264979114614571089974) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389501035) (lf 1071984268823871592) (lf 8389501035) (lf 8389501035))) (node (node (lf 12013756563) (lf 3457387) (lf 1044949469739221048) (lf 12013756563)) (node (lf 30239992635415) (lf 136353669906516) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728659) (lf 1004393985495842824) (lf 1728659) (lf 1728659)) (node (lf 16846348531) (lf 1062924286098374664) (lf 16846348531) (lf 16846348531))) (node (node (lf 4228112399) (lf 13422362691) (lf 4228112399) (lf 4228112399)) (node (lf 69823350956079) (lf 954846692342661144) (lf 69823350956079) (lf 69823350956079)) (node (lf 1007691) (lf 1071972720797663268) (lf 1007691) (lf 1007691)) (node (lf 16980598971) (lf 8707655917696434176020) (lf 16980598971) (lf 16980598971))) (node (node (lf 1400875) (lf 1135014320964337722) (lf 1400875) (lf 1400875)) (node (lf 125908377215173) (lf 7600878308063751618604) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 1099000916437008432) (lf 7852630117) (lf 7852630117)) (node (lf 3449251) (lf 8781442903887011250214) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 3178789) (lf 9002947947960004640806) (lf 155659)) (node (lf 33538393350187) (lf 1008919579315667022) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893165191) (lf 1008900882987483180) (lf 13893165191) (lf 13893165191)) (node (lf 7047274535) (lf 130856849883192) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885804043) (lf 3490121) (lf 855780690384879664) (lf 2885804043)) (node (lf 8781505959783715651750) (lf 109963377180726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523106831) (lf 864793391492759610) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 8781289765007005958152) (lf 1957999) (lf 1957999))) (node (node (lf 14295408773) (lf 3449251) (lf 1153035862406725692) (lf 14295408773)) (node (lf 1405189058732695606) (lf 7084324427007554584600) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 103367511432038938879508502) (lf 1004392886386851854) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712114405) (lf 9445831918823750402056) (lf 16712114405) (lf 16712114405))) (node (node (lf 1351843) (lf 1032227) (lf 1351843) (lf 1351843)) (node (lf 105015911243935) (lf 7084333437505344225310) (lf 105015911243935) (lf 105015911243935)) (node (lf 794719) (lf 1071979318001647654) (lf 794719) (lf 794719)) (node (lf 139105000128748) (lf 9002776810074652622884) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1089541) (lf 3309867) (lf 8707664936990316838954) (lf 1089541)) (node (lf 130303739125925) (lf 102264782405656) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455614661) (lf 837765196658720814) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121032805) (lf 134155384815676) (lf 8121032805) (lf 8121032805))) (node (node (lf 1679533) (lf 3359063) (lf 8781695110963702595632) (lf 1679533)) (node (lf 1466419) (lf 12483280954) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 9298276011418640646208) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449976881) (lf 8560036922513145774088) (lf 7449976881) (lf 7449976881))) (node (node (lf 3825410071) (lf 3473791) (lf 8707800055974254477374) (lf 3825410071)) (node (lf 138001528610995) (lf 783709906502271000) (lf 138001528610995) (lf 138001528610995)) (node (lf 1777753) (lf 1153044109683851278) (lf 1777753) (lf 1777753)) (node (lf 66528440393785) (lf 8560054940210190172174) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10847144907794593103878) (lf 954870333990141982) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362575929) (lf 837756400565698590) (lf 4362575929) (lf 4362575929)) (node (lf 843877) (lf 1044951123436044330) (lf 843877) (lf 843877)) (node (lf 8658083905) (lf 1044925280483246116) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 13221798021) (lf 3408183) (lf 1098971775351881770) (lf 13221798021)) (node (lf 34637770743847) (lf 112160789856286) (lf 34637770743847) (lf 34637770743847)) (node (lf 5302231115) (lf 9298086850338686091310) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133265261412394) (lf 1062965523690389572) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 783713206178758790) (lf 3514795) (lf 129749620326456) (lf 783713206178758790)) (node (lf 16443023509) (lf 113263388508236) (lf 16443023509) (lf 16443023509)) (node (lf 1008921229322191048) (lf 9150593983432754987092) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8657707057) (lf 8707655911099364409352) (lf 8657707057) (lf 8657707057))) (node (node (lf 1269907) (lf 13087653934) (lf 9445831958406169002064) (lf 1269907)) (node (lf 11658900736126696767532) (lf 9150449835259330035736) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16711950553) (lf 1004400584444756004) (lf 16711950553) (lf 16711950553)) (node (lf 9445854497302812360920) (lf 1098956382189092878) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15637815463) (lf 1116999921649516590) (lf 15637815463) (lf 15637815463)) (node (lf 581699) (lf 954849990877544478) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 1004407182319927344) (lf 1990891) (lf 1990891)) (node (lf 141304157634784) (lf 9445795905419894161444) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 9003056036550084984874) (lf 7305658333200028598407)) (node (lf 105015240155303) (lf 136350985551916) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249052440094493458500) (lf 864791192469504054) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 8389501005) (lf 1153049062921994344) (lf 8389501005) (lf 8389501005))) (node (node (lf 46730922074117) (lf 3162479) (lf 1099008059235991608) (lf 46730922074117)) (node (lf 93696104730989123407855638) (lf 138553498501216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762089264516544363790356) (lf 950357387037261832) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528306159701) (lf 7231979435594699227144) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 999886538786652302) (lf 13691805772) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216705591) (lf 9298275989428408090648) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056415) (lf 1153044111160246308) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 855765297222090772) (lf 2072701) (lf 2072701))) (node (node (lf 90068884532267570048622626) (lf 954870336271843392) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8412670172896167502018) (lf 9150422824656682041388) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 122607492366386) (lf 7852564517) (lf 7852564517)) (node (lf 3211529) (lf 936839987327336486) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 9003083055948826001446) (lf 1204357)) (node (lf 59927477723179) (lf 116561319805012) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729259987013) (lf 7084369475098456277038) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 122608297689148) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171595) (lf 3490125) (lf 1062946276330930224) (lf 1171595)) (node (lf 8781505959233624260750) (lf 123157516910646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465358) (lf 8265069188806141919290) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 7674512142180183867400) (lf 7449731119) (lf 7449731119))) (node (node (lf 3691241495) (lf 3219847) (lf 1153049056546455612) (lf 3691241495)) (node (lf 34638710399027) (lf 7822194189957278826520) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023641) (lf 950356287928270862) (lf 2023641) (lf 2023641)) (node (lf 9298276040563618513108) (lf 6272631653468280750094) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1351717) (lf 878288798956634136) (lf 1351717) (lf 1351717)) (node (lf 864796144299327646) (lf 9297942726354516951070) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843423) (lf 950357389318963242) (lf 1843423) (lf 1843423)) (node (lf 115457138711704186097745982) (lf 7674638258362913259556) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2483200005) (lf 3359023) (lf 936842186350592042) (lf 2483200005)) (node (lf 15906250925) (lf 113259898847256) (lf 15906250925) (lf 15906250925)) (node (lf 128107132035269) (lf 7527172397661583638574) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 140752454680636) (lf 15638257865) (lf 15638257865))) (node (node (lf 9961448981879698046982) (lf 3490135) (lf 9445795912016963928112) (lf 9961448981879698046982)) (node (lf 11289920815357025861650) (lf 116561118134336) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5436465229) (lf 954873080621727816) (lf 5436465229) (lf 5436465229)) (node (lf 8657952849) (lf 765686707470549000) (lf 8657952849) (lf 8657952849))) (node (node (lf 3825410057) (lf 10939990040) (lf 9003074061943710777406) (lf 3825410057)) (node (lf 138001260109995) (lf 9150404799263056248856) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973385241) (lf 1004399483859370004) (lf 5973385241) (lf 5973385241)) (node (lf 66528306077753) (lf 792711603769704462) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745419399) (lf 1134996726899245086) (lf 11745419399) (lf 11745419399)) (node (lf 8657575997) (lf 7822284265248361283614) (lf 8657575997) (lf 8657575997)) (node (lf 942183) (lf 1071972721200316458) (lf 942183) (lf 942183)) (node (lf 70926889590849) (lf 7674701308757696561188) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2617368583) (lf 3211577) (lf 8560145027595900534826) (lf 2617368583)) (node (lf 61027123585067) (lf 136350046027806) (lf 61027123585067) (lf 61027123585067)) (node (lf 13893214411) (lf 954858786970566702) (lf 13893214411) (lf 13893214411)) (node (lf 15906726059) (lf 1044951125986181200) (lf 15906726059) (lf 15906726059))) (node (node (lf 927837191354310790) (lf 3260771) (lf 1044939574134423608) (lf 927837191354310790)) (node (lf 16375906452) (lf 138552156323916) (lf 16375906452) (lf 16375906452)) (node (lf 123159329751240) (lf 1117015861346893920) (lf 123159329751240) (lf 123159329751240)) (node (lf 13577380159482652917808) (lf 855758700152291336) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 10671579275) (lf 12483584058) (lf 9003083092232709718120) (lf 10671579275)) (node (lf 35738356244535) (lf 900803496814116888) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711884953) (lf 122606552842276) (lf 16711884953) (lf 16711884953)) (node (lf 1153058410315186392) (lf 6494019607249497178132) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 15637717129) (lf 1008913531129298998) (lf 15637717129) (lf 15637717129)) (node (lf 1663171) (lf 1134993975972691998) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1004417077924724784) (lf 1990819) (lf 1990819)) (node (lf 141303889002688) (lf 7231889380094826070054) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 9740205143286557491204) (lf 3547567) (lf 9445795908718429044778) (lf 9740205143286557491204)) (node (lf 131404458762415) (lf 102266258800686) (lf 131404458762415) (lf 131404458762415)) (node (lf 12249124504285802504260) (lf 918834387998048310) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 110016824868412175078228012) (lf 1099008066416705644) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10268876947) (lf 3441009) (lf 1044939574134423612) (lf 10268876947)) (node (lf 105015642841239) (lf 16912466044) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704470204565) (lf 1004407179635572744) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329300565) (lf 8781505937789120135176) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 8191210140077751713934) (lf 14228414548) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638307647519) (lf 6715389548831227346974) (lf 34638307647519) (lf 34638307647519)) (node (lf 1728667) (lf 1004399485067329574) (lf 1728667) (lf 1728667)) (node (lf 114852675792889672658419804) (lf 8707908119275567382548) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 102816082665643) (lf 107215269642304) (lf 102816082665643) (lf 102816082665643)) (node (lf 8412670172895966150788) (lf 7822338316140471222316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 1062965522482430002) (lf 15638241477) (lf 15638241477)) (node (lf 3162383) (lf 1044926379994873894) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 792726996932493354) (lf 1204359)) (node (lf 59927477723173) (lf 123158389571680) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120437257) (lf 9150404811357684154414) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 122609505796156) (lf 16577847527) (lf 16577847527))) (node (node (lf 10403045515) (lf 3457359) (lf 7231979457584931782704) (lf 10403045515)) (node (lf 4362477615) (lf 105565599039546) (lf 4362477615) (lf 4362477615)) (node (lf 114912858300559) (lf 9298276008120105762874) (lf 114912858300559) (lf 114912858300559)) (node (lf 131407344877742) (lf 7674584199774221926408) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12282175639) (lf 3441021) (lf 1099009158747635772) (lf 12282175639)) (node (lf 67624059232299) (lf 6862972505321892069400) (lf 67624059232299) (lf 67624059232299)) (node (lf 1728663) (lf 122605076447246) (lf 1728663) (lf 1728663)) (node (lf 8523800631) (lf 8707601871202370748430) (lf 8523800631) (lf 8523800631))) (node (node (lf 1315106069256880132) (lf 900809545872900120) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1581121) (lf 7600878300367170224158) (lf 1581121) (lf 1581121)) (node (lf 8657838161) (lf 116009885728810) (lf 8657838161) (lf 8657838161)) (node (lf 70927023841401) (lf 9445525689442251440164) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 10000343173) (lf 3211569) (lf 1098971775351849002) (lf 10000343173)) (node (lf 26941189349415) (lf 138548666662936) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035209) (lf 900815591442022446) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016073) (lf 1044957721847988286) (lf 16712016073) (lf 16712016073))) (node (node (lf 81605370723245044522893318) (lf 3440987) (lf 1062947375842558002) (lf 81605370723245044522893318)) (node (lf 12550824083) (lf 12885934144) (lf 12550824083) (lf 12550824083)) (node (lf 53331750395977) (lf 9298167931624653324364) (lf 53331750395977) (lf 53331750395977)) (node (lf 7315726417) (lf 8560054936911655288840) (lf 7315726417) (lf 7315726417))) (node (node (lf 972861642219094152) (lf 10603749406) (lf 9003056050843736145988) (lf 972861642219094152)) (node (lf 1126004372998013082) (lf 7527109335172172431384) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 8120901705) (lf 1062965520469164052) (lf 8120901705) (lf 8120901705)) (node (lf 113643749955258445950812216) (lf 8781442890692871716878) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15503515783) (lf 918841537910636588) (lf 15503515783) (lf 15503515783)) (node (lf 96718788228421268288241712) (lf 9150485867354883948574) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925349) (lf 1153037514493132842) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 8707800041680603316260) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 8560172049193664806954) (lf 10134560903)) (node (lf 61026049777679) (lf 100067101294636) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893197963) (lf 9298276001523035996206) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 1071979320820219984) (lf 16846250155) (lf 16846250155))) (node (node (lf 3422773267) (lf 3211625) (lf 936856480001851448) (lf 3422773267)) (node (lf 34638441930791) (lf 136353267253326) (lf 34638441930791) (lf 34638441930791)) (node (lf 680003) (lf 1004380791356112904) (lf 680003) (lf 680003)) (node (lf 7852679219) (lf 855758700152324104) (lf 7852679219) (lf 7852679219))) (node (node (lf 1269909) (lf 12886237248) (lf 9445831973799331790956) (lf 1269909)) (node (lf 35738356211759) (lf 8265069170114444247064) (lf 35738356211759) (lf 35738356211759)) (node (lf 761883) (lf 1004417077119418404) (lf 761883) (lf 761883)) (node (lf 8389615675) (lf 792714902036152340) (lf 8389615675) (lf 8389615675))) (node (node (lf 1044931881714614408) (lf 878307492936286266) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 97926681115941660810297348) (lf 8264925065921484406828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 1062972119417978928) (lf 7315726437) (lf 7315726437)) (node (lf 3252619) (lf 792724797640802342) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110511187370119) (lf 3293509) (lf 8707664940288851722288) (lf 110511187370119)) (node (lf 131403384971431) (lf 113261375242286) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980293) (lf 9298167919530025418806) (lf 13758980293) (lf 13758980293)) (node (lf 139104127590573) (lf 1099009165928333422) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268876933) (lf 3178869) (lf 1153025966801928252) (lf 10268876933)) (node (lf 1107989974220161174) (lf 7379409281792660979736) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1098995421161226388) (lf 1004417075240370184) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139104933028083) (lf 8707800026287440527368) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6510092313) (lf 15033172035) (lf 6510092313) (lf 6510092313)) (node (lf 106115691405495) (lf 7600833264370896437278) (lf 106115691405495) (lf 106115691405495)) (node (lf 1126021966727823514) (lf 1004407181648838694) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 114852675792886373586534460) (lf 6494019616045590200356) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 102816082649227) (lf 1117002671837872200) (lf 102816082649227) (lf 102816082649227)) (node (lf 4899528711) (lf 918828890439909420) (lf 4899528711) (lf 4899528711)) (node (lf 15906676901) (lf 14965768248) (lf 15906676901) (lf 15906676901)) (node (lf 3277077) (lf 8560145025396877279270) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 8707745999584586399782) (lf 155653)) (node (lf 8633913991695749628042) (lf 1117004870861127756) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15503794375) (lf 9298113870836938735660) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 127557509644344) (lf 1892455) (lf 1892455))) (node (node (lf 13490135177) (lf 3408201) (lf 1062946276330897456) (lf 13490135177)) (node (lf 131404458746023) (lf 11677974574) (lf 131404458746023) (lf 131404458746023)) (node (lf 15906480325) (lf 8265006138411358617658) (lf 15906480325) (lf 15906480325)) (node (lf 1135037413930401964) (lf 639585917903945736) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1220741) (lf 3375481) (lf 1044949469739221052) (lf 1220741)) (node (lf 66524279136281) (lf 9297870665461944008728) (lf 66524279136281) (lf 66524279136281)) (node (lf 974919) (lf 1098994316682887176) (lf 974919) (lf 974919)) (node (lf 139104933028069) (lf 8781713103371979554824) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 319523) (lf 16912769148) (lf 319523) (lf 319523)) (node (lf 106115691307167) (lf 774706005782396958) (lf 106115691307167) (lf 106115691307167)) (node (lf 8389369941) (lf 1044957720237375526) (lf 8389369941) (lf 8389369941)) (node (lf 1153060609606975724) (lf 8560054952304818077732) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1597579) (lf 3195179) (lf 8781442906086034505770) (lf 1597579)) (node (lf 11879686315) (lf 94568200896536) (lf 11879686315) (lf 11879686315)) (node (lf 99135754527527676485877828) (lf 7822257252446690033710) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 130856044576828) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1679499) (lf 3424597) (lf 8707800048277673082928) (lf 1679499)) (node (lf 12953460911) (lf 123157785346106) (lf 12953460911) (lf 12953460911)) (node (lf 8191291231262545068174) (lf 9150593972437638709312) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449976937) (lf 7010510420318724866056) (lf 7449976937) (lf 7449976937))) (node (node (lf 12282159239) (lf 3383707) (lf 8707746012778725933118) (lf 12282159239)) (node (lf 94905178124557991190806554) (lf 8264925054926368129048) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1630359) (lf 1062965520066510862) (lf 1630359) (lf 1630359)) (node (lf 16577781943) (lf 765690006005432334) (lf 16577781943) (lf 16577781943))) (node (node (lf 1368103) (lf 819744752982736926) (lf 1368103) (lf 1368103)) (node (lf 4362592313) (lf 7822257243650597011486) (lf 4362592313) (lf 4362592313)) (node (lf 140752589668568) (lf 1004410480452206634) (lf 140752589668568) (lf 140752589668568)) (node (lf 70927023808609) (lf 855774093315112996) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1613957) (lf 3277107) (lf 1044928579018129450) (lf 1613957)) (node (lf 26941189316623) (lf 102265185058846) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262142083443769480) (lf 7822347324439237607470) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 1153044112905076798) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124955783) (lf 3440993) (lf 107756703416376) (lf 113810124955783)) (node (lf 12013838485) (lf 136352864600136) (lf 12013838485) (lf 12013838485)) (node (lf 123709085573325) (lf 9150593980134220103758) (lf 123709085573325) (lf 123709085573325)) (node (lf 8657903697) (lf 792708304966385672) (lf 8657903697) (lf 8657903697))) (node (node (lf 1269787) (lf 13087637548) (lf 9445777915210640457808) (lf 1269787)) (node (lf 68723570860077) (lf 837753102030815256) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711885013) (lf 1004396186398179364) (lf 16711885013) (lf 16711885013)) (node (lf 141303956283625) (lf 1044913185855340558) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 11208532105) (lf 954858789453594670) (lf 11208532105) (lf 11208532105)) (node (lf 140750441922736) (lf 927828393113272350) (lf 140750441922736) (lf 140750441922736)) (node (lf 1990887) (lf 122607358115888) (lf 1990887) (lf 1990887)) (node (lf 141304224751809) (lf 9445777891021384646692) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13355835527) (lf 3326269) (lf 9445669807928862441514) (lf 13355835527)) (node (lf 105015240155307) (lf 113261241024556) (lf 105015240155307) (lf 105015240155307)) (node (lf 59928820162629) (lf 9150422830154240180278) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315742797) (lf 1071984269629177960) (lf 7315742797) (lf 7315742797))) (node (node (lf 7748434236364146507923) (lf 3195245) (lf 1062963868517138488) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 138552693194836) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 950352988990685192) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 1071931485487333384) (lf 16846315699) (lf 16846315699))) (node (node (lf 86441664369572064459407374) (lf 13423370312) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956063) (lf 9150593950447406153752) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007643) (lf 1071979317867429924) (lf 1007643) (lf 1007643)) (node (lf 16846315707) (lf 8781442893991406600212) (lf 16846315707) (lf 16846315707))) (node (node (lf 32438747504683) (lf 107214866989114) (lf 32438747504683) (lf 32438747504683)) (node (lf 117111478853765) (lf 9150404810258172526636) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 1153037514895786032) (lf 7315693637) (lf 7315693637)) (node (lf 3514795) (lf 8707664934791293583398) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 9445669805729839185958) (lf 77978150488493595035746308)) (node (lf 59926672416811) (lf 1008922877850550356) (lf 59926672416811) (lf 59926672416811)) (node (lf 15503777927) (lf 1116987274044571692) (lf 15503777927) (lf 15503777927)) (node (lf 7449927719) (lf 140746078969912) (lf 7449927719) (lf 7449927719))) (node (node (lf 5033287691) (lf 3375437) (lf 882802288551755824) (lf 5033287691)) (node (lf 8781442908838841073806) (lf 112162400469046) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028331806735) (lf 7600959380553625829434) (lf 61028331806735) (lf 61028331806735)) (node (lf 8523735147) (lf 6272559592575707807752) (lf 8523735147) (lf 8523735147))) (node (node (lf 1237015) (lf 3473785) (lf 1062977062656868412) (lf 1237015)) (node (lf 1405189058262908952) (lf 7379472332187444281368) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1777875) (lf 1004393985898496014) (lf 1777875) (lf 1777875)) (node (lf 16712114389) (lf 6272559595874242691086) (lf 16712114389) (lf 16712114389))) (node (node (lf 1368227) (lf 1335422) (lf 1368227) (lf 1368227)) (node (lf 105015642808479) (lf 7527055295275178770462) (lf 105015642808479) (lf 105015642808479)) (node (lf 778319) (lf 1098994318696153126) (lf 778319) (lf 778319)) (node (lf 140754468897004) (lf 9445498667844487168036) (lf 140754468897004) (lf 140754468897004)))) (node (node (node (lf 1409359877) (lf 3375405) (lf 93462515351594) (lf 1409359877)) (node (lf 15906218155) (lf 105563317338136) (lf 15906218155) (lf 15906218155)) (node (lf 128106595147973) (lf 7600923345159537033262) (lf 128106595147973) (lf 128106595147973)) (node (lf 8121032777) (lf 140746078969916) (lf 8121032777) (lf 8121032777))) (node (node (lf 112161729888388) (lf 3408215) (lf 9445777897618454413360) (lf 112161729888388)) (node (lf 11289668611578869858322) (lf 109964048269376) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1712209) (lf 1116998269160849472) (lf 1712209) (lf 1712209)) (node (lf 8657952873) (lf 8707610875103090622472) (lf 8657952873) (lf 8657952873))) (node (node (lf 1677893641) (lf 3506559) (lf 9002947961154144174142) (lf 1677893641)) (node (lf 105015911211163) (lf 7379517368183718068248) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288981) (lf 950352989795991572) (lf 6510288981) (lf 6510288981)) (node (lf 66528440295481) (lf 8707628892800135020558) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10847144912192639614982) (lf 1008895937332641822) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 70922862567481) (lf 7379562407478526738462) (lf 70922862567481) (lf 70922862567481)) (node (lf 876645) (lf 1044957720505810986) (lf 876645) (lf 876645)) (node (lf 70927023611969) (lf 1062939679261163556) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1105927) (lf 3424567) (lf 1153014971685634090) (lf 1105927)) (node (lf 25841409253391) (lf 113260301500446) (lf 25841409253391) (lf 25841409253391)) (node (lf 7181279307) (lf 8265096203806836424750) (lf 7181279307) (lf 7181279307)) (node (lf 16040960235) (lf 1062972120760156228) (lf 16040960235) (lf 16040960235))) (node (node (lf 927828394254614662) (lf 3162467) (lf 130849266171960) (lf 927828394254614662)) (node (lf 11946721428) (lf 116561923440716) (lf 11946721428) (lf 11946721428)) (node (lf 1008921229322191048) (lf 1008922873220038740) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13577380159482921549904) (lf 8781442887394336833544) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 1269899) (lf 12215148598) (lf 8781713156148537688168) (lf 1269899)) (node (lf 1423205656265465914) (lf 7527172385566955733016) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15101272217) (lf 116009483042852) (lf 15101272217) (lf 15101272217)) (node (lf 1153058410315284712) (lf 1152999578522845198) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 15637733513) (lf 107214061682734) (lf 15637733513) (lf 15637733513)) (node (lf 614467) (lf 9150593953745941037086) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 950367285326413872) (lf 1925315) (lf 1925315)) (node (lf 141304157634752) (lf 6494019617145101828134) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 1122313) (lf 3440961) (lf 9445777894319919530026) (lf 1122313)) (node (lf 97318524477583) (lf 138550008840236) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124497688531386436) (lf 900819989488533558) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389500973) (lf 1071986467847127148) (lf 8389500973) (lf 8389500973))) (node (node (lf 1243006692703223812) (lf 3285391) (lf 1153051255569743928) (lf 1243006692703223812)) (node (lf 93696104730989123407757334) (lf 15033417824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632852) (lf 116007603994632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329415253) (lf 7674701293364533772296) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 999903581552459926) (lf 13825761358) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 34638576082975) (lf 1116976278928293912) (lf 34638576082975) (lf 34638576082975)) (node (lf 1826971) (lf 950352991003951142) (lf 1826971) (lf 1826971)) (node (lf 70926889558077) (lf 1044916484390223892) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 90068884478223274941366282) (lf 1008913531800387648) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7822338331541218279556) (lf 837764097147093036) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 950367285460631602) (lf 6778560549) (lf 6778560549)) (node (lf 3260681) (lf 1062940778772758566) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 9445804913718660546598) (lf 1335429)) (node (lf 33538393350181) (lf 1117015865977405536) (lf 33538393350181) (lf 33538393350181)) (node (lf 40136939708425) (lf 7379517380278345973806) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 116011630624828) (lf 16577798375) (lf 16577798375))) (node (node (lf 1269899) (lf 3359055) (lf 1071953475719888944) (lf 1269899)) (node (lf 1450033) (lf 136351656640566) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929432590) (lf 9150593969139103825978) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438094895) (lf 8707529810309797806088) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10268893331) (lf 3375485) (lf 1071986461069115452) (lf 10268893331)) (node (lf 34638710399019) (lf 9150359763266782461976) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777815) (lf 1004399483456716814) (lf 1777815) (lf 1777815)) (node (lf 2023543) (lf 738668408241160206) (lf 2023543) (lf 2023543))) (node (node (lf 1315075282931302404) (lf 878296495538143256) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 864796144299262110) (lf 783713205037154334) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1827023) (lf 1004400584847409194) (lf 1827023) (lf 1827023)) (node (lf 115457138711701987074490430) (lf 8560081973902582349860) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 4630683653) (lf 3457327) (lf 1044928579018096682) (lf 4630683653)) (node (lf 15906218149) (lf 116558433779736) (lf 15906218149) (lf 15906218149)) (node (lf 114912455598217) (lf 7822320302841473335342) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899593) (lf 1004410481794383934) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9961593105863866925062) (lf 3539287) (lf 9445804919216218685488) (lf 9961593105863866925062)) (node (lf 12550856883) (lf 123158187999296) (lf 12550856883) (lf 12550856883)) (node (lf 53331750412361) (lf 1008916276150272072) (lf 53331750412361) (lf 53331750412361)) (node (lf 8657952817) (lf 7010528434717234380808) (lf 8657952817) (lf 8657952817))) (node (node (lf 5973155865) (lf 10201096216) (lf 9003083069142965534782) (lf 5973155865)) (node (lf 855786745484361882) (lf 9297978751853001097240) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510288969) (lf 116008409333780) (lf 6510288969) (lf 6510288969)) (node (lf 70926621024313) (lf 7231916388498450808846) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 15503581351) (lf 1135014319085289502) (lf 15503581351) (lf 15503581351)) (node (lf 4362543153) (lf 8265006123018195828766) (lf 4362543153) (lf 4362543153)) (node (lf 942187) (lf 1071979318270083114) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 8707718976887310499876) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 4764852231) (lf 3277113) (lf 8707718980185845383210) (lf 4764852231)) (node (lf 61026049810447) (lf 138549069316126) (lf 61026049810447) (lf 61026049810447)) (node (lf 15772262603) (lf 9150593962542034059310) (lf 15772262603) (lf 15772262603)) (node (lf 16846282987) (lf 1062965524495695952) (lf 16846282987) (lf 16846282987))) (node (node (lf 7600842271574514024582) (lf 3309923) (lf 1062953972912341048) (lf 7600842271574514024582)) (node (lf 1499191) (lf 13691240524) (lf 1499191) (lf 1499191)) (node (lf 123159329734856) (lf 1135030259856408672) (lf 123159329734856) (lf 123159329734856)) (node (lf 13577380158383141290032) (lf 882780298319167496) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 12550660251) (lf 12482797626) (lf 9445804950002544263272) (lf 12550660251)) (node (lf 35738356244527) (lf 8265060162915189489688) (lf 35738356244527) (lf 35738356244527)) (node (lf 9150593986187708924056) (lf 1004407181514620964) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 1153058410180968664) (lf 765693304271880212) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 15637815433) (lf 1116999922186387510) (lf 15637815433) (lf 15637815433)) (node (lf 1613893) (lf 6715398563727063498796) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 1044951123838697520) (lf 1597603) (lf 1597603)) (node (lf 1157563659344150720) (lf 7674611237864660615206) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1188989885655097350) (lf 3178821) (lf 9445804915917683802154) (lf 1188989885655097350)) (node (lf 131403519221903) (lf 105564793733166) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323595) (lf 927841587252805686) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639757) (lf 1153051261139943532) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10268876947) (lf 3457393) (lf 1062953972912341052) (lf 10268876947)) (node (lf 135802505322675) (lf 6346391613663047041048) (lf 135802505322675) (lf 135802505322675)) (node (lf 1098997070630109380) (lf 936823494854443016) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13724936103172250681444) (lf 7674728314962298044424) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 4362330137) (lf 14228676692) (lf 4362330137) (lf 4362330137)) (node (lf 69823216672815) (lf 6862963501421172195358) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056395) (lf 122606687027238) (lf 2056395) (lf 2056395)) (node (lf 114852675792889672658419772) (lf 8781713109969049321492) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 129204361732267) (lf 918844288233209928) (lf 129204361732267) (lf 129204361732267)) (node (lf 1630279) (lf 8265060173910305767468) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 1062972119552196658) (lf 15638241445) (lf 15638241445)) (node (lf 3244303) (lf 1062940778772791334) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 7010555475006696325162) (lf 1335431)) (node (lf 11068532859376786292772) (lf 1135043458626453624) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 57730333745221) (lf 9297978763947629002798) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 127557509644348) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 3490127) (lf 9002866888664269963312) (lf 11476787339)) (node (lf 4362477613) (lf 109963645616186) (lf 4362477613) (lf 4362477613)) (node (lf 114912858267791) (lf 1116994970625966138) (lf 114912858267791) (lf 114912858267791)) (node (lf 1076488969238724782) (lf 8707601867903835865096) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10671546515) (lf 3473789) (lf 1153052355081388092) (lf 10671546515)) (node (lf 34638576115755) (lf 7084333434206809341976) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827015) (lf 1004407180038225934) (lf 1827015) (lf 1827015)) (node (lf 16712130803) (lf 8781388847497343172622) (lf 16712130803) (lf 16712130803))) (node (node (lf 10773348923200854310916) (lf 954870333587488792) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356260921) (lf 8264961087021922041886) (lf 35738356260921) (lf 35738356260921)) (node (lf 106390194929471084095537232) (lf 122606955495466) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658083965) (lf 90163980468260) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 11074084997) (lf 3244337) (lf 1153014971685601322) (lf 11074084997)) (node (lf 34637904994347) (lf 10201579544) (lf 34637904994347) (lf 34637904994347)) (node (lf 8560262142083443769540) (lf 7822338317239982850094) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117020816129425608) (lf 1062965523287736382) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 96217938911371) (lf 3490139) (lf 1153019369732145202) (lf 96217938911371)) (node (lf 16308986035) (lf 112163608428616) (lf 16308986035) (lf 16308986035)) (node (lf 5436448841) (lf 1008918475173527628) (lf 5436448841) (lf 5436448841)) (node (lf 7315726385) (lf 8707628889501600137224) (lf 7315726385) (lf 7315726385))) (node (node (lf 118757524684948) (lf 13087522846) (lf 9445795923012080205892) (lf 118757524684948)) (node (lf 1126002723126591642) (lf 7822257240352062128152) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 5973286937) (lf 1062972117538930708) (lf 5973286937) (lf 5973286937)) (node (lf 113643749955258445145505848) (lf 9002803819577788989454) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 100617059360903) (lf 927836092177694764) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197744817) (lf 8265060166213724373022) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990885) (lf 1153044111562899498) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 9002947946860493013028) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11208302727) (lf 3522875) (lf 8707746001783609655338) (lf 11208302727)) (node (lf 61027123585039) (lf 102266124582956) (lf 61027123585039) (lf 61027123585039)) (node (lf 8634004080183119200394) (lf 1116988373556199470) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 1153037517043269712) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 3260777) (lf 1062957271447273528) (lf 10134659219)) (node (lf 31339772698647) (lf 138552290541646) (lf 31339772698647) (lf 31339772698647)) (node (lf 1745107) (lf 1004384089891045384) (lf 1745107) (lf 1745107)) (node (lf 16577896691) (lf 882780298319200264) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261716) (lf 12885450816) (lf 9445831974898843418734) (lf 1261716)) (node (lf 35738356211743) (lf 927825094578389016) (lf 35738356211743) (lf 35738356211743)) (node (lf 680011) (lf 1044957720103157796) (lf 680011) (lf 680011)) (node (lf 8523833403) (lf 792714902304587796) (lf 8523833403) (lf 8523833403))) (node (node (lf 127554490237064) (lf 900827140340645946) (lf 127554490237064) (lf 127554490237064)) (node (lf 97926681115943859833552900) (lf 783720901618548780) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 1071972721602969648) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 792724797909237798) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13490004103) (lf 3342661) (lf 8781451916583824146480) (lf 13490004103)) (node (lf 105015105904783) (lf 116559910174766) (lf 105015105904783) (lf 105015105904783)) (node (lf 15906480331) (lf 1008906380545622070) (lf 15906480331) (lf 15906480331)) (node (lf 139104127393965) (lf 1153052355081388115) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1253525) (lf 3195253) (lf 936856480001851452) (lf 1253525)) (node (lf 1107986125593821334) (lf 7526983234382605828120) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 729159) (lf 1044957718224109576) (lf 729159) (lf 729159)) (node (lf 16712114419) (lf 8781587002582412951560) (lf 16712114419) (lf 16712114419))) (node (node (lf 1297089473536049176) (lf 15033983072) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 106115691405487) (lf 7822194193255813709854) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510321749) (lf 950367284655325222) (lf 6510321749) (lf 6510321749)) (node (lf 141304224768245) (lf 765702100364902436) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 6862972516324592599178) (lf 1135017070347386952) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6912860231) (lf 7822347323339725979692) (lf 6912860231) (lf 6912860231)) (node (lf 16443547845) (lf 116011227922488) (lf 16443547845) (lf 16443547845)) (node (lf 3424537) (lf 8707718977986822127654) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 90119) (lf 3277089) (lf 8560226090190170095654) (lf 90119)) (node (lf 1417261) (lf 1135019269370642508) (lf 1417261) (lf 1417261)) (node (lf 13490512007) (lf 954857687458938924) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 129756532932664) (lf 7449944167) (lf 7449944167))) (node (node (lf 900803497552822404) (lf 3424585) (lf 1071953475719856176) (lf 900803497552822404)) (node (lf 131403384938639) (lf 102266795671606) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062963875027697860) (lf 9150449853951027707962) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 9298226494919463764140) (lf 7010402333927667777544) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14295408773) (lf 3408249) (lf 1062963868517138492) (lf 14295408773)) (node (lf 66524816023577) (lf 711652312464211992) (lf 66524816023577) (lf 66524816023577)) (node (lf 581655) (lf 1099000913752653832) (lf 581655) (lf 581655)) (node (lf 139104933028053) (lf 9003074032256896827400) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 352291) (lf 16912449603) (lf 352291) (lf 352291)) (node (lf 105015911309487) (lf 6715398556030482104350) (lf 105015911309487) (lf 105015911309487)) (node (lf 8389369933) (lf 1062965521677123622) (lf 8389369933) (lf 8389369933)) (node (lf 140754468946164) (lf 8707628904894762926116) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 1597587) (lf 3244331) (lf 9002803834970951778346) (lf 1597587)) (node (lf 130304007577771) (lf 95667712540696) (lf 130304007577771) (lf 130304007577771)) (node (lf 99135754527527676485877768) (lf 8264979110216524578862) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 130856849883196) (lf 1908841) (lf 1908841))) (node (node (lf 1417349) (lf 3473749) (lf 8781587024572645507120) (lf 1417349)) (node (lf 12953460909) (lf 136351925076026) (lf 12953460909) (lf 12953460909)) (node (lf 8781650092566125297806) (lf 9298167925027583557696) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8657952877) (lf 7231871349203642138632) (lf 8657952877) (lf 8657952877))) (node (node (lf 6715326495144419672198) (lf 3408255) (lf 9002893917958615629886) (lf 6715326495144419672198)) (node (lf 105015911276715) (lf 9150368770466037219352) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023575) (lf 1062972117136277518) (lf 2023575) (lf 2023575)) (node (lf 1117028513516142774) (lf 7231889366900686536718) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 10846928735012479320070) (lf 878301993499017246) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362592305) (lf 8264979101420431556638) (lf 4362592305) (lf 4362592305)) (node (lf 140752589668560) (lf 950373881993625642) (lf 140752589668560) (lf 140752589668560)) (node (lf 70927023808577) (lf 882795691481989156) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11074183301) (lf 3309875) (lf 1062942977796046890) (lf 11074183301)) (node (lf 61026184060967) (lf 105563719991326) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262142083443753096) (lf 8265069182209072152622) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 950373883738456132) (lf 7449960491) (lf 7449960491))) (node (node (lf 113811198697607) (lf 3473761) (lf 114354578489400) (lf 113811198697607)) (node (lf 16443138213) (lf 138551887888456) (lf 16443138213) (lf 16443138213)) (node (lf 123709085573321) (lf 1008919574685155406) (lf 123709085573321) (lf 123709085573321)) (node (lf 8657903665) (lf 792708305234821128) (lf 8657903665) (lf 8657903665))) (node (node (lf 3959676955) (lf 11678277678) (lf 8781713142954398154832) (lf 3959676955)) (node (lf 68723839311917) (lf 7527136356769936703512) (lf 68723839311917) (lf 68723839311917)) (node (lf 14564368537) (lf 950356289404665892) (lf 14564368537) (lf 14564368537)) (node (lf 141303956283609) (lf 1062927584633257998) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 15637733541) (lf 954870335063883822) (lf 15637733541) (lf 15637733541)) (node (lf 17181450416) (lf 8265096195010743402526) (lf 17181450416) (lf 17181450416)) (node (lf 1892547) (lf 116010288382000) (lf 1892547) (lf 1892547)) (node (lf 141304224555201) (lf 8781713118765142343716) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 8707908131370195288106) (lf 11208417415)) (node (lf 97318524510351) (lf 116559775957036) (lf 97318524510351) (lf 97318524510351)) (node (lf 59929625468997) (lf 9297996782744185028662) (lf 59929625468997) (lf 59929625468997)) (node (lf 8389501029) (lf 1099005866588143720) (lf 8389501029) (lf 8389501029))) (node (node (lf 1220629) (lf 3244397) (lf 1062977062656868408) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 14228111444) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 1004396184519131144) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 1098953083654209544) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 105014032031887) (lf 13691543628) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638576148527) (lf 9298167903037351002136) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584825608356753915930) (lf 1099000915631702052) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16846250171) (lf 81367887446036) (lf 16846250171) (lf 16846250171))) (node (node (lf 58827831877675) (lf 900827140743299136) (lf 58827831877675) (lf 58827831877675)) (node (lf 125908377247941) (lf 819749698637578284) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 1153044111965552688) (lf 7315693605) (lf 7315693605)) (node (lf 3383707) (lf 91263492096038) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 8707908129171172032550) (lf 1106053)) (node (lf 33538124898341) (lf 1117009268907638868) (lf 33538124898341) (lf 33538124898341)) (node (lf 8486430125394151096454) (lf 1135001672554086444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986798631) (lf 140751649374264) (lf 7986798631) (lf 7986798631))) (node (node (lf 2885902347) (lf 3391821) (lf 936845484885508144) (lf 2885902347)) (node (lf 8781505959783715651726) (lf 113261912113206) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465414) (lf 8265042167208377647162) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523735119) (lf 6493920521460625080328) (lf 8523735119) (lf 8523735119))) (node (node (lf 2080579607) (lf 3506553) (lf 1071984262045827132) (lf 2080579607)) (node (lf 1405189058732695576) (lf 7527046284777389129752) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1827033) (lf 950352989393338382) (lf 1827033) (lf 1827033)) (node (lf 16980549861) (lf 6493920524759159963662) (lf 16980549861) (lf 16980549861))) (node (node (lf 1400995) (lf 1032259) (lf 1400995) (lf 1400995)) (node (lf 7084410014100092207262) (lf 7600842271570151194654) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1040479) (lf 950356289807319082) (lf 1040479) (lf 1040479)) (node (lf 115457138711704186634747998) (lf 792723698129174564) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 2483101701) (lf 3391789) (lf 855777391849963562) (lf 2483101701)) (node (lf 11879686309) (lf 109961363914776) (lf 11879686309) (lf 11879686309)) (node (lf 128107132035271) (lf 8265006131814288850990) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196222757368004680) (lf 140751649374268) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1171471) (lf 3424599) (lf 8781713125362212110384) (lf 1171471)) (node (lf 11289920815357227327522) (lf 112163071557696) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 44535523156041) (lf 1135012667670364224) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449944145) (lf 6494019600652427411464) (lf 7449944145) (lf 7449944145))) (node (node (lf 3825410069) (lf 3539327) (lf 8707908142365311565886) (lf 3825410069)) (node (lf 138001528610987) (lf 7527091320773662916632) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973385289) (lf 1004396185324437524) (lf 5973385289) (lf 5973385289)) (node (lf 70926621122665) (lf 8781415869095107444750) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 88859811120685952352403462) (lf 1008913529518686238) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362575921) (lf 7527136360068471586846) (lf 4362575921) (lf 4362575921)) (node (lf 942181) (lf 1062965521945559082) (lf 942181) (lf 942181)) (node (lf 8658067577) (lf 1071946878650122276) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1006706695) (lf 3522871) (lf 7231979454286396899370) (lf 1006706695)) (node (lf 61026049810471) (lf 116558836432926) (lf 61026049810471) (lf 61026049810471)) (node (lf 5167996939) (lf 9150539919346505515054) (lf 5167996939) (lf 5167996939)) (node (lf 16846266603) (lf 1098994320709419076) (lf 16846266603) (lf 16846266603))) (node (node (lf 927837190347636870) (lf 3195235) (lf 134148203708472) (lf 927837190347636870)) (node (lf 16376021156) (lf 123158993305676) (lf 16376021156) (lf 16376021156)) (node (lf 114912791199944) (lf 1135023662786642004) (lf 114912791199944) (lf 114912791199944)) (node (lf 13577380159482921549872) (lf 7674647250169005228040) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 1532059) (lf 12214362166) (lf 9003074085033454960744) (lf 1532059)) (node (lf 1423205656265465900) (lf 7822320290746845429784) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 16711885001) (lf 122606552809508) (lf 16711885001) (lf 16711885001)) (node (lf 1153058410315284696) (lf 8781505941087655018510) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 11879620745) (lf 878304194132918326) (lf 11879620745) (lf 11879620745)) (node (lf 1614019) (lf 9298167906335885885470) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 1004410480854859824) (lf 1925283) (lf 1925283)) (node (lf 1157563659344150720) (lf 765703199876530214) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1188963496369373188) (lf 3473729) (lf 8781713122063677227050) (lf 1188963496369373188)) (node (lf 131403519221927) (lf 11543756844) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249124504285802504266) (lf 9150503894947532996662) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7315497005) (lf 1071986468652433516) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182981044251920580612) (lf 3375473) (lf 882809985133166652) (lf 10182981044251920580612)) (node (lf 93696104730988573316399126) (lf 138555109113976) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704738771141) (lf 116007604027400) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727597867093) (lf 8560145008904202862600) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 999903581552459918) (lf 13825065027) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216705583) (lf 1134990677437808664) (lf 69823216705583) (lf 69823216705583)) (node (lf 1728715) (lf 1004396186532397094) (lf 1728715) (lf 1728715)) (node (lf 70926889492541) (lf 1062930883168141332) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 90068884532266470469812234) (lf 1116999922857476160) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8412634141899923931268) (lf 864785694911365164) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 1004410480989077554) (lf 15906709733) (lf 15906709733)) (node (lf 3293449) (lf 882796790993616934) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 6567833617236861780010) (lf 1597573)) (node (lf 59926672416805) (lf 1135030264486920288) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259986953) (lf 7822239238048180518958) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 122608700391484) (lf 15638257863) (lf 15638257863))) (node (node (lf 1400971) (lf 3408207) (lf 1098975073886765104) (lf 1400971)) (node (lf 35737416622125) (lf 138550679928886) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644899552838074382) (lf 9298167921729048674362) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110621361574202983892762670) (lf 6272631650169745866760) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10671562903) (lf 3391869) (lf 1099008059235991612) (lf 10671562903)) (node (lf 33539064487979) (lf 9297933715856727310360) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728711) (lf 122605076414478) (lf 1728711) (lf 1728711)) (node (lf 8523817079) (lf 7674584203072756809742) (lf 8523817079) (lf 8523817079))) (node (node (lf 1315106069726666786) (lf 878297595049787416) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 864796144030826654) (lf 6863008537417445982238) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826975) (lf 116009885696042) (lf 1826975) (lf 1826975)) (node (lf 115457101795695841518534718) (lf 8707655926492527198244) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630814725) (lf 3522863) (lf 1062942977796014122) (lf 4630814725)) (node (lf 1062946280693907620) (lf 123155503644696) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107668906181) (lf 9150485876150976970798) (lf 128107668906181) (lf 128107668906181)) (node (lf 16712016101) (lf 950373883335802942) (lf 16712016101) (lf 16712016101))) (node (node (lf 9961593105864873598986) (lf 3359067) (lf 9445831940813982957616) (lf 9961593105864873598986)) (node (lf 12282388627) (lf 136352327729216) (lf 12282388627) (lf 12282388627)) (node (lf 5436465225) (lf 9298276015816687157320) (lf 5436465225) (lf 5436465225)) (node (lf 7449747505) (lf 7231889363602151653384) (lf 7449747505) (lf 7449747505))) (node (node (lf 84628054252196339615170568) (lf 13087473688) (lf 9445804926912800079934) (lf 84628054252196339615170568)) (node (lf 1126004372998078634) (lf 819738703521300504) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8120967257) (lf 1004410478975811604) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955258445950943320) (lf 8560081961807954444302) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12282290311) (lf 107212987940894) (lf 12282290311) (lf 12282290311)) (node (lf 8657575993) (lf 864777998329970718) (lf 8657575993) (lf 8657575993)) (node (lf 106994141370981130044981282) (lf 1098994318964588586) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 8781505953182282924068) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4765048839) (lf 3309881) (lf 8781505956480817807402) (lf 4765048839)) (node (lf 34637770711055) (lf 10604232734) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980235) (lf 9298167915131978907694) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 1062972121565462608) (lf 16040943819) (lf 16040943819))) (node (node (lf 1204243) (lf 3342691) (lf 1071961172301299768) (lf 1204243)) (node (lf 34638441930803) (lf 116562057658446) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728595) (lf 1135043453995942008) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 936823494652919816) (lf 1990771) (lf 1990771))) (node (node (lf 12550627475) (lf 13087752250) (lf 9445831971600308535400) (lf 12550627475)) (node (lf 35738356244511) (lf 9298077831044803428376) (lf 35738356244511) (lf 35738356244511)) (node (lf 761931) (lf 1004410480049553444) (lf 761931) (lf 761931)) (node (lf 2056315) (lf 7010528441314304147476) (lf 2056315) (lf 2056315))) (node (node (lf 96768164659336) (lf 1135014320695902262) (lf 96768164659336) (lf 96768164659336)) (node (lf 46734412161093) (lf 6862972516317008347180) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 1044957720908464176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 8560054953404329705510) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1188989885655097348) (lf 3195205) (lf 9445831937515448074282) (lf 1188989885655097348)) (node (lf 105015105904807) (lf 109962840309806) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027432139) (lf 954863185017077814) (lf 14027432139) (lf 14027432139)) (node (lf 139104127639725) (lf 1153051261945249900) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1220755) (lf 3482023) (lf 1071961172301299772) (lf 1220755)) (node (lf 855784546461073558) (lf 6420178589958019465240) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 972894631594852500) (lf 950373879711924232) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13724936101522781798484) (lf 8781532959386884407304) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 6509813785) (lf 15033172003) (lf 6509813785) (lf 6509813785)) (node (lf 69823216672799) (lf 7379472335485979164702) (lf 69823216672799) (lf 69823216672799)) (node (lf 1663131) (lf 116009617293350) (lf 1663131) (lf 1663131)) (node (lf 114852675792889672658288700) (lf 9445795896623801139220) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 102815948431499) (lf 954873085252239432) (lf 102815948431499) (lf 102815948431499)) (node (lf 5302198343) (lf 9150503889449974857772) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 1071979318806954034) (lf 16443613413) (lf 16443613413)) (node (lf 3293455) (lf 1071947978161750054) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 7674638261661448142890) (lf 1597575)) (node (lf 11068532865974057410602) (lf 136352529105016) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 48933166948361) (lf 819750798149206062) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 127558314950716) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476885643) (lf 3539279) (lf 8707746005082144538672) (lf 11476885643)) (node (lf 1369129474381430828) (lf 112162668904506) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 131405666967695) (lf 1135009369135480890) (lf 131405666967695) (lf 131405666967695)) (node (lf 131407344681134) (lf 6272640657369000624136) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 12282159251) (lf 3506557) (lf 1153055653616320572) (lf 12282159251)) (node (lf 67624193450027) (lf 7379481339386699038744) (lf 67624193450027) (lf 67624193450027)) (node (lf 2023647) (lf 1004410478573158414) (lf 2023647) (lf 2023647)) (node (lf 16712130791) (lf 747675607495917582) (lf 16712130791) (lf 16712130791))) (node (node (lf 1417381) (lf 1008913529116033048) (lf 1417381) (lf 1417381)) (node (lf 35738356260913) (lf 819742002056183838) (lf 35738356260913) (lf 35738356260913)) (node (lf 141302345441489) (lf 950363986388828202) (lf 141302345441489) (lf 141302345441489)) (node (lf 70927023841377) (lf 1062939679261130788) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13221568645) (lf 3162419) (lf 855777391849996330) (lf 13221568645)) (node (lf 26941189349391) (lf 94568603549726) (lf 26941189349391) (lf 26941189349391)) (node (lf 7969930299079227113608) (lf 9150503890549486485550) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925227) (lf 1062972120357503038) (lf 1925227) (lf 1925227))) (node (node (lf 113810124955787) (lf 3318163) (lf 8707718984583891894322) (lf 113810124955787)) (node (lf 16308920467) (lf 113263120072776) (lf 16308920467) (lf 16308920467)) (node (lf 6510223437) (lf 9298276018015710412876) (lf 6510223437) (lf 6510223437)) (node (lf 8657936465) (lf 8781415865796572561416) (lf 8657936465) (lf 8657936465))) (node (node (lf 972861642219094152) (lf 11543085091) (lf 9445831951809099235396) (lf 972861642219094152)) (node (lf 9224227823600260169882) (lf 8264979098121896673304) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120901657) (lf 950350791846445092) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955257345633878072) (lf 1062927584633225230) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 127005875298439) (lf 927848737165393964) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953567408) (lf 9150503881753393463326) (lf 12953567408) (lf 12953567408)) (node (lf 1876163) (lf 950357389721616432) (lf 1876163) (lf 1876163)) (node (lf 70926620958785) (lf 9445669804630327558180) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13355786375) (lf 3178813) (lf 9445615764733333897258) (lf 13355786375)) (node (lf 91277957943850287122169870) (lf 105564659515436) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 1135002772065714222) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 1062977069569114216) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403094675) (lf 3309929) (lf 1098986069003108408) (lf 10403094675)) (node (lf 65424767508519) (lf 13825458254) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728707) (lf 1004392885984198664) (lf 1728707) (lf 1728707)) (node (lf 16846332147) (lf 936823494652952584) (lf 16846332147) (lf 16846332147))) (node (node (lf 1302559) (lf 13087801408) (lf 1302559) (lf 1302559)) (node (lf 69823350956087) (lf 8265096191712208519192) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007699) (lf 1062965521542905892) (lf 1007699) (lf 1007699)) (node (lf 16980599027) (lf 7010555462912068419604) (lf 16980599027) (lf 16980599027))) (node (node (lf 127555161342088) (lf 918841538850160698) (lf 127555161342088) (lf 127555161342088)) (node (lf 117111747322053) (lf 7084369473998944649260) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 1071979318672736304) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 8560081975002093977638) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10268778629) (lf 3293511) (lf 96761050234928) (lf 10268778629)) (node (lf 131404458746027) (lf 123156980039726) (lf 131404458746027) (lf 131404458746027)) (node (lf 130306155323589) (lf 9298276005921082507318) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598604) (lf 1153052361456877678) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14295441557) (lf 3277173) (lf 1044942872669356092) (lf 14295441557)) (node (lf 1107989974220062870) (lf 7822131139562495524888) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 974937) (lf 1062965519663857672) (lf 974937) (lf 974937)) (node (lf 139104664576213) (lf 9002947931467330224136) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 158336117375006) (lf 16644333688) (lf 158336117375006) (lf 158336117375006)) (node (lf 106115691405471) (lf 8264916051025648255006) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321741) (lf 1004410480183771174) (lf 6510321741) (lf 6510321741)) (node (lf 141304224768237) (lf 765702100633337892) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 8633913991695816810658) (lf 109964250038344) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 5302181895) (lf 9150512896649229615148) (lf 5302181895) (lf 5302181895)) (node (lf 16443547813) (lf 122608297689144) (lf 16443547813) (lf 16443547813)) (node (lf 3359007) (lf 9002866883166711824422) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p40194 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bfc75485e3045e3b5c0c58265008607441638ef91d9e0b6404b8e931d9e0364305818519ee33ec10081fd0b9a197432c8311065a3bf415688410fb220640d4844704b60134744802901ca14940b484a301a91a5e34b8ede8db3459c076469781de3bfc2ff8ea9030a178c749822f1dae062c67b8cfb0d2e3ae40e882c71df23b3c30580d905b20c5c15688410fb2206440086d91d120e6c23346d981de3bfc11782c71d9e0c5c75481851dae0b642f18e9301b20ab442087d91032074477c860b0db21cd478083bd08ce470a36cc0ef1dfe3aa40c285e31d263b5c1638ecf01b20b6418b82ad061620fc48888508d2f194c132868103fe08043c0832d1de50c361638ece81df3aa4077830d03a23be2186c22f1dae0b6c7768edf030a182c186876b0ee21db477d8f010bf60ef4340863f0c9a194c77e8eb9049e119c744808b100220643ec882503e20d140f6446784e20aa2209c3ab16150c3676b860b0e6617742f18e93061a18bc20888dd0df223ec3eb88171dae1ccc2ee85e31d26182c186862f0822237437c88ff0fba21e416f82dd05b61ba4472841d08263bd220ec3cf009618041f744138bc63a4c20888dd045e3b5c39985dd1dda1ba467c8cf519ee0f241ea8035083a104c1ee850b115622bc3f387e31182226449484fb18061a5c77d84670cde1ae42ce8c051e021f0c600469791d6233430585dd030a33e42fd86830c7e193432985b71dfa3ae477b86d90d5a20043c8869708961242601c22f0c16300c0d1866f1df61a0c32686531d723bdc4008c4f04e23a22472c5e31d26117c4728ef5079200d41ee48e59dae0b6c77685e319ee0f3c025860107e213e42a2854111ca121477d48e58d723c041de87d291bb13942738ef5075b0f3c025860107e10c3676b87330bba0b6c77691d71d9e178c749818b11b61f6447288fd0df21bd427284e70b6a3bd41e7804b0c020fcc22f8edf090a3bec33982130d4a3ae477e8097064e099435040ef9d52178c7498ed703a23be42ee87330c1603bc27284e71dea0f3c025860107e2104431788dd0fba215418640ef9d52074477c860b1dae1ccc2ee86e9030a178c7498cf723be3bd41e7804b0c024784317841107e213e42a28541075a0c2c42888530fae1f6440b87f9088e000400480ee875b0e6c3e983aca3c3061446c88db0fae1f6440b87f9088e000400480f0a3bf178c749803507aa0f240e88ef90c1608bc76b87330bba06148ef87d7102e06a418688530fb221dc47e83db23c21be2186c30d1dad4786117876b23c23bec3b88edea3c317ec340864d0ca63bda8efc3c90bba21d447d83dd0df2117c335876b0d0a3bea077d16701dd47764888822a3af3b5c16c81850db6178c74980d9056220fc3eb885103a23be4399830da2ce0c322f1c22f1dae178c77d85fb0386074416282cb1d523be476f8ecf1dfe061430582d90bba1b6c8eb876b0d0219343298efd1d72093c18b81a9055e476e40c91d9922621022f1c2c505963b7c7678eff0ee2178c8ebc6db03123b5c0e181d11d523be416c87330dea23ec3eb8817107e111c8eac0090561474e00c8200a3a3145417f51cf8a8613e28e6c26503f92c4e1258eed047208bc003818705520e6c1de8ed71e021cd458984472397205c3eb885106152c4e1258eed045e08e415483bd1e02022402180ad23923b3c58986b91df52c4e67b84851dea0b141638e9309f6459c09c8eff09ce2c4a8e4c2d91dad471e481880ea38b19740508202a387200474448d18fb623442db51c19d123bf404e91bf8cb20802344c5410b451a1634285bb0d1120060c38053049a06aa3ffc9250ffd034e2858801121622ba068c0d10032034a8dbd1b7097a46fa8dbd1bf09662afa1d6cedf1e020eb476b5153a2a646dc8a786a722ad454e8db9152a37f2b2c25b8abca37b014430581aaa37728bc55691b982ea29228dbd1b70d721a948ae51b7a2b21ab48ad51b583be075c2fa863ca367143c286814d1de702842bd4e8b8dc217c43894e879d0e3bcc74582511d7d3bce12e82531d053a1e75a8e8704aa3bca8d8c61f0c9a1a8a8d7c909121621b2444c8f7111146b67548ec904763ae2581cafb0c5a2c0a77bd1ad049e3bf420c8ef6a35b3ae420c8eb6a357164c26e85410a5146a60a4816aa30b16548c2443784f646a2216c437085a14a28d4c6590d39373e6e78dcd0a51469e32d8200a34b0e5c6aa51a38cae1a62371c5290af61b8c39351a1867a467e3b387650bad46760a98028888f182c0d64441888e1444220519b879e13cc2fe83f2a3330f3c240860102120fca32bc6570caa15ea8cbc14b029a00a28cac5510281464e48c88a2a3232464461518f88b612aa44ec18b031a07723f2c7e5113946362ca840308a6130c252518b8ec646260f9833aa30f164c2639185880612a28c1c4030b26131c25245a18b2613242d051818ec61e2a350c65904091a7e35085c30d3d45fe2a98140a2fb2014465892c866f1c942eb414383fa08040a7865b0cba15ea09cc1430a2a04e219ac3370af20cd28bdc287038145e62f8863ca2ef19d433c85d6a2eb19dc33d85d6a2e705540b651718a7e0c1439d516f8d5e1aa4886516d956e2ba48b5c17914a545a60a4816ca2cf3a4c0978ed6a2cb3bf477d86ab1d91458e04a80990af545860c38253062a07aa8afc1830331) (ReplayFast.packedGroup 6 0x24023a6c2bf04863ae40ac86471dfa187c31f82850d35178e3a685130ea9056676f82bf038e3be40778ec902b2178c77682f10fb21f5c18891ed057e0bc40c582850c3e070400d91ff05851f6615f82431d7203bc764818b0fb1178e1218eb901de3b2411e85e30fad05661218eb91d9e0c5c0ac87d7834603bc76482bf1dae0ea40e38ef904863ae40c3834d03d6208c3eb885f06961ac435e876b1dfa3bec3edc64d0d01056615f82431d7203bc76482411dfa187c11c81c71df21af43f1869a82af05640ab80288fb3090411f8efd1d12187c031917a857f090c07791ad1d523ae40c3834d1dae0afc3ed8ecf05b206a440c87d9104a210476f831723ea16d40f547db857e3b5c12180ef235a3aa475c81870fb63bb416d81a910321f64412883f0bc61f9a41fc2431d72061c75480ef235a0afc76b87db1dda0b6c0d488190fb2209440b87d710be3b241d181df0bea0d342f18edf03d630041a5863f23d63bea3edc0ef1dae3b2441f82bf048603bc8d68ea91d720d3476f82c71dfe1f6c77d86450ee247948ea47db99f6062c07781df0bea4724309864d033e1a048da86830fb626e43c351b58aea1d7c2eb869b0d320f4414484a49373077c30991f70f8a1a64144918d23691f6e0cf80ef03be47242fa864d069a090c8d68613057e3aa475c818b13722f642eb8289057a0ae4744808b00a6200440d83930d321f6c0af84890fea02ea8e4cefd01de3b2412191ad1dae47241a68eb91d520afc3238839907247560c38817104606ac00381eca39303bc41f8ec8857f067c0d08edf057e03bc75485b11dae090c8d68eb9030e0d3476483a9239207b400391f1034d47260778ec91dae0ea415f8ea9048646b475c8187104620943eb87d910a2206418481a7000e475476782c522cd0afe0c580ef03be17d4754860d1dfa181476b8cf719f60b6476791c9004e0afc07186570bad47963eb885f069d472612180ef235a3b5c0ef85f50b5616c42d98ea90c1a3bf40c591c91d260b647678edf058e3bfc8f2831105b63bb416a8eb9030e0d3416185cb23fa1f5c41181ed01163a2414491f6a3fb03bc76b81df0bea3aa416c8ecf1dbe0b1c77f82d510be48228f2c0ef1d920ea41218eb9030e0d340f588230fae217c47d834b23fa19348f2520981de3b241d4834d03160d241a783110ee20b0c77d85cb23d5481e77e82891d1147968f591e50ded475612180ef235a3aa475c8187069a16c42d981ed104a209c3ec87db1dae206442182d923aa069a902c82718062002901c6471df947fe2e5869aa3fb1dc477d51c9858a4724767424381de3b2476b8243107f0ea476f4243812e090c9018ea88487090c776819f1dae03bc0c5883f05b23b3c193809703fa080c13f91c18ca6459241fc097030a090c7768ed701de470413f827d1d1220fc40b87d710be47f48b251c184863bb40cf834d01de3b240c581fd0402196477e824717b20dec5ea4243833e3b5c0778ec9031647fc3eb8817240a3aa40c2824305b647cc0d481a70c1a014c8e05205812e480e0e38ef9033e03bc764818b0d7a1ac477d8efd0ca609ec100520184f2018c10085c3038147fe04b885f01de47f48ff865922c947fe42f819f069a062c101831106923b7a8fec1a3033e062c32982030d021dac1a6831106963b7a8fdc311069147e60ab8338a3ef184c34d51f5830a0b64157483f847247cc0298eed107e06aa8f8c8171073244441c829ea3df240c43051e982d2032a8f0c185047206a40d582e100a63bb413e8e88869b03bc76491e1040e03bc764818b1dbe082c10c8eb91df6025c329820304020c441a68eff05960b1c7498ed71d9e03648f491ef1d5147a60c4823905b20ab442087d9103247cc0d48eed107f183413f8efc869b081c76f80ef1d92086477d820b1d723b5c04b86530316080c1888201069a1f5c40b883f23d23b3c1938eed23e647c475451f38472061416d81a9034e18340298efd05023a228f8c0ef1d9247be0e3827b1df247b63588efca3d3062436d91e9055d0d360778ec90752025c329818b04060c4442f834d23d71dac34051e985ae0b6477682771d51479e32d857aa3cb13942738ef523c70f3c1f9c48507e511e623c857aa3c317ec77d82191dbd477e488883ea3af0c541a451c380ca14a277bc3cf07e533e6034852891ff23b447f4cf58b6e206448988ce91d31f844744c059222205a601c7db1035235e2db87e111ad201e4768806980319140f54b138c9e19442bd4b0b8f9a3c023f3c2070fcd23ae326869a91cb3ae476491ad047a0bc477648dd8bae00a40df85d700521c9443cc12505fd1f9e0f58645046a3bea3f1c64d1df51be640c869792262092077c1c301dd178e18a8ede888f098c0ff40ef81de3b7a186c24b0df23ae2077c4471dda03bc77f85e306260c322f1c6970bc63ae23eec7dd10891be611c825904ae47022f1cea9045e3b5c2238eed05b603bc77f81850bc63a4c0c5809703a20b1c77c8ecf0c16036415688410fb220640d4823904b2080432c8efc8d2f3b5c2238eed1d520b6c0778eff030a178c749824b062a07441638ef91d9e182c06c81a923b60ab2223c0ef1dfe1a5c76f8efb088e3ae410986451d5206142f18e931dae07441638ef91d9e182c06c82d9062e0ab442088430fb21f6c40c882703522c4c0f7444781de)) (q (ReplayFast.packedGroup 6 0xc440ca880b1222208c8f68329065602ec0c18cf719f647ac22381e90112022c2098e88888f33ec67b830d06560ca48f583271d7202ec0c88239088e00640498bdf9d1209541268efd1d52187c17881c0888f08e40778e9b1dbe083c2098e8904aa111c3268efc88273b5c056800f0082032c1bf91670272104a223c23904aa093477e92351d510cce2fb8786861b111c18680ef1d3633dc67d814f1dbe086c1078efb1d720ccc8f5830d01763b5c0c880ef1d36060c04b8edf015a086c01580451df63bd432985ed0402486c5ecd219102d219611c8263242a3ae2186c30d0736111c1888864920347bc40748659dbe0d361a68194861b111c1888eed017606440778e9b03062f7c75c88651d520c34904874c90cb2f7c75c8447062203bc74d818303963be42f08865047209bc4808efc90cb03bc74d8ef90bc22f7c75c844701760ad41888eed032203bc74d818317b2070430f8efd0c8e094c4324bd99dda3b5c0318e8904a22f641ce8ede97bf111c77680bb1dae3b7c1ce819510160ad44888bdf102e486c5ec837517dd474e30f865923a60702223ceed1dbe06441c78195101e240c4308ed7073a03bc8f981dd0176111c77d921723ae3ae2223c191071e0654407890310c2111c75c8315244d111e07791f303ba3be405d8191088e19643528efca42f194c22351f383963aa476f819101760c3476b82db01de3a6c0c1838f032a202c4888817242e06a475c860d23e63bf432c81fea41324444058194a3cb187c74491d580c607021c7c0ef23ca3a6a05dc0bb044a3ae205dc38f040e3aa40ca880b12221b6405d8efc8db3191c74940bb854e081c76f8ed701de3a6c1c78ea9032a20344898853245e48c47448271017604a467b8cfb24120eac18482d52456195a1c7c0ef1d36081c0c1819510162444411838f0c3e1b648dacefd1d1220fe3238255011607b21c7c0bb02523b7c10380ef1d360654406891310a646d440589110fe6208c15082a70322060c0e0804d00c63a2404591d51dda0e3c12a8efd07220c440f7863f0d350e3e04580ef1d36060c0f481ed062218fc323838f107e3bf28eac08b06a2094491951b59dae0b541788309073a3bb2585c6d9038102ee0c891b51d5202ec031826d044a3ae41038ed71dbe0654407890310c21b640e082f11dda0e748eb46d980c6065440888ed0ff6202c48888230b8a171c0dc861f1dfa191c8ea819101de3a6c0c182c3062207bc044800b0052010436c40bba36a3aa458582251d723a2405d823904aa3bf491ac61f0d3502ee1128eb9011646d47548b0b040e06440778e9b03063b7c919826b05e20654405891110461fcc0f681e90c8e0c4477e861f0d3a070424482a7009a02ec0af838e832b03bc74d8183032948ce10380ef1d36060c776831503d2209c481880f032e179c1198efaa36b089475c82071dae03bc74d922f236a3a24918c053049a060c91881ab0b5616c40cb920f245148c60c1881710322444489880b104a065c2d69228a45f03bc74d820703063bb416d8edf242e24444058195832e1f640ca85e71dfe0fcc77d520984e248ba8dac271054e069458580ef241246d2917d1f703b9482676b82251d72081c323824f1d2624444059209163a0eac76f520981de3a6c0c19167032e0b24904522d81960184294486391da218a8dad1b503b948ae1948167071d46d68fb8efc9617081c1198efb1dbe2c2c16a91b4a453022c12681eca36b03bc74d81830bce3b5c0cb880f12062184406891310a60eac184916705923bfc3b8834e9617081c1128eb916163aa476b80ef1d36060c1198efb0bce3b7c0cb880b1222205c41191b51dda203c4818861054e0a8491383110721489e76b83ab06913a4e1278e92a3ab035c07086d89d2718348ea46d981de3a6c74980330db146d616d91b4961703bc74d82331df6179c1128eb9040e060c0cb8edf0c7e081c0778e9b0306202c4888823161607bc18892249617203c4818861101a244c4298ed71dbe08cc77d85c3040e06440458e8900c609b40e082a705aa0bc4776839d062a0d2c185876b0ede1ca458552258c7e03bc74d818303de07b418a82391dda0bc43f3522383060652910c721243f153c31d8750a43b060c12c81a8a437098c1328ea923e63bb2906c09d24194866488880b0335485e40b8823236948560778e9b041e060c3f181e91dfa022c13a8e88a42716c40d7521184363b7a907d1dd101521ee45f887aa41b099c100520b8ed619fc2dc869aa41317ac77f51fd980a202a8f6c0ef1d36060c11c8273240607aa8f5c47d0af54796107821b1d723bec04b86532335472602981aea36b092c18a81eb03d216c400381aea33708941015161880e00a24dcc3c909ce0f6a480c64710cb217c0f542bf847e022c15f485f904e240c4078196907f1a740af848901751f9e0c885c30b96070400d82c28fc7191c8b047e1803200840e085c505850fce2fb80ef1d3600ac01b80331dea3a4c1e784f307e51f660c185eb032d1f5e0778e9b0eab085476f474d9046205c0f581e90b62001c0d5434d901e240c4308348857f060c10481e88487060c2f0819c82b301248cd40ef833e3b7c1218eb902b2191477d85fb0c7e16d42d682bf038e3be476b834d01de3b241d4874d1dda0c5436386811e021dac3c1834b1dfe219439986f50fc2) (q (ReplayFast.packedGroup 6 0x1e42776c0fd02b93b3e07f815c9d93163c38d83770f213ae607d80f3005120962c988249d53100c2224e939232245a744c7c90b4933de2148bef9146246444248658aa62192452c90b11492f7e1c4812322e5205e2c787590f42205c3c88bd9922e2c2e48c8926904b152c4124865822e04f242fd191122d211608d813c90831bec38285d6900b232c40248258f861692411c8c91196243a40dc92510d1205e3d0880f8eb21dda3ebc11722e51a262c98688833300dc0cc47558a8613da3a6c3df09ed1b6604b827b237d16d60388447902e24443f443f38c461884294419d8cb21a6a0cac0ef1d3606747648755033a3b240ca8eed074e0fca209c41310490fce0ce8ec90472111a0f7c08b016506be2f78682833b065477680bb1d9e1f5c05d8ecf033a3bfc36d80ef1d3606547768239030606bc75c81ef1d5209b436c8e89011607c4413890310860abc16b8ed683df06bc75c80bb1d9e067477f86db01de3a6c0ca8eed0472060c17082af108a23b440e882907e63a2413a8efd0c8e18340f743f38116014c90981f0835f02ec767819d1dfe1b6c0778e9b032a3bb411c818304ce098c1348e891d523bf417080530c1a0abc8ed81ae833b03bc74d85b5033a17642f685e71dea3bec1f982270ca6121434143f38b6a06740ca8eed01763b3c0778e9b1d720c744078e8904da3aa43a682e1104e240c1f9474d832a3bb405d8ecf063a08e43a643f38b5e060c1f9480f832a203c0778e9b0b6a06742f08ef9015e072c149480f8b6a06742d581951dda08e405d8ecf01de3a6c0c1826904de09d475c8ea91d120c741708053011606bc37c81f08b6b0654776823901763b3c0778e9b030616c436c8ea905c216d477e826904ea3ae4744831d00a606bc40c8913104a1d3690a8ede8b6b02ec76781951dda1f5c11c80ef1d36060c36c8ea90b6202ec76781951dda0b843238eb904ce3a2402981af1032244c42085b5055d1b66131826f24063ae20cec1951dda02ec767819d0db20b84754826f1dfa181c0e58ef88db30654776823901763b3c0778e9b03061b6477e826904de09d475c8ea91d120c74029808b03e2209c481881b034d1b662d981951dda08e405d8ecf01de3a6c0c1860d1d52098c1368eb91d120c7404581f1104e240c1f9c843055d06761f98efb032a3bb411c80bb1d9e03bc74d86d91226203441288410e9a3ae40ce87d786263b7a0cec0ef1d36484405d8ecf032a3bb41318ea905c203bc74d8183055a00140ce474d83060c741088c008db320641f98efb1dae0654776823901763b3c0778e9b0306486c75c831d0422217c600419b8306066a1f9c3f3032a3bb411c80bb1d9e03bc74d81831dbe1b641078eb904ce098c7448ea900a60b845ec81ae8db302ec76780ef1d36065477683130472060c0ce880b1222205c41181eb10ca3ae4754826705c2472474441ef835e001c0f8419581de3a6c0c181ef1d5209ac13b828505063b2475c8efd1d12082441f88271206203c0ca41ef9dbe1b6475c80ef1d36083c36c81ef1d711b6605d8ecf01de3a6c132827f1d923bf430691e1102e24444058755032907be0ca880b122203bc74d86d92462481a05dc1ef01de02ec0eb434d808200a20f7c1ef0e9a06544058911104602ec0c880ef1d36060c1a68eed05e22c2c3f387e10fae08147448eb9107e3bf48fb81e096170d34776874d032a202c488882301de3a6c0c18277050a0a0c8da8eb88faf0ca40f0474d81761f5c764434d817607bc0c8834d0e9a3ae413d916511cb194c04b822d04051d361a682391dae02ec76483a301de3a6c1048446869b3b5c05d8ec9074603bc74d834d1d72082411e8447832a2034209c91310760a7a1a6c09703de02ec0c886a1238208120f7ced701de3a6c05d8ec9062207bc77683a31dbe08541a6438f85b6183490e43298c3247520f7c31101de3a6c05d8ec903060c9c19583291d7208240ca880b1222208c0f78efd0482191c0f541ef81de3a6c05d8ec91d7208240ca880b1222060c0f78239050a1d3475441ef9dae03bc74d8edf01763b2475c820907520654407890310c20d2c4058911104633dc67d81ef0c7e191477d91eb241507be05d8ec901de3a6c75c82090322060c0f781eb011646b447291e4861b027c2bd40bb8322104c05d838f1dbd02ee18681910176104c34e8eb9088e3b7a34ec0972399111e0ca880b1222208c186844704e6480c5f74447888e3bec0ca880b12220c340c8869d17be3bf43238e931d520bc40318b0a97bf03bc326869b0c3e184c0ee469d888e3bec209819510162444411830d017606440778e9b030633ec744808b24623aa41789225107e3bf430f81c10d3a006c03482c3094a16f423e86828fc306443f04447832a202c4888823061a06440778e9b030619145f78447003202240498bdf03d92fbe0778e9b030608e413881ed01163a22223c0bb088e0654407890310c23b5c056804122ce04e41d58b0f0cd60d3a473c00f0159111e32280ef1d36179c0ca880f1206239c405891110460c3405d818308be19cc3b78f01077a119c744808b03da08e41544413861a02ec0778e9b03060c441938eb91dbe083c0ca880b101e2444481882311ce47b42238efb0bce19140f7808901163a24209845f0ce61dbc78083bd0551111e18683271d7203bc74d8edf041e) (ReplayFast.packedGroup 6 0x1e8c93048ed80864662471c597234906662f6819891c3063c900469d844a1a7246ac18f2335234e0c29228919f063c8e948cb830e30020d3c185034d21ce0c6917a8563062415842af83120aba159c18905650ab60c482ac835706140d541a9830a06a20f6c18703d907a60c381e883d7061c0f541f1830e07c21ecc3c907b10f6e1e483da87bb0f241ee41978306065a248c58d092113b626c84ec89d31364274459d8b1616723c8c58f0f2105962c881648f27163c3c9478f8b1e1e3a3cbc58f0f2d125e2c68496892b163424a448f8b1a123a249c58d092520c6439883090bb21cc42e48b7919622da456c8cb1159222e465888a9173244c45c48cd922623f243bc91310ed1fe648987f8901b244c406464b91ee192a448c8f7112122be48588ae916b242c48448b1923222c2447c919111d20be48c882e9103249445a4859924a2162419c9251065219e4338880917f219c470487d90ce21f2200c8bf0801202645f88088fef22fc3fb47ef917e1fba42ac8ed10a91fee47687fa917b244445e47f392221fca325c8e30c9516de46985b6917b23342db48bb91aa16da45cc8cf0b6d159e45d8566916f22f42b348b5916e159a458c8b90acd142e458850a916722d428548af915e142a456c8b30a1521fe456850a880321fc200488191021002963c60b035b06140d6521d8b16487227ac54309e94b160a49293822e05b23cac58f0f2945c638c9170a467154c949475589ba1d52906c59324650ca60c68328907f061c41f51a9831e483236cc18f0db1469e2cb91a8886f187c21b518f831e469a74dc595231d1a860c786a087d70f3c1f543f1879e0fc2373c4e10dcd039627180e4838306340e041fd831e07f22d3c5930b4d168e2c985a289f7137427d44f789ba13da22ec3d308b90fb61e783ec87df0f3c1f744a58b2a12922d4c5930b51103e1e8840e840b063c10241ff831e07fa101c18f040508060c78200894f165425344a38b2a128a254c595095112ae2ca84aa81df03bc74d42c383220b0a961c11b22fd05c62cb817082d7165c0b5416d8b2e05b2479c54911e549a61c4926891cb063c47251c5831e47122d0c5490b414b060148eb9022a04ea2d2c5930a92169295fc79924254af60a492bb82460e340b9c59702e545a62cb916889f3151427c46358a9e1c243a785e30f0e1c7c31a929c89f3137408484f88e1b101429444f98e1a13e295cc155071605be2cb816ea56f48f439d49178b021d6438b8916a56b0444176525989ba042492c52b38a4e04f2958c595080614a2957c13d0272149c03687510c4e10a2956c38902460bea954c4e71bc123ce2c992a8910f23cc44348939196224a955c8a9123d2fbe5f78424a55313242d149178a6e1ec448b52a785f21dda952c453254713142434917922e1dda8d7d1af07754a8626086d2a53f206c1dd529d8ec21d7c2eb529b8af21e2a94cc90b110d248e39e8905120724942c789230f21210e4818842a52f1c8494ac7090e9d2c2e3ae858f06d61c6c3c8485b9616216a949c7210ea54a4638485e2a51f1c6439e52858a8e4a12275c4d909d549ee2cb927aa51b164c2d2528b87ee109a944c6d5121223ce48588f2a50f062c16747df87ae1092006c00d117e1f7a942c71123a94a0e15a82cea503136407384eca4ff149409d52738e7a1a3c939890c9153232c454527d8b2649ee2a685a4912b249444a52798ec6470293bc58f0e2e49da77fc18f1dfd49de34886d30f2a49d677d88ee89eb137427a474d89ba1d32939c6d311eb23dc47a52718a2a149c3a7526f8e1e1e2a936c5c700511f5e2cb87d6a2e7165c8b951d589ba475241bc873106d49ae495883591ee20d248bc73b05f30be448b5251a4a21cea8f7c0f70699042e08591eea4d3165c091815502e5499e3168426a4cb114c2bd5263889215ea91dc4dd021248ea930c58511450be648c890685ef0bdc29382f891471d6438b84d90a621bbc4515211a4221cda92fc0ff023649762a3813ca4b7136437784eca4b31c4427c4bdf8b2e2f7a92bc54d24ab046c90b5253856a0b42451c4ed114622a448c88cb120e249c48f87370f1e1a943b95251a326241a927c717102d473e26e91cea49b154409e484b85d60c84425924b9232216a924c7591d91491e01c80ac9093249442451ad8292165c08b854d235246b40ae524581fa490e0a7815ca48303dc014523f82923bb291ecefb120922ae49288ab0a1548ee2a384f890e321cc43852399256226e47b889aa46f0aac08882eaa4671f1c2d2522f8a7618b439e51b58b1e0de48da522b86f60efa913c1492321489607e8138a43b14d4260859ca437458c01452198aa61d3c293921781fa04f290ac75f0f0d484e2c9854b0b4948462828426a4171c843a752078b2e481a904c51f0a4e481e1bf9172909b242c42647fd92161ff2901c66b22b547ce38f871d0bad47be07c8028a3db1d8c3c3481b9036248a8f2c2552129478626e84f889eb0f7c27a51db8bde1a028ebc4dd09e9232646588c8a3ab03fc27c51cd856a0cd28e4c75b06861dda8e0c2b5067146fe2a9813ca36b1a443c951ad8282024c02c8eb8a323165c1c1812302d9459e2a98844909f21cc42751659616228a780c115023200a2744c5930a963a2277fc65304013bf64608efb924a248a77cc2b505f53bd62c7871b06be)))) (q (q (ReplayFast.packedGroup 6 0x51760f98236a8b71cec91e878ea8b3149409084a508b600a23a6c5430e99515e328845ca8ab150c22254538b8618f29b7c04126dd51463169154a89f226c285519da87a05c40b78121233951368b4943d02921454090816f09ee024c0228028a897024c067544986fe0f12a23c75d120551169e88786a88715d4243544182aa05baa1fc5150a4a110a9f8c71727e150f60a8811d02d950ee38d82eaa8734e141ec543786fe05baa1ac11d240d50ce0a4815ca8631fbc46f542f893e1342a16c44b092550ae3d18b68a8531e8c576542783e60cd2a12c7630671508e90392e782424b9a8ccc4bd08960fdc8cc54218a6214ec5a753cb8e324f2a661ccc30d26314a487c90f0e79507e3d187af15e5507601c931e884b1094444850aa8371d6c3358778a83303240b754178b961a0aa0ac14b08ba15ea9d8d3b102c94df62c183d726f919c6338877899031c6438b8c80a827082410b8215208d504610782112125503e06e8126a817502ca07837906de2e5aa07cb8706e23042a05d40b06d60ddc5c4540d8c5a23f2a05c37306ce0dd45d54b5f8a6e2d7a024c0491ded502638d8b32a5bf0fdc96f53cb8f464f2a77ec7951dfa16725afc5310a7e2d7aa03c58309d9185e30b86150a51501634c828ca807500c2524ccb8afa13b25b0cb610a72332aa01c2890945500610d834ea77317c49dc53f18f4a4fc29ffc20f069d4ff60c3820903314fee107821520510d3e0cb8901069d4e9e9d38136a7f312fc48153f7897e4fd638d8903920616729f9c59707314fbe38b93eea7e315f499f52ab87ae13aa407d2ab101d4fbe38c8a98a7db0ddc1bc8c16a7d71d6495b8790a7d31c5c38c8c76a7cf23242ce53e58e76208c2ce4b378e2e1c6459b53e38e2e1c6463e53e194724f7e529817715d14f7619c918f06694f6e3b1878927ae0cf29ecc08b047e07a29ebc22d1dfd4f561be9188a7a714c43778585267d4f462bc815ca79f48f458553cd8d2e20ea9e5d2b716154f26042811b23291d561f281070ea94eae9d5843c97ab0ddc1bc8bd49207240c46053c78dde1cea9e2c61903814f0e0088086a7831ccc36752f18a5e4bc29dfc6910f294ef604e8028a77701f401448e1813a23829dcc5ef0f194ede31382950da94ed622980c909554ece32c827b04014ec64018494a75f1d741b78790a75b025c10053ab807e3bda9d4c3d30af54e9e0368440a74b17fc38953a38c624a729d0c6370bc54e7e1b79314a73b1e8c605539b8a2a144c1bd8ef8a4f3055493c539986f64e529cbc1b103b1020e03e808300514e560a79278a72718cc31c85d6a72319342eb538f854a0f029c6c2f703860b3a9c5c7590e2e1dcc39b86a50f1d4e2631d8752a70f457c9c2c87d10294e0e2fc83ee82a7054c05f816aa70302bc0b5440f881e14a29bfc6930da14df627492ef08e54dee449892ca6f31d6c4405377911a11ba9b6d299115e109c086936c921f22b44875375822649249b9c71b26e322bc494485d90ba24829b7c04509ed4db60368140a6d7185c8bc53698806128a3c2d177253a1e129b3c079023204ea9abc07902324d5a9b2c44b11014d8e02283eca6c317f41f8535f87ee49da0b9c173017b02f4061802890e7018c439529ba53605729aed19702b94d6e38d92e2a6b318dc2eb53578aa604fa9aac6011ded4d4e08b91a69d170b3474582d2a6a3149c0a0534f9136231a9a6c0451ded4d2e2b1846ea583046496053499df622543ac868f0f1e141424a53478c9a1a0a9a2c05d03b14d0e1ea86e923ad4d062a0925899ef0f5c2c18cf709d54cfe92884eca67b1a2c3c7533b821213da99cc04507dd4cde9558772a66b163c088871b115a24b43c75333891e48e43c75331818a469a997c09301594cb62a485a2a657048c8d3532988de158c3b9532783721c943125325807e021a991c06d08854c860a7876326314c7e02c8086a61f1ebc3ac8717261d4c764948111115d200e44d8802a6374a742bd53198f121e1c2bd85f70ca21a0a98bc48301594a063749280a62b1a443c953138eb21e3a988d30d08854c3e347878ea61b148c3a9530b890e01141f847238e460ae437353098ac61e3a983d16301594c1601d8086a60717c48bc92dd8b8a1c4a08fc11f25b9199e3338772a60300e40568019010d4bfe3ae87170f4a1e42947c305251d4bf620184a4a5f7029401452f98a9e1494293843d0ea217f477b52f78bee1a0297ac4550af524460928910a5e7152c3e185a8a5e30f5c275846925df224445352ed892a4bae91c879297df160c1eb8bef09d522de45b892c8fcb1f9447c52e982121c4a973c11d00514b9638b92e38eb21e42970c16b02aa0e42900c54f0c76480422152df915e24a43cb52dd856e039296dc5fd07dd4b6622984a2a5af0fdc24a52d58a96168a969c61f0381107627d841d05a5003600688baa5a31d743c852cf880222ea966c5f307dd4b2e0d882fe90f306dc43c52afa55e1cda964c62d08514abe2828424a4ef112c2475261858a071c17e5229856a0bda900c5230ea1474e02483eea34b1a441ba8794a33706c417b51998d1e123a8bdc759236930063908750924b00ec01f84f69233017c294474b8bee17e43a585230879244e33087729223047c014490b88d2123c44a888c9213154c95748fd8f4649da451c7a31145050e0c7814291ef) (q (ReplayFast.packedGroup 6 0xd225d1c3510b2e2e541af83bf17152e6e5cd8dc505b635cca5f94d31a2a09746ef4b9b8b2a165c5d18b9b173e1a546ef94d129a607625d1c361069120e641c822510720a3c1038dc9045a376c2f3819710162044602885519d22e8c6b98bc505b637125e2c2390352069c30680531bbe0a0468a4ba39b92081c1168ddb0bce065c4058c051022215467485950b2e09ec13c8ddf1a2a06c45d18dcf18ea2f141b58b9a98eb16541b8836918e9373e0b183510b2e1a3c5cf8353077e2eda5d1c5950b2e058c5d5868f174533a604b818f040a1a842e185cb0b9a377c6e78d73297e345412e8ce9003606dc16194d71b820c4c6154ce986a2147c29081c105aa0bec6e282b7073a0c240148039008233a40988d329b9f16542cb860d04b206ac026805301aa345241cc28f033e081c2ca88391b9208dc6c883151a82202c60291dd0fc6377c34f823903d607a42d88007011606ac68a82871ae535060c1851d0a3e1484287819924461f646e780331bc612140ac8d3290730a3c10385950b2e20e41508d3d101630148ee8d41290a1f8c41f80d11a355216a4286a51b5952160e58d99071e35ba6a0c2071aba1f8c1198db09a7b060c10381992446065c01780330bc217ac2f394850466238e6808d3d1ce6393427994a48c830a8c10385950b2636741198db10bce19040cb881511d2238c339845f0d5213446d448e38b261dac3b787d11b7920e614782070b2a238c6a088391b5a17840cb880b180a1a7c13a8d11047209bca6c8d6e9a97014c0d54839840e352c057923104a2537c1378233107219146c44d4b8b2a165c6a582331a4e09d40685485846639826aec2331c45352e10386610c8a537c11c826f04ea20e26a0c2070b2a165c6da8e651c4e08cc2f083151cde065c322880b23ba07ac11c825101a234a2471c28f040e238c6da8e2704660c5473786450bce065c40591dd290a072c6c548e38b2a0a8434f48399072349c68d8d0d0bce0c54a42920f032d20e6045923103da362441385e70df3471c0cb428f833e533c6ae88e3051e35946a58413052a08da209c6130b2a193434c428f91c608e46a282070c8e0a3c1cd82a31aa635242098d5529c60e6c3238239050635043068838882708e420987e2851f238c37c828f1a970a846a4428f8d1616542cb8295051e0a2c0498063019920a6099806e8df3238c11c8d45040e165c37c8d49299a354c4148311062e0e4c1788d4aa99b081c6a288e30df208e46a0860d1a92164c2cb8d5310520c44a66839305aa06a46a7881d10aa0c2c39486b50fa635aa37cc26b0df218346a048299a8a191c10381eb1052218c6a98593299a0d2c35a876b0fa235aaa66c3a91a9d238ea72859511c61a7c6b248e39aa635142ca859701a2238c68594db04aa53341ca8a73062a3552a72c39b054e351410385950b2e3524a6f8d650c8e090406894e39a16022c9e654e18c1a06aaa6fc5950d3d238e6a285950b2e03446858a8504a2355447194dda99a0e526aec19f299e53246ae54db8ada15ac2cb88e3072e0ceca6bc597281535766ae8d450ada15ac28f85930b2e143c0ae94db29ae0cf2a6dcd531aba15b428f85930b2e143c0ae9479062e352ca6bc2c91a9e359c3a894d58e664f82a64c0fd29911be6135827304e235046b28d0b10021be441f54cf833e08b41128d611a92533c0fa94d729a95366029860b0355535e2ca86ab1aca184c34c54cf844a35241168d61299e5352a69c59529a553561168d61044a352435e8d5ca9a7196430f86a2a99f533ca68c5950cb2184c35154cf8d563592a66c56d0ad60ad419e54cb80b20332a64c56d02b9531e162815ca98b39bc6c4828505e24fcaa61c08b047e4f369e6829ea9830b2c0ae54bf8b2a165c04e806301a952f62a9875285d30dbc1bc8b7485cf0ba428482e6a977027413c8200a97300bc8af54b78ca6089c8d453cda79a07b2a5ac281040152ce03894b190fa1fc294ac7c5252952be34a879289230fdc25a84909403280c5008028a95b1c5c3d1878ea957153409e5269819249a2a54c64d0cfd529e2a2870723ad4b963cd92e4a94b10e42f9803f07e110c6292843102754df6297937ca94714d425a859c81bf037c04d8028a94316042ce539f8eba4e7aa4fc4b90d1e52743c784ff0a0a16749a7848ea93b24ac496889b1192123c27e859ca93714d42608902a933025c1025497807e17cc21c83ee8457194c2fd822b0d05516e38b945aa92b0a8c34d549384d20802a48c0ff09ed523e47a88c6a91b17e42fe878c9f2b3e548228fab041242427cacf95041608547c24f959f2a083c810548b8cb24eb2a44c2d3290f03841615485849607aaa41c0d100d54f9629b84bf27c93f16836820f1f8952060d1870f059d51fe50a862d13f151f624184d0941727e425b8a0aa7cb1eec9f2547b898a16a2a3ccaa5145605dc522547584f651d2a3bc26928eb19640ff547380fe01e401448738c3e21caa04c54125192cde59b9408a8e312fc51854698a4a0474090946909494b4638b92d0a8df15fc2ce546d8afe12fc2ce546b818a51a605f8028a8cf06340c581daa8cb157424753438b0e4d0aa31c563091d51860b885770a4a12aa9a1c7590cd6150494687990d1212b4225930f124e223c749934308d1517e77d878ea6874d0c3b9537b88961a3c237937b0f1d) (ReplayFast.packedGroup 6 0x7b2015c7c10f561edc66a400b8b2e0d8c1b083551755001610381e9000a002c147802f2446202c602880d1076067c8ee80d5045a00ac11c806d052a0654a6994d103b50a0e02881ac83d71efc3d98cd4832b081c0f4800500160a3c017922310163014406883b033e477440987ef01aa08b40158239102223fc43188550ad6164c7138e6f0bce0ebc35e86c11cca39fc0ca878b1cf61f2c3b88e0b05a60b3c394834b01c20c2c37a831105aa1b5c16141959c4e164c3a287cb0ed60d2c18894990b8645e42088e0b026601da078c56b0b260652015c56b0b260a7c1cd802b01e20ec473f81958fa21f4c384878a81ab01b414a8183040e08dc0ca831f01aa07ac20981da83d7165c7138d8b00a2069c0d582d50b6207ac18883151c820e4c1cd829e81ab16542cb82bf0126018c06a828705060a7c713839f1c810afe2cb831b1c4e34a415f829f06220c5c18a839b1bee39041788392863f16546ce8db5082636b48de8d6f23620a146d0839f053d06562ca8597047203442c4400b800a07a414a828f033e16542cb800b046e065411c858901260c7c06a8ce700c608ec6714589847216542c491b10b5a344411d8d0c8b5b08fc1228d6e8b1336d411f8d28832b081c0ca8db51c4e340c18f8d2901160ebc14f93cd107a16b437c431f8b2a165c2c441958b2a165c20981951b5a33f418f85891a450c7e2099231063636120cac5950bc2065c40591dd063e339c678819519b648c415f8ce3062a46c41428cf2832b16542c986c90d3e0654241942e863f16542cb831b086e0c7c2c4c093299510de2ca859328f90c7e3648da91a4248c46c0431b8c9a165430f8698801708b400281e9051e081c2ca85930016203441d831b063e340c73786bd0d86399472d843b09a50c7e11c94de8637081c14f83af005503c62ca86590d3e10dc34c82810c0a184c07886bd1a4e352c6c440f19b0a352c691402b8b2a388c71386bd0cb21a643098e1e8017060c0cc9223032e1f6401985e10bce1dba002c1e9051e0014116800b00561aac680402b83d2001411685950b261aac358802b09a610ec73040498b2a165c068400b845a002c015c6b70d56395a005c207005e488c40987ef012e08b40058411005e16542cb80710d56013402780cd1a4d002e2ca859309a5001614781e9052a067c103823711c600144058813180a477443d87ef001601242f6803701e20c6c18f841b09e616542cb8da91c36191c41f87e303da348471c8089000e53840158d80863f238c1ec845f063e01c435b80071b52132e32381ec863f16542c984ca863701b42ca851d0b26143ca3e843e81e3081c02480370bda198418d86b101e10c6e47182070d6e0c7c241831a89e716542c9848309990c6e2ca859706350c7e47185950b26165c35b84cb063736a467d8647107e07b46908089299503c6024841107b60f6426c858311c616542c480f10c8e20fc0f581ed0112001c048808f29c21adc237888d11020c7c18d8e131a3635e4678828300b2033a078cce71b5a10ec41c40498092191c6d2400b800a011424285f907de03c4358800a800b488c00281968017238c2fc8045090a0fbc421864723c6202c40891dd0ff607b4001800b021213ca078c6b11086191c01780f1241e488a078c8e3005e488c40987ef0d6203c2471c5950b2e08e41208247049235bc688806301260352078c0f1108736b421988398d6e36a2078c41103da001c03840498b2a165c6d28e17048220fc0f687e31a3e02240038e3529c235fc015c06305060352005c045090a478c1f784e500560904005402b99ce10e46d6400b83da002c07840058bd617842f685af0b5a17640158003000a00bc0198049048207b441388431072385c69b8e51059237bc18b82b2907312141f784f302b239a4a4b8d0689e7337421c8d38809336946978db9090a13cc024476f91c639820f4cb9b044a07a2320c05304b653820f4c28f173634f440591dd1072081c3b7864119d207a49188c751a3a09d47204c7584e609c469441e9847207a463a4ce99b4209cc6da41e9840e022c0f681e90c8a0c446ae8317046637d4a628e3e8c8308e469e880b23ba301410386410c8e20fc0f6800729c231d663a827104d6343263acd1d04da35ea3b7c28f173634f440591dd1072081c2ca85970ede3684a6f8e41107e034468e476f851e34f440591dd0b2a165c5e2839b077a034463a869f1cfe36d471382331cde179c3b793fe98eb081c63a883f1a5608cc3538d2698eb36f411986a71b612f162cb94dd072d2e6e41c828f033e081c2ca85971b962e6c11b8d911a82202c60291dd178a31d46ef883f1a2a024c06a8063009a35cc12794e098eb16542cb91b11ae648c40688d14978b2f146ef8285051235cc9188d14978b08e4323883f03da3454003828329c235ca5cdc8391b960a3c103822d1bb6179c0cb880b180a2e6c11c827d04ee09fc68a8d731bbe014ca704b9b9bb6179c0cb881110c6372c6e4859717360b541cb8399073647ea5cdcdc917362e8e1d58dc49737376c2f381971022218c42a8dc923f652642dd85cb1b8a0c241858729069e1dac3b88de3025e1c4c0848d3290730a3c0cf82070ada15ac2cb835110720c4419d833903e60ad41128dc9045a376c2f381971022218c5cd8ba3183e2e1c1b283bf18252e8e6e48ba306ba))) (q (ReplayFast.packedGroup 6 0xafe00586c115761b0415f83510092002c2b6856b164a09bc1368263067634446da851d05d12c96360800b164a165c5234b258d820d44005851f0a420bfc1bb8a8890730dc41bb8a868edf2aac1b48a988d830a9402442bf809215b42b5835103c60cec15f451d8b2a165c1b8868f17610ba62cb816317410afe1a8851f0a420a9436040498b2a15b42b582bf05d20d4419d80490d3e20e428e85950d3e165c5398a85062a0dc466e8e268a3b165434f88390b2e36d45398a850d1e0dc45c743b3862a29ca174c2e9057e00141d98bc5009234ac28e876f1a42166ca6f8d2903aa34ac68b85950a3e164c2878d230ea61cd462a8cd30d2a33123b7c04929be34a469585950b2613440e781c90906342c6348db117ba1ea45ed451d809234ac68b85950ad614742c985210a1e336c0a081330ede166c69094df1a52134c268848309021e242218ba3039631a23b7c5950b262bb45928b5b0d2a537c69443b380923472174c76f015e0afc59483b329be0ba412a8c691b7a072c3568dac97af4f7c18742e99b6a389c126820f05d10ece15f8bc5076636825e2c2bf077a2f12594d4df165233543478a8497ab33cc3d487a318a92e8e5d1859318ae1ea462f4ba38b261e743da8c5896531dbc15f851f0b2614842cb850f1c8236d47138bc5077a083c73f8d65039e074454281410ea61e8c9f0476f857e002c0028a5f0ede0ef452c80af0b2a147c28794df165209546348d991b7a072c3a98dad0e6a2ffc34a8c0c965336d41268d8b0396382c73f85950a3e165c2878e650ea61cd45ff80b117011dbe15f8da1000a29641d9c59504aa1a7c72042bf800a0ecc15f42e99aca070c6c542bf857e002c002856d0ad60574084809703fa0ce416282c905d2384c71f8d551a063504a0042e9857e15b40ae856b000a025c0fe8339058a0b243c58049291603f42ca859705d22ca43b78d1b1c4e2e6e12e8b7182c6338a594c5971a4e39bc12e88e382c629023b7c21b1a1635946b3825d0ee22ca2174c0050b2e0ba45b88bdd17aa0dc44718bd685d300142cb8b9b170a1dbc47182e8973700141bc836d06e62fb44718be68edf165c5c28b7106ea2dca1d9c65327590afe00285950a3a14842cb82bf039e070c068806b0ede4fcc1d992428edf0afc69c818f06f61a7215fc597057e2e6c15f818f000a165428e851f0a42165c28783bd01a21a743b783270ea60b340ea806b07650afe28f850f03960afc1de87530edf063c002856b012e1a749eb8201064e1e242dd85cb059a4ba416742bf83920afc002876f1b9e0ecc16644f39cee38cc10d8d6a8767063c04b804104021734920400b87360ecc2d68d4b1bce0ecc5d1800b0736164c29085970a1e345468682d3059e35cc02082b50fa607540e585ef0c7605046fb84f304ca09c492c91e31aba33c670d8cf11c2e35d620d91ba9abb0eac6ba8d4f1a2e36146cc4d4b9a9635726fbc56d0ad6165c1cb833b1bdf025c9eb4de787662e8c1cd81d11bce34cc68a4de787660e6c2d64dcf8a3a14842cb806b1b7206dc1cb4dcb8322063c19e4db19b6236741088e229b63083c10d8db09b8b06148de4db98a3a14840d9806a9b0347f40cd4d53856a0e5a1dbc18f04061734014431b8412354a005c5970736002c1c983950b2a164c290850f036236045d1831b04e60ecc07887d10fa616b46b9922103a207542698141076e37ec68d8e2719e2386c246813314650ede2c98597075651e468b8d751b32353c1a0923087670edc1d983ab1c210ede6fd83b71c65361610792308b5b16b40784d818b2e0e6c005839504ca2e8a6bfce231b92085c6a94d338a3e164c2878d329af738cc6de820f1ad535ce28f85930a1e1e0c69b4d5d9c260e946fd400b8736147c2908d4b1c26002c360d2cb0d81352e1d083ab1bfd35062ec85ed0bd6179c7288e73008a478a69ec09703f9065672281951bcd34e62cb826503862e6e5cd83969a6f1d443e94d338fa616b43a841958a3e14842cb81949a5f1fbc4094d1f8b861a0a68ac56b0f1634362c987d0910322042c98ca70f5232ba683c381077d340e72187711c7d2e8e68183af1745340e6e483b51bf5340602e805905192ece0518028975b2ecc1eb8bac99fb295c1ab8aaa8d83165c3608cfd073e07a60f48bb699fb1b042cb8b9918d633ee1b88c608b5f16bc1584c4b8c8a07b2594c5930b2e315c5c9817716512e6e28f852105fe0bf43b78bc4863f08cc3c441db8d1e312a005c59700162e6c0ed831e99e73174674c7bb18b131a6634825b049e3442634cd0d04aa35ba5cdcc690017002c5cd4c698b2e0c7c5d0837919150c7e2cb8c31063e238c63448818f3a164c3db888099c72e5466ec68f171d33562ca8a7a98eb089419d4c6998562e2c1af8b8698570d941bb8c129737165c5cd8c2b06ca2e225cdc59706ae0d645ca48e38ada15ac8e048818f6a32a2421c04f00e120e641c8d1104ba36d241cc25304a234a23f1d1fd0c811dbe2cb832707291be62f586db0de91b062cb86c10daf0d941af8359172d1b062cb86c118d20d5c5cf46c18b2e0d4c1ae8baa8b5b164c3c187d08b1307cc19e43b1837e0bf21cfc37706d62e8218fc59718422e2c1b88c308637165c1388394857f09e4a5f428f80a253820f4c3691915076e1b6836f176d06561ca839304d60bf206ac2510116) (q (ReplayFast.packedGroup 6 0x165c6884de782aa05aa6e7c3cf267537266e487b90f6227ba6e4c9f10f7e28726dec343283536d63e394089b631f146d2c7090f19361683190a50416441a6abd3e7123d26ee335866d1375353e4c88887114626246998d571b0a0f3c68685cd0baa17442e385bf19aa25f44ba85810a5a353c63488c11186231477d91931d2622d46d284ed2716039c8b389829b4b0f3c68689750dde260c6cec0fd22cd36166c288a31a66174401380fd05a2490c1614d85910e228c4c483cf1a6634342e685d50ba2171c2df8cd51aae0f4c01387130aa603f492a81391322490c16182cd1b3a121c25681cf077e0d446c24d9d802e00946c5c19f015936163ac897d12ea25442c0852d27e935d64938d739d261dca500c66b13eb12cc9bd48a3910e0f3c2e885bf1d1235d44518e891aae17342e389f5140219ac34c898312e226446ce8d729403221c4c449f5910e262450089f5198b23cc4b54a019d12260a4face890b7e171c31e8d571b3a25ac05589450cda3612451ce891aae221c2e385bf1b4218f46d689f5140e36946ce88a293eb36844438d8b1311228e3d783cf1af6005c0138025003e16446d68a0113ea1614298862d2276331438b88a30e6e039c48292431df6277c1b892e49b5b0f3c1e992a29b4b0f3c1e992a31409362e74489831b3a362a6d0c549098e168a6cec3cf1af61bbc4ba4d8b9d1216fc2e3863d0cd6355c6c2d14f1aff18b44b2429187020a426bdc54123ad35d66b287129ae71a3c8ac4d67879e35962a0933a9ac30f3c6864d5d8ed215ea6abc5bf0b9a221c34080ab0cfd34de3778bdc93c71d743ac89e2910f34dc3e388871a65352e08487112535221e69b87c70f3233cc1e78d0d110e352c4ba8983132214c42be87171a9e31a44608efb1aae1d7492289569aaf240c3c783710d1e255c4b88d558b2a345a6a7c3cf07a612b425f848712d5352e1e78d0d142a286c50687170a6203f494d924302721ba44f083710eba1e4449488b50e6e0214a3f4d49a282428c35591429a8b1c5ca2348879a6e35143c186610f3233cc1e985cd0ba2009c1e880250b8e007c0af83bf01fa0b44921813905a60b0c036823524aa0e04295855101961a6c255894512960a644434d45a44a01b469b82950cc20f3c686879919e60f4c2e683d1004a171c00f815f12ea260c2988085110e0a940658d418d3612aa69cc1cf05a534de67983d30b9a174401385d507a200942e385bf003e057c69b927d078e03f414a815d248604e41e1857900da1e2466a866104661a0c24181cf059a0b0c92a83810a56154406584a5110f260c4b289710c5a221a69bcd331a6e0f1a699cd3312f934de679801707a617341e880250b8e007c0af85a70b4a34dc26280ad0546525406584aa9a6f16fc2e3863d0b9a1a644c8898312ca25c434787a328a134ce0bb89369a5715e43c449cd8d261a3c4e64d298afe4f92693c3cf07a215442214cf38f8a17342df87091a460f1c1e1878d0f0e0a541a886610eae1a0c24187c50e12178c313882507a617342e885d507a2171c2df8cd519e634a477d8d270f2534a62e685d50ba2171c2df8cd507a60f4447786cf1a4f1a2c34784a312e1348e3e287090f1a08cc1e34cf38f8a1ca42e685d10baa171c2df8cf3143534862bc87869a3b0cb42bd4d1b8ec61e2268bc3d309be34560a78d118ec615ea686c5472921337e66f87bf0f5a287a66fc9ef0f4a27ca66ac7990bae335466f87b50f821ea451089f319e7175c50f87090bc647b467989b72866489ca438d0b878e340e0e882ce99e71c243c3857902ee057407e89a299e3154c26f83d10e42046c2944ce78c6e0cf2671c19f054e078266fc97d0bad336e14c902299ab1eec3d18a1a998b28244ff83d71425235604b88d49947067c1674887896e4a2c44386d498d314b42ce4bdd8b0a4cdc2764bdb8f423bd25e2c70723d92ec631893588ef7184c32a85d68eeb1dd42ac877a974719b43684b5b813a1964a5a4b258a42143c90b8b2516b600142c98a69000a05dc5124b5b800a165c51f4b298a7e4f3c9474b258092002c209831b110318dc1df431b91020c6c6ce82151a890c6e105831a910337246a4820f1b2118de04b93d706fa23922d6c00f003202b2209cd7f0826085410d8dda8827352410c8d60857f01142fc91e2832b0e540d882fc8017002c2cb8a47001615b42c98ab502ee057407e8a2c81e30d14a3c40498092104c1398265164a002c00285950a3e164c29085970a1e0a9452f8195057e22046bd85ad0fa603c416987510c6e075431d814109a613e408291e316522d6c1078d5b19be35d46ab4b5b8b2e33c2594c59719ce36a46ba8da48d8336f41078e32857f389c6da820f1ac906563608049054a104c1398b250016164c0e88b5b0fa6065473f8e650e6a1ea465241958b26012415281d116b61f4c360841304ca2c9415f8295001616542b6856b11022ca473587331d020b1c19e819496b7147c28787530b5a1d42360c005001601241528a5f082609cc1328b250a3e164c2878d991bf6382c10788811a9e38440e885ad1a6d104e002800b0d82297c59282bf009216542098e410d1e2ac2440c00b0b2a15ac3cc88810f0e1c243d18b298d1e328a209ce1304d236841098e3f082610dc6998e3b1c721b147224b258b2e532452b85930a3b2bb4174c1771479) (ReplayFast.packedGroup 6 0x74c0978f729aeb1d646ba552f8b76172c3894d8b8e5254bc3b5815d029a052c22f95412486362c3b5839b02be117c39482a7054a02b400780430072032c7058e8b059a07742de82c305aa0bc4335954f1d2a0c2442b880903013a5609781331d2955460978f6eaa9f43540b18f3e9b171ca43b583bf02ba05340a5845f2486362c7058e8b059a07642de82f1058555361188684a68b4d14671554ba10a439c35890e8aa9316ec70555478dde2b8210fc1e5043d55161129522aa870c14549534d8bfa4d32aa0d5332a3954bea97854123c2390c2fe868908be05749b79339029a10d42198ce3015954fe1df82a3045e089434f82cd0cbe064446e82c2866f15048f087031c8617f42c984dd07021a7ca9d82cd031608a4488865f066e46aaa9ec5fd0d0a54cc33f85cf02ba4704a9c82352672052c1df82cd080e0b0ca9dc2f505e614a2a97c45f083a1ba4a97815f0cd6161c92183c306a251e4576875b1aeb35d4972553984661a12a9bc50f0af554d62fb85f909f554ce2de85cb0cfd3da67b4812d1db154c625e8ac2967f0d1459f552f8e521dac3e553798b224de2a96c44b09621a54a4e8794aa57101c22255298dd2501aa93c65303fd339e1648ce706715496164833caa47025c0565521aa420dc41bc8c26aa4332641b68c58aa3f02c456c551d8bee1c4aa8bc3050e3222d4426917105d61ba4a8b551ba09a40a410a8f8caa33102c255551785560b42a8acf5b025a3b12a89c0c700514e9e1ea84e7274d2d0e5a18b0b16dd544611b80acaa1354240f0550f86a24b92a86c36f1205540e3ad9502a3a3144c8e8550b99c6067ca84d345010d047e0a5811eaa0f1cec0979406a9935324833550586e24b42a81c3450ce14e5e0cf9396aa030ad419a8229059953fe15a8335059a025c02180aca9fb290c0bb8a289b17010c6c554fb821250caa7cd32f234d53de0a4916902de024c06e54f58eb2240aa79c3f9057e1102a78c3bf03920bfaa77c0fd29dd53ae74991930b0e14c437784e929d649caa77c54723aa3b3c9f39196a9db129c255840309a9107620e91e0a9d7118c3b9441d8a86107292cc18b05990fee374923a87f3150c92c40eb83ca0c8a074c0e723f5003627580eb01d249cc45784e9089a113c1fd83f90de21bac00654e986e2511a8e0c0a726b921be14d83550d260eec36988f510dd1b5e36b91c11755539e34994e50fca1b42a72c6932859538e007801101954d2e2a484c71d514a26944873c8b13053c3b185888cd323bc4788efb111e1e442ac934a8ccb19a433288b8a9bf0e1c91454dd8a7e0c1c39e54db8e6e536617c8772a9af12f455654d39f2e3a0481150b9a19640dc18b90b89f9341c488b820f1f914f7e07e93dea9a3376472f86b11cd946260a791889e373d1c78d820f1e5950162e4818f0b9e5012a67c19f03ad5336a669055217e0c5c87a54cda99a411c189902aa99b0c7418a90baa99340dc3999070a98b0f4426f8528a82b00842719414a97f19bc36854678b82172431e9466a96b15fc90e52c18a2a4b02072c11501c94ace286851b0279427628992b2a1370464035508d8322063417e4f5f9ebe0e9c1d08f6ba11a425c2738f5c9ebf3dac1d7909d1ebe139c84d4f6b9ed643bc27390f8a4ff144493f5089a1120eac1da9098a11342241d790d0a10342041d583a5076a422a840d4b521020ebc86154b5874e0e8483f549f880e01aa8e0c35723815266222843f0be63bda8eacd0d0a8e4752a4ac14d029603f409c80392821524e0a58191058617448cb549195d605e452a5485949e05e4570547d897e12cc56c54518f9a4a32939c4d90b0622c239fd42d0fca1b4a2dbc71724e501de3ee85b680eb01d400080768e731ce427f873e99ef12f43168cf6a8431c5ca0dc68f0f2a48e4a165379828e4de269bc5311a6d5046056819f28030b4c16686e105854ffe0608e9a934b26944d38028a7e30d5c1ae8a86936726cc4da8028a7cf046403d813aa3ab47542fe936f07dd4f960fd81f301594f7e0428138a7af0e2c8b9490d897a24329e7d1ef02b94d2638b8365102d4ade37785310e2e0d949a492e507564ada9e6c14f271704240ae537b8e2e1d743479332921b160c1eb84298a7e48bc3168907121a464c44484eb025a10a29acc341053a0eea99dd24300824cea9a4c7170b061bbc40b533b8ec6462c19d81fb01594cde1c39394a5471ba4928528f8a22168a93cc6e90dde2b9c928c541021247828f1d1e315560d7c543524182460e348b452318d1e12cc368520f8b1e3bec455855f1c6947ee2c192aa81bb048406e8028a3c70d4c1ac8a98a3830d4c1ac8b9ea37b288c8d8c179146d46963d4949ea2f714dc9f851598b0e506a8a1c79d269133de2978cf697df14bc5f7474b8bde1d2a1cfc35f073d30ae1bc8c2aa2831c6c8d2513b823a05aa218c51108613a06104941096c32d7c5b04e7f8f3a45ea73bc53f251d219e1e5886688030f2c2004e3f8f4e38fa634c57d18d12f6e3ac8bda9cd71964a494e658a7e50820ccc38924f1060e0c181988d3b063c34e48cf84f6233a728c58f11ed391608b92069c87150427b4e418a9a483271fc75d06b238d271dc11b295538e634794630f2538d638b87909c3f23d436a4e178dde49442744e13896a0fdc247490b8896242a705c2d3059a1b843894df782aa))))) (q (q (q (ReplayFast.packedGroup 6 0x2aaa214c429054e0a9437885491b42168c2568af315060de470846f188be0a543789363181e2b1c541862d1f41303e6678c0f19713e3e77d87948de312f45634429885215246d085a3095a0efc57284d90b060d4457986f106fa384656e8dff15051bc62c88aa90de22b72707c04b26a910a656384bd15ca160c1eb8dfd08521c5c5794dff81625082607c3d708be1a14607866f21ba37f6097813319ed23de1eb81e520bd1bae26c85830dd520e61eb8b3c8de3051c3ae86eb889622dc71a4567915e159a1f5d48d07d500363ae83711c6a249c4949193001911ce3e383c688c71c5c3ae83711245118651b8461054a118c576846110720cdc22f84730de21d8c0a783bd24861baca9291ec8de31d8c0a7833b0dd7490c020954488e7548415392ce88c72bb441c833708be118c239814f06fa4cea239cb5f11ee1bac552446395da118441c833708be1bc40a7876308e6118c1de8e111c1e1e24119931888c71d8c0a7833b012e08942314473a73211ca378cb5f02be54843784463829e37f46ff81430675118651b883908c2053c915954327c60efc576837d06a21d8c0878a7f15263e3c8a086e912524604426863705d60aac19e4461866e4b341828a93066e057c96683bf06a22d7c1c08aed28f216440a3875d1c6a04bc493892b15c229fc8c9927311ea160c348940709d61ccc23184610d994b3e5af815f14d251e4337875d1c6a04bc493892b15c229fc8c988f50d220a649e09406a59b0efc1a88b5f02be2bb4378d4790dd71c5c0878591028e1d7471a8927125224b4570897712f6464c93988b5100a1364225844d2a0e059445786f10dd60154486873d0c524b3a93cc717277d49b604b820299b707943378cdaa4b7522416752118126032a8e7c5bb0b7a1da25a1c4fb239e54d499c4b17aa1201f40f04839864a2baa20ec10908390cde1928839279a0cda381c54123c24b6c721433788be0cdc0849409077a15049068dcf0b2613748f08e4302ba17f4a9e936f267215dc2bc814b029a368498387032a7d0cde084833708be15049068689095a373c2c984dd23c2390c1ea85fd2a7a0fbc58b80a302ba052c2a0936f28212c5e9088b17166a2d0c3378927111e11b21f7c435124a0fba19bc109066d10ae0ad857a866f15049068dcf0d12164c26e845f23c2390c2fe953d077e05749b793390aee15e40a693071b4210ac19b521190c245163378a6ca1bf17f499c4839821220e27d0c37911f93e3e8b88a7f120a3bec8a04f698cd252fa7a8c53f021e04da74ac0a10409362e2de94169a9b44c40b18f5096c7194c101447386f20ddc60c446d88da155c23949019df638d247bcaa506e22bb2430ce951ed120e6192845f08e22baa3ecc62d228911c6388841c8693144c28a82fc864b20e4238955f11ee0c9402086ef0dd219ac22f8349271a24043ec90ed10c2432a480c2a71946067c1df8327046d21860569523012640dcaa783bd210a082c5334349864a0c4437786e90ed60e6c22f86852a7208d4103922b077e0d44651832b06921f66548830514690d26377866b0b0e49e43ac92e5124e24a44478e93116a1de41a48861238e1f646a68f8f1b161b2451a8e7715210c96374866b01ce24045b182a7033e0efc16782370556078c1a886ef1f422a8c0a3875b06493e86925892725ca4842659d23d245d2d8e377866b1f420a946598b631469387e70f891c96c71ccc37786e915462d8c1b6837118a53e8637786e90cd60efc1a88cb30e6628d43358aa316c72d8c5334cb3aaaa432a5b1c1470eb6161c1a29503221a245409988591dc60c840e982ab059d2406374876b08be1ca43429533054e028c65983be91ef11c4aaf954691171f2c1e3443388664b32238c8392abe556433580e70b0e1644445890121d62d8c9c6847111ee35d47d093ec88e3161c2384b638cd6161c5b18d7506e2558c7d0c35118db0a941df4b638cd64842480c45f0b0e19ac44580e70ed60e6c3428207054e0efc1a88d7524da0c4491582bf046a2404238cb630a62496c69b88a72326158c448890708e211bc1eb84ad265a31b2480cfa1219e437c1a48901030549b622f876b0d0a028ca998729196703dc082819f059e0644a4382f103ae07642f7867f0b8617349dd863c98ef14c492d488b81ce1dac22f87292a8254bc07b810505920b2cab287290ed6053c22f95410cd6161c63b82a72a460cf419a875706a20ef46ba85a5111643b263bc7290ed6053c22f95410cd6161c1df922b06a20df46ba8c77014608dc0c7832f196607649a2926d038132cea9785930be21c4c2e284e122f215ec6d0845c98ef053c335845f2a460cf43ab8cb296c72d8c1828c76aacb161c335956506a2161c3358d7524232aac3ad8cb39a6e2b9a445c66b0b0e34dc3b98cb316c6247c48d8133111622d49085565877e0a9c15281ff299a2aacab1c59111ee35d41bc8c24aab319ac2c39558aac35334a3c50e9a10a43a435b90e4aab31dac39487cb2ab22bb2aafc1091071557624d857a98db31b48b88b52aab70a9c1e355599aea0d441e152118a7618b425e9210aaaf21ec409819aaaab299c1a28aa2aaa70a8c683538d86f648ac15a938c8dbf1b7c3b45263880e01f42214d8b8b26056c931846e9073362caa9476f90721dbaaa9c2d3033e0b4c021815d029a117c0564f739d2a) (q (ReplayFast.packedGroup 6 0x404667811525f60a744a24a8b94b62a2c5488347053a19b431686ef1c3e1dd21f2c54d0b46120468642f992d62a3454f896707ca2b3429885850dde4b3417c91c887cb34348ea83e529dd212eab2956b02f203a4549897d12f22b3c38c830306ba044c9228aa5028e0d0c3ad884b2adb0aac072c0fd0272040403c919701ca4beaab5d56524ae05e457655698dd21bbc9288a34aacf1a2c947556582ea28f20f8c25503e1558e5728ac707ae2b4aaafc29b1505040603f8101027155662409362aaab1bbc8e44195832a0bea1b0c3611821553e0fb833caa8f0e1ca135543a2c61172a9fc0e727a554f603180caa6ab11a49aa8772a6bf12bc9af55338536289aa92c14f1d9d541e0738c778b0a31daa81c7cd24f953ae3e69408a97f145c2bd54518a7618b41fb84d9121d4ade2c291c8a51f131494792d8a55f13142d143e787ce35ea935ca2f096e28ca929c29d1745222625e88889f430ebc6e14cfb86ee33ea18fc14f267503a618f80e924ae491407e845f1f41229e957878a9113160c1eb862d111111ae45088a71df622442358790a1c303f492949218452548a45bc207260d20c64188920911314ec444431f81d24f7c45b90e101d24a14570831f15860f5c9428ae10b0614c457687291dda49142bc8aa51c7e249c8c984e90dd21f4c3c351899c7e206e40d935896930e1c8c448b7863e2ad445b8aeb15da4adc57048b781d2117c6b088b70eaa25e4a7746718b0e0d1c33848b788be4752449c70f0e02175a280d26b04bd13f622488b081d30c7c5a49451001a03a4519844b112628f438b836509661a3ca0d8795016224ac513889b24ee1404a758a350b0622dc51584fd06064cdc51444fd946a160c259868f0e2e1e54495889b24ee13f449488b5124e223c225873b0dd24abc8c048b78b22051c45b48f7853a52fa074c893001a03a45158a3d06ca53ac51a85311b42490c51780e70c5a12f49558303076a28a499b88f6a9d74d0444940e9947a1c5c71f8927125224ac8c988b511ea03a23efc4bd0fbd03a66d08a2f0a7618b425e922f0e6e0ed437486d52682198451a80e92535514618f94511691224e00688931475537e2a484c70b514abe330846e911313a445391931112241c95754898cba1172a0bd19f0af5224e2c39451001a224c51a86ef0cd6522451e4893a8a20034a0b8a332546224c9e68a2a912712cc335844b0b0e224c8e454179b42505aa6bc36525c9525615a8ca2a9130d946ba54178b0e514400694171cca28d451e8a2f07ae1bbc1b292e522ca13a2a28c00d1459505e22f91ba9127247c449846ea82318b473b54058cd6451299fc54123c14ca67148de1043239c28b0c5490806131c21f4dff87a24582006c17500191bae4478e932651003699f83050dd61524006872915762a246d094510b462ac49ca9337095a0d446ff8a74a78306ac433c86710414cfe9e086eb0a9200340a7853f0e522aec6d0815d28a2168c5598ab10e2e039c256858308961a3c99f86e9230219849d5846f151222341bb8f8ea7db0f5423653c1a79a0032375c45f001a46ec37594d70a7e490c0738ab3155a4aae2c1862d25562fbc8c98505120e48ba9d5c763029e4cdc15a8def06794d2e0d894dea377042467bc54126de1c0a006c17500191bc626384030a924eac9a5400d801a2a6a375c15f025e04cc8dd8cf7156500363789341001a051c2c88abb1b422acc3ae83710dd62ac2006cabb155a25744ac800d15651bc60ba86f0a777028c48853978362075a378c6f1157100361eb858309b2051c087853f0b221c5c00652cf85424e5a645c2a1259d1bc69dd8c8b15362aec3788ab2a77715043949450a6ab0f543748d7a8de31bc41b889271c694d161048fb099171d643ad8c8a9de73bcc0a152cd8e320c0c39d51b18bde18f25a4d2cd063e46c45a45319889649ca96dc5872a054b3e0d894cea59b05d487052b385a617dc70547778dde1dda6a9c33d1aa60cea870c31f1569321631684bd0da522de3ae88b71c7d200e25980b102ca200ca724325864a32141b28c98864b0d5c1b88ca8863f117c192831f24ae417e07e92451f4352540ae4f698382102430f84aa9c23187c0ef4d5d8b8e174439394c49a9f0634a024d418ba217341e98d5c9a7317042e4863c961b16fc2e3863c8c2f185c31e432983ae0ca40f048fd8b8e0f442e683d31a810c7e192845f11fa3bb4922949508be03f418f8eed244a4274394811b29e20ef4586431f878e04e40ae92b3007215b42bc831f260d2c3609c8039010a01e45868ccf8b8217240c6818b0c7a0762586c14d0296353c01448fd95d60c9407e8b0d078e489447e86e91a7123f633583c306a223f265cc093066d11ae2b1846a96a731f41b98c58961b1ca43e548fd8b0e35d457646f18b22051c3ad94ea88c309dc0ec4429844e1a1219bc05901950c96192833708c210a437887c70b4e12b490685492ab611cc1e18295054a0d4447e8b1f16a62c3434887170cde3da247ec62d11ef28f447e8a268de30c9419b8461147610a6214920d0a921f1c2d384ad0a1a164c23983c306a20a5422f83eb054e0a94990869d0a7e1bc447b8cb91bfa298453b8a9d0d224e7c93a94be99732b04a068a7c91ef438481e88f707ae2984607ca7703ca2a7247bcac1154618b423146f1959229bc5428ae711ee) (ReplayFast.packedGroup 6 0x2a8c1b583712c5158c6573897512e658b4527837727322a42b17d1eb1a3558b6a19837f2c5702a4a7b5629949e489c5485627a2323ec4108904cac4b20945705623a4fa05d451a562182f628d2b0fc0e9149d04fe28d850d027d587638585ef0bc5586e3ac879d0f1d5866091816ca6cb12c4a37936511810806100837d0405585e13a9535893e1a7a902d20511a54786a9a84fb23c212142a19338ac2b0a2434f55abab5632a43ce8ca6ac2717cc1f840d58c8a0352b08c46508360f62b07c2070d0556b6ad687bd0f761e8c6544dc99b9258364f68a170f6628523f1c7e303354b86970839685f31ecc17c560bac161e943d88af2ac172bb43cd8aeaac13080c14656078b362ad22f5c5eb0066066a697c0311a5e01c2b02c08b107e02d43fb882aac0717840cd42b185b20ac2b00c1ab000e07b2affc7a10ef150661c29418a47348e4a574e399df6225434795b902c638e2a73c66b0536539a95ec059289517f606492bc87df48ec68685fd01fe151c09c83ef0d11506e259941aabfb2abc5258179159d57ee51295f982ea28faafbc0d901d946f68de8a2cabeb3ba42109102abe7009400b80ac802b008c00a80acabe3153c2a584d4abdf00dc4068877030619bc1ec55ed88b212aaaf5c01b0042033aad6d5ad0f561f0466955adab5a3292a10c4b3284156fe1be95be9a5f34bc0c155e9813a0812af3c1e103b201740e042b1980a477c14185b3056152c62ef842100ea52c41ec48238a6e18b490e88230e6d037e0a0813d00b200ec06f55e5813a07f2af1d239092957860a3811306d20592aefc5df1b8a57761ec88771031576e32d8202abb350cc08b80fb29f1575e2bc8eecabab165c0a493a8aba756d41cc55b9912a3becadc55d18a7e0c1c39d55cf87060f0aae6c5790296486aae5c54b0b51572625184a70816032aae3c5530e9d571602982450355103e0a4816e87e70fcc20755c38e360bb2ae0c65b03fd56fe15183bea6cb16342bf9364ab7b1c6c3d68902ab770d8c9df55b9892a124c282930881a7034c3c88929125a22bc402856102c9034e2b2855f01a6059224bc7952472125a0b8c11702e156de21083d88d430c9c35055b5a586075491955a98cba08029d2d3a505a153960a081c9077d526e6908eeca763160429b87170f5e4b944818d7512521aec9d8523da47a2f6aa49c14f014a02ac9ee4cd782361c8484647b9ab521ee466b53f1803a008c06553e78b021ed490b51fb8966539289dc14f29251b5e9f886d69b7b1edc6de474b8a9e1d2a665c52d19953a5629791fa8fcf15449f3415182a244ea3f0c65d1d290bc61788277064e1f843f38204a6db14ec9b654598f52526a08ec11d28b14dd62c793749b7b161c6de55b38a8a56ca99ec3f50a0a4cf425555b38f8a1c1c905530d8a224c32ad8c7c10f522aeaad7c14f0ec6372c28c851f0e3e1c742bd8d1722ee1154420878a985730ac63583731861335e65587ad19ad0b061608bb08ef31d643bc4e398f2a141471c4b4f8d1e312229ac535169d56b63d48cacab571ea43da8caeab5332b43cf8caaab4f1ea43da8b6eab4b1ea45b6551988a6546245dc6ed0de622eaacfc0852b3d568e2fd819f0d0549be022926ea5930f5c96455a180862482acfc551287e04faacec36d18c1566e1bc92e4a753137c9d455998b021de2993c40d264d4e969d282ccab2f130455655958c5a1b3284bd1172096083484b55938236065292cc19124b14a1655c92851565564622984a6ab1f138c27082c2a97f114ca5f84aaa42f1d6c3369216aa030d1c3369118a13706cc84d54ffaa0253fa1a6c1fb069949962ca9264a1db43448768213207956360588adcab1747ac3c55513890611f425140c18182544aac4d4b307b1236e43b88daab0f2304a37441d8dd2107208fc0f7023d338e0368ce2ab0b1bbc39b558388a6130c9b4558187024e3aabfc1e504bd2d0e388810916861e3290dc51b0232486aabec4090a5145f68be8164aa5b15fca96557b81fe04e2abcc2ab05dd4d4628993509bfb189c366490d9bfa2432abbcd39113954a60c8818b059a0b3c0739528a4df3bdc93795758bf23bda9b3c14f1b950fa62a3936709ee0fa40145573805e179c0cd4b3186060c1c5985571836e01aa1b0c35d06c155be28884a4a54318b495049238e2e248aab6c723167745dc3c5483990722cea480c9050ab22402ab5c0e91699551e15a9546a93f06dca4f55698322063c19a4471821211c2ab2c06d01ce04e2955c4b707ee02c495554db8eb21c5ca6d54eb8a7e0c1438c890ea8bb067ca2e54d78b861a02646c4c10972323242ec1470eb621729e3c929276322d439b5165a5ca459463b485d86da07941a2866d064621743bc53498b9e1a02955c36d0d264ec290bc3450ef1387e0998eb2951712f4955484b80b200a217cc84b07361ca4a81817901d2212c17c94d7125222d438b817507361ca4518956911e653ac7328a350e7616141d59348911314c49e3484b85f2535c493924b0eb20d940ba817902be46f44be897901d22b3c92280ab154a47240a3956d06410f96377888885f35594425854d2ad605e4394924501d2168c25693f105f223cc05583e515161c6418181131c3e47241dd886910da212445a82eb055648bc4b0896501c947261a1834714b9387e07e80ab0a9a23cc14a921726ce))) (q (ReplayFast.packedGroup 6 0x16dc566961f09762b8406e8ab30f8e16945608e41146a2a8cae78ae7152258e63ae836b060a466e31689228ac3299c25d8ae115460374559875b068a158452781472c462b344798ac10cda18b4573871706e25414231885b124e29f49258e9306421dd415586e905a203f451a830515220e048cd5623897603a242dc36f246e216c9d754f7924e492c91b456181ba2acc25d8ae115ce1c5c2c78aa30eb6299c4ba8973244e052491f8a91146a05741b58b0b060a04440738105124e24a4496892329ee492c74987fd070a4b6c09b8a7d159a48dc47985611582105c45644bb89762b9aae9c10529ed12ee3d48aa309762a44585892d1192249c7499623149e05dc51a80fd213a58e4ae98accac732a8c06e8ab328da14ac29b8ae3252a2b94b1c9158ac472a8cae98acd28da14dc29c8ae32c6a28d2ae9c5b715ca4f9cb1e546f870a0efa25dc0dd156612ecae9485f90be51ba25dc11b01ba2acc551922701fa4894527909d06e253c425d838114f9574eae98a34ac430374ae98ab2abb305dc52755d382ee574a93cd279149d574e9138a4ea90b037455981772c7549e60bb8ae0897703f425d9433149d12eea428ae301ba2acc912803901fa49e45728aa3047225d44b995d90156028c5668587097600a408f82a7033e382c74585b92bcd12ee074853700f62b0425d859d11823becae955d99546051ca428ae324f22b9453392372496249cae9d50515cd5216912803901fa25d44b9963300b64d7293cc0dd15663904570927915c614dc55185b7159a15fc573875d0e2e4fe293cc0dd156608e43e292790786574c1e352798aa6045c09e81410076045c4ba89730b6e57648d380f30146212a91bc75b068a03aa86ccefb24f2212406e8ab30e2e38d49d787950aca1d5c55190d9152252145278e4506fe055451a92370671436606e8ab306f64362a42c8490ffe044cae1825b02c949e606e8ab30f8a2b9c93c8ae2a62b1d6498a533b8d2a112ca4e94ae91ef055447b40ddac424b5c3cc80dd2c46293a96bc0dd149e166496b8ae5104a2b8c2db80e915994b5e96b80dd149e521499d8ae30a9605d492a8a34a6771dac06e82f9149d4b5e55180dd149e05d49228a34a3174bd42eb48f78716462a06ec0dd2c7e2b0206ec0dd15c61ef40a492d7152225d44b988f30a92368456685a315ae12b4573835f26761a3ca10892b015e23d40b588f70242299c05193ceac7f037457187bd25ae2a4438c8303245e241477d8ae726771ef40a4871906be56ec9ad8e3f14fa2b94551838b0b6e4cea96bc0dd15c625d44b98123029249048b491a717be29f41a880af15ce2a8c71f87a7125624bc44d887124ae28d4183829b07760d0453380ab01462b349e780c523f62b5a0b8c29b2819037e2a680df02e1037696b8aa301ba2f7c548562f8e423be206ecae70e36209457287a10eb24b5c551815512ea25ccb17834714ce057405180a701ee02ac01480dd159a469c2c3866b018a27d456b562f95ce0d7c4128ae50f424d6c49788711252213438d92d7154658bc51a811106020bac1dd82ab05360a7453e8a670716509ab17d2d7248a2a8a96bd2d7104a2b9296bcae70f42521409183590a9658bc493892b1d26226c6de8acd234e168c92088f3015e12b42628a7d15822b5c34892d6ac5f1d743c9939f0d1e29f42fe8ad6a90b2a441a98ae726b6249c4978e9310e2521451a83011b7a4d64b17548595220d4c573935b125623d44938e93290a58dc2568dbd159a131456b868f24a658f60558a6681bf037c0b6548595c2160454883530eb60c441cd948502f628d408b92c501fa04f48d3852b0aa22b041c880c915ce2b5c25a95bcac773a24570563992ea25cc1a28a671e0358cc05380a31e0158de2a685a2ac6b045cb19c0fd237d58c6adc88c0ac5f299cb15c0ab159958a61c492c4ac432b84b108179247e293ab12c07b1d713e3e09191688e3b1d8c0a7962e8b6f2b9cb128ae30156299c38e8ab3053a58a451a85b7247e52122dbc7170f5623cc2a68ac10b4614ec31684ad098a2b5c34785b70da60e947c788eeac532b9cb128ae30e2e1c7455987ab12ea25cc183817b02ea2b8452788f3158248bc4828efb1c7e56ec5518a7d071658ac92156258e3a2accb148a3502f6589240dc81b161558a638496292baf575c3c556298aa625d44b9867912021dfcb14917709c2209438e8ab3290a165cb16c14923d558a62a9871f0c621d42480c7870bc61d3c30a929c8e3b25d44b996292c5a240457187c52b8e1e3438e871f22ed2406b16890115462b9cb148e4115c21ea44ba897301fa50cc0ae8a4f0af205340a580a92a0a1e2c014892b0cc21f9c47a8ac10982565409c868b0d1e0164a8c8ad6ac5b1ba44808aa32c5239045708ae712ea25cc054962d0ada15e40a4814b02b6465c90d8a4f0fce0dc45608823237e2b8ab16ceed2c512406922962880f7046403d9194904714dc38b87a90c5a208c4808736ac5325d44b98a352c522a8c3b1814f2c5a293c0bb8ae10b261f1c9068d1b0a1a47aab14ca352c522b9c3ae9631149e05dc5708e8911e61f1c5718ac11cca169c3d18e350c5a12b4262892908c62b5c94c8133251558c6573875d2c5202ac533897512e6489ca1980a501522a44a7b80dd0e360e148d38a7d015e1a440f282990a021e5ab14cae72c62) (q (ReplayFast.packedGroup 6 0x4e72b35c17b163159a612680531002599e05987f7103d026e0b3809b2b9357240684433890210cab32c5f32671598e18882c291bf301446f87f1050618bc182807293731084018866f2bbd0ac601a89b881b30364158566180a24b1a8eac43523aa021ab2fc87d0fe201cab2ec5930fa550c6317943100e5596e34286830ec2458ab2cc079244903ae1a080eaacaf09b4a9e53118a9e4c42b2ac54f0e424e22b29c5ed07b659469c28182ac9f00e4043535fa6be3a52b26c7bd01d158c69738528a5db1a5497653f5ac6231a244fc75d27e912463d28537096a158c248889511362304495859d0ab238d22b1c5370e2e158c2ab8902906f20dc44f564b81fe50cab24d1a70b2e007c0128d5d2482033ab23d637022e469c2679485017e591675c9432a7d71bbc38b93eaac87370c6df82d91ae13786a688de12c831aac35e8e629bc3371c3b88de0ac7f1d7c3914b438e22042427d8b43090a1e32a51d4a30d2a230444a8efb26134c24709535f914222549af563d852a0efaaecc63b2bb158ee3e385a6ac571eb41b1952ca7471c243c687872c3a4e8c2f156238a961f32b10d58305124632b0fd5f109495136ae9944cac03153c958533b8afe12c499d52c1a5820502af1c36f0d2a1d743cb55d98a9e1112ae6c191031a0bdaadbc5df2b6d16ce2d981acab371834323824f2c0116c660291dd100216c4469555da08a3fcc1268f44aa871e9c38b8794aa7f17bc33f43df87be121aa78d11d209a093c7fc54bf8b2a52fa927c5850dde493aa72c76b05f1535e578879f15d14656042919481eb045407a91bea90b046499853b7a38a194c1868202a72b134427a84d296ff1f146d885e3078e19849db4b7386a22dfca6b8b73272a2dd4a4283591709535ea6b835f1709535e1a8948594be50d63e383c2a7d30f5c2364023803a008c067433f8322063c19f4b978e3254fa375c5830cd6222437786eb120d2e1e523836181d22aba1adc36106b62e5c1aa8b8686b70d4c1ad8b88a737046448c436186ae0d8293cd5430af547568ea83ec984316e4a6b4c13aa5e4bda18ecc2117160da460942e1863a092c1708c10a437045490d445d8cae126422e516f82ce557286cc14f065e3bca7bfcf7f1f2345bc88286a5220d3dfe884910f0d764452740cf7f28263a0480d4f7f9f223eb41068f7e9c1b046c92a92250a2653c2533ca672485339eb19811505852b9e164924295cb039ca194ae38a425732570c0fd244a073c1664ad78e2e4f1ca824acd86fe0e0c1614ac195821cd439891109583447c3999112956700b42ee842109ce0f6c46dc8db0c5d2a46017828323fa457a527c1171bcd28d634795e3261d280644a8efb24ee105e282878e81bf1c8417d40dd89762b8c57387a3082e2b9425d8ae319ce28d406e8ab301be28041bd8a91060a2b9c1be8a7d06a2066486c890522e21ba48f6441781be03745598a0115ce163c25d8ae319ce28d41bd8a91060a04441bf8a4f27d20df453e83510a7e06643ac879b2b36248c49487fd02ee2b84a8b8e0d01ce22bc7a884170b4a2b02500c0dd156606641e1497386fa4e3a0ccc0df248a28d4a1a8ae524f250d457284bb15c625cc570862d15822b9c3ac84bb15c6066454887190f3236844798ad7159a25d62c38a0092e7037c06e8ab3146a25d44b9939aa86b28d406f80dd156625d44b987c715c24e6e0bb8a4f27330dfc956d5d3286549e606e8ab315ce1d6425d8ae303322a44182853f0e321e6406f873d124624141bb83751df6293c53e930f02aa506456b518781ce490a2b0c1f70051066606e8ab301be0dec9cd92290332046ca72419981be0374559837b056a48a40cc82cf033b070c1df419981be037455984bb033216e42e293990e25066651a80df01ba2acc0ce87c7033249e20cec6e901be2b942b084bb15c614fc06f80dd15660dec91481a5056a0cd43cc91872c420674570518781be0374559826186f60ad419a922904c60efa0cec4bb15c62b9c38b81e314fa06741bc8e7f0d2224a449588b5106a1cdc130862d015e02c4560918715ad12ee06f80dd156612ec1bd82b50e4258bc956811b149e521451a44bb81ba2acc06f84bb15c2339c51a94352bb251a61bf83c2a86b037c0a784bb15c22a446738a350a7203745598ae70e3625d44b987990f8a2b943ac8581286a29f41ba890302ee12b425f84b9149e2b3456b837f02da50cc229810528d150d66738a3501ba2acc06f84bb15c225d44b9837d02ee293c2079435017a04149214ce7a48a037a551c7c52521299e0a787c50ec6346c67391ec8ac32f7c52744bb81ba3a2455940df8ac22a4406f80dd15660a9c25d8ae12ab60efc3cc87c90706299c571456181ba2acc06f955b0f3212ec57087c915c61584533ca4f01d258aa2dbc305245d158625d8ae101ba2acc06f80a3014e2a8c573955b0f322c2c49488b50f922b8c0cf82a712ea25cc0a491ad02ba28d407b8e770052189c58b40df89762b844b9897501ba2acc2db8ae50ac22b8c06f87a315cd16de06f85b715c61e6c57345b781ba2acc25d963a81bf12ec57080dd1566037c7448ae28ac3152c3e48db10e12587448040df94ce12ec5708aa301ba2acc4ba89730ac214ac29f853b241a28d45608ae511e61d6c56692db2c4624545278efb022e037c57383511c69158625d856115ca) (ReplayFast.packedGroup 6 0x48324e2c585070a27144e48e89187d27263ce8bfd0eba16dc1c183850cd63a2461b8c1b1b421c6c4fa8c48938b3a2462e45b7870a16dc54243e58f5e0f922dbc5b7070a1e743d18c07070a0e0c2db879d0f462fc438d879917fa1d742c789c50a5e1364a7d8351104a39049068b270a2a169c08889c9098a2d3c96f8c4893930e143d18b271392272c297841107062fcc0a491a729f2028c06293ce97e330744128c1a8b6f0e0c1c28a7117fa2c2c49488b50e362ffc2db8bf11d120e144938e9317fa27142c2921714b2464c0a4815d0156039c74a8c3e97e3249c8c98bfd0eba27141c28c07104a1f1c5f885a7098a30fc5728e94980f3a2462d4bff870a2ffc5138e4115052ffe5fe8b0b125222d44938e930e3627141c28585242e29644e38a810f92556a4e3c52f0c5a56124e2d4fb17fa0e0c1c28c17138e27146298c0717fe46b45914c078f3a1e8c6288825189d2ffe38d8b0b125222d42db8e89189d239e04988e728952ff61c2837f14e5040e081925c817f50cc05f80c523dd2feea7d80dc97f30e1453f4bf7a9f630d25f9c58f0f46306c61b8c3f1892313c088871b07ee466426c944e97e30e1434f83831836316c6248b4f241a1f1c73e852b0a924cd41fb8c3697d704bc8b24be98f364faa46bc1850c1a235a5f1c52d12052dde5bb8f6702663a425bbc12f025a3b425b9c7c50e12342c2f1494383ae4f140f0490f89721a3c9fa423d86ea54b20f7ca6d121e250c11e923f07fe1f1c52f8825181207bc5128a6b14de0d7c5bc868b0d1e4a3c53241ef904a1f1c1ff8599144a297c5b98c090a7a29ac5378a6306be18b45bc84bd12461a440f7875d14b2156452e423d94da08f44878943104a2ddc52f920d0a2a481c29583ff24f630245128a6b14de58e452e4b77a4f62094604839b144a29ac08883ff2812169c06e84d90c5a2ddc2628a650b1a0fdca754b77a51a14548b491a70a1a169c2d28593099e4c84064839096e70c041818b14928708f452d490f87fe29b4412823d121e39042a68a5f0b4612b42cc8c0914d628fc52d8a6f27de0c0c9178943120a131471c8a64921f29b411e882507fe166460495fb14be1f1c94694090b4e14ac5358a3f144a250c52d80dd0e320c142c8810f098a18b426c890f07ee299211ec23d14dd21be316886e87c3111422083e11bfd08f65368b7304792dd61fb84b70d1e518ca564b73a4ae28945b9817517c52dce9209257266e2dd43ae882517022bd41ff853d082216646048b7716e6248c1838be394be1f1cac04be18af611dc9834b838e0258fa11ec23d24ae289211eca6d170608f4afc4b8394da296452f87c7078e0f0c1ff88250b4e0a541a884ad281a29aa11ec123234e296411e84ad25e61a4460483ff0b4e1f1c52f836314d62de638b83071966550a11eca590d2230241ff8bdf104a57945bc8a5f0f8e0e0c2d39535226e41d41b7823d04962fac85a90150c5a072c8aa4b7987fe29ac0b8c36302e12c469b689288fcb0fdc257829b0d2632143f29276927f02148bf43ff87fe491449f4b0f896619ac3ac95ff0d1e280448a4943981259dc531493f94c20ffc49f8e4111e630247448da114d6298c5378a6d16fa299249fca6107fe29744a1893f14be58dca818da1095a58d45378c0914ca29b451f8e39122a36f24a1c8f314c524fe52f88f30b3220946d08c0914c629745378a6b14ca59341ac9421147e02bc9a948a780f6512a375c11727ad192e335844b0d1e28049bb43ff87fe29822acc0c925710ffe1ff8a248a0f1b6c67a43ff91e6152437585991b42168c2568b0f104a07ba176c27504e6103a0f7cc0914c629945358a6f01d21c5c3478a3f03de3becadc8795015e0d4420741ef94de1c5c52f830708963024482888d11de5374ae886e903de15643ab88a683df1ba4315862914be29bc3478c09147e1c5c2258943127e52b499989291256141c1ff884d113650b405791a7081e048c1a88a5b05da0bac36d81ef0cc2199440c81ab230208e41c841ef8d1e112c918829b2b8a206440f88b90fee07bc3254b0f8a92168c2568da111e6297c6048a6d14c65014532858714de1d643478a0111de245491883af2bfd26fe8fe94b88dd729845bc8549241a23cc6048e89244e1bac6d08bf717c22c3c5fc8bfb17e214fc18287590d1e516c37486ef24a22fca375cb790a9248346d085a3095a29b42c392271d12302433586eb181a2f945ff89bd8eb21c6c4fa46eba44e30244de8b1917ce1c6418294fb0dd6301a4ded22718122df44de89bf162259bc5f193990a7e2fa41b593eb29f62ff25bec7170eb225d25bdc58713e92de62a4920d11e63024b3c8b8316f23a242c38da1170219ac5bd8b8526864c3c3ac8b7d124e1bbc6b9567991e6298c2cc8c091d1259de0748a6a981330243d18a6e98133024535566f97c60c1458852bf87ae298a5bbcb810c5a2dda604d2bf18110fce67c83f2acd7099caf2549b88761352604d66b14d23024384966e981359ac3cc949b181159d608c814098133024b35ca6914de1e7c5364c09acd6302452f87ab181559ae6048a5f0f5a59aa604cc090e121e641e385e303a20b3c0c88945274556de01895b6ace703f492c56719fba3ccc126901aacdf29ac3d28a6eacdb490ca198398a9f30524a7c939d80820572604d39d181a1ea4604539d8f76)))) (q (q (ReplayFast.packedGroup 6 0x214451835298771bbc4fe4913879e3434042835312e2228c4c887170eba051c1e783d312fa037429b857d0f4a1364a7493652a0a221c256896b124e26242438e930dde244a5fcd049204a08547c44bf3a086407c10a8f82810b0d4c18884df003e02142c9893d02921f666a0920d0a2a2fe225ac5811aae485a042c93d096a02120b4c0ab0d010216a7d8353244e02142cb87d91aba009400f8bf302d230d663680ce97e757543ab8b5f12e2103c1a8897d097226443d287171623240c4ffc57d01b927e60a489b389be35023ecc353004a007c28a91a717e645a225ac9b306a702144af84b5184a1f644ff89710f7a25f42a48b11127a25444fc830306a624dc4a881110a7e57543ab8549079e0f444c88c1b27a2248c49480e70c4e1ff4606d323026d2c46606893c93ff5934662897c93f3165c60f47d992be1efc25a895f010a15445fb8c32896b12d41e78d0d010a257c5888b0d187a1efe0bd8936896b257c5888c35010a2c344b885cd0ba217542e385bf096a27dc66a862d0d321f4c61d8a12896b257c5888c3512e212d44fc84b90f7e31a44608efb1c7e27fa25acb1112be30d40428971187e1efc25a8b0d09a61f4c3ec4c3f962202145868c3da8fe17442ea85bf0b9a171c66a897114361a643e98c3b8d1e455261ac08512e228543e084b9141e31a44608efb186a287a61bc11129d5307e08b8d5c9623257c5888c1f184b02144c14c1f810a25c460f899106b224dc34787bd16f22592588c085130624f44af896502ea25c449b862d096e0fdc3de858d079e1534686899125ae38fc38b84d91621307e2a68bf7822e59225b9d04d2132083488c4a0b821213ea075c35501d5273637789ea936b390c1658d7a86af051c95542878a9e4e220ccc287019d02164c8835712be02140cc89a592a2489c49e4199936a02144e6893d0b6e103c057836b134a25c42e685d10baa171c2df869919aa12e434793f5226e13e40cc49cd934a25f24dac085136a24f2042c9a5010a34ca4dac5cd0622174491389b50f8a30924dac9a512fa0c444b885d1004e0b0c4a8871b2bc6249c749955b128a2dcc9f389889367045c4da408593660c4401385d1010a0b5416185cd004a171c00f86992c66045c066922501fa0b3457083bf07321734012819f038a58224dac025003e2fda4d9c35712bd02161ab895f134a25c42e685c71366254467883810d46021426989b50972282a042c0850c76349a4dac9cd1cb526ce7068950934b0d5c4c9ce8912bd0d5e1ab89b3104a26221abc9b5126e26cc2c98cf1134a264c1cd831112e217342e383930d320d5c1a18c37132126ce60f897c934b307c4da83112c6a267c2cb84df029220946a04993983e26bc4128c1f135e26d44c98027002e007c012859319e226941a9831113660d0c1cd89710b9a171c4db8699072630de34790f6983f307c6194c3586b2306a619c1791279307e18885cd0ba2307c6198597136a30d451089a119e2275c585892d119225c425c83cf18d234345084c35986626d44b883cf294e58d44d1899d06b230d463488c11df6306a61ac4b912e130ce3d68990936b26d4614c175127926d62e883110b9a26d460fc76b184926d618885cd0ba205d460f89b5184b1da4aea4c1f904a05ec4be4c1d82224dcc5854c1b8eba1a3c3c94c17879e0f4c2434c158b26053c9d44c0d804a007c0919241019e469a5ffc76317fd301e0a7839297ff165c0aa93a897fb164c68b4bf9a2d2469c1c2944a97ef4b148d38bf3870a033a5f8c7210b2e048ca624b7f8ae215ac2944b4f8ca652ea595c1b105512c8e62c8355193107ae0f587b919a507ae0f58caf0f6232a24e4c7210fa51d2e58991da8e6f108c03a42b18bba108415845b787060e14538838506fe29cc1c28a8506a20e1439b89c90b6e1e7c9ad871b124e3a4c3a58a272c6a2a023a5c9c90e6e1e7c3ad8581070a0d4429c8903097e4f9c53c80ab14b116de2db8bf906fe0e143a58a7294fb1c6ca7a474b8e6e0e143ad8a85070a0d449d886ef29f629f239bd4fb070a2a141c2873713922a0c3d4837f07060e143a58b23182e2cac60d474b895a13044a58947150229dc3e28db10e12153c3a5890096471ea45918b0b184a30a4595cc690e12231c47a8b7e964724ac49688f5119231a462789cb8e122dfa4e4c5b717f127163e283c68e6f16dc1c289c50e6e29fc06e87170f460e0c1c283510afa2ff43ae92d1120651644938929095a29dc8c988b50ffa29c48b88e7702220c14a19862701ce4e9c27547378e6e2ff24e2c5370a62313239bc3850e6e48fc591473786a21d7438b85b7070a29fc513857d28b2045c8ca8a768b6f0e142db8549241a2a0ca7d8bfd0eb616dc4e489c507060e143d789cb183e314c62187190a621614377866b17ba1dcc073891f123622a445a84e90e6e45c41ea86272b3e2caa4e5c9c50b6e27241c2835125ca249c8c989cb15ca31da4e5c7af187a2df46d08c448b6f27244e285b7070a0d4461d8c330f46272c61c866b0b0e35d43778bf693970d445fe85b7070a30ec4e287a325a224a442688b50706305438d89c91c821f1c58f8111060a45c417586e905561e343c3955b2902193c34149c98b6e0e144798a76938b16dc1c289c511e63a2461b49c5870a271474494fb189d27161c285b7138a3a2461b8c5b0a92) (q (ReplayFast.packedGroup 6 0x12046d5934d07da182c6db84110e6618ba2d9c4dd057e1aec6d7400989ba002426e82ae8003137400082af8bda179c6d182bf1b5d00060008819101a1374004c19b032e00dc6d182bf19f2366a000cd9f05b6137400491df1016000496381ad1b5616ac0cd8037005e368ca528ce48003137400080510336580c67285ed1b5652946d142ad80a6095c0d340099b36367c16d85190a36069417f85730ae21384271833b0586364c18982ad055e00242d9484b8072137c2718093109533ee67c8d5f0426350a67cc21b041e36ba66fcd35026233ba669c50d2a6d036606c87e8998b190440f87f701691286251809b094132ce2dc85bb0d3532a626e857a83d71ca40f54ca7803e009406541eb83d631743d2879b194d321655e84bf158512862ca8517094215ea62ec1eb0f5a1e9c3d08cd098a32bbc3d08af0952318345484c4f865e347261fd58d150530ee4af829b129530d621083da984b0c2c1a582d52cc530560f7866b14c50666049849f00c60662606c2552c090c761ad831c97ff00c4aef4bfd806252c25fbc5ed2bdd281e25e8a0693cb16144f249a1806e26825e2c07921352df601b96528ac71e942b14b178bca5842545c7ab2b7527462f689d0932f08344cb4a358c9a476a350c27f0d4128863e28bc493b304944ec48fd91fa0212050c0a12911286e05095a8942f36b40424a138222545a506c2a72a152376ae688dc940f14c49644a038a622a2a4fec00f162d27ce3d1937a8e7f12cc39f49ed8e2e483a4f2c5311c2d27863db925293bf1e6c6ba49dd8f4650824edc58325e1276603e949e93a70d9467d49d1806e0f724e7d3f30382019c67c49c38e3e1864a5e49a3826201ca4d0c5ed2872060a4cfc3910b6e0e624cec045057e1214a2a93829333179c8af4997847e022c6254993849e096481749718b2e15ec28d816c913351c451b413b8bce52e2040c551010204ea3ecc29f107a471c601915f0b5657123ebc12f06111f3e3db8363262912ee150945c86a70d4c3d887a514410d4e1a98a1685f3067c745408585f2021425d8d33248a30fa375c7992ab512ee451808485f3257c375808509760be44c446eb8dd602143e7817912f91f3e042888712bd1bae5fe8c3e8923221c45187ca810b12ec37580850f9e26643eb89db060e24f4aea87570a7e25c41e783d113ca1e9c2488515021a048c4e793d106be3bd4073868f124624a45bc86270ffa30344ee4491810a1f3c3eb89db097627943d38717127a052424889e10dd6266418395d50eae25c48b4816b06a202bc71a8929116a48bca1089dd11e6277a3ebc93d010a12443e789e10292165c26f801f0fb11f3e3758491127a165c25d87cf133e345c50b87d7244e481c4e985150e320c146e78a0d2486039c1a993d28faf1f3c248893d0b2e345c50b84bb0dd6267c29f872913da583418387d713a61c6444c8997141a264c44449978b2e345c50b83cf09f61ba49668993a47a286a44cc99f13a61c644f683070e52583450b80e727a6042450647d797be24f23e7c93d17be24f40aa8c5d0dd612ec39489710f9e14549468c151b9e168c3cc8757095a1f34a1b9243015e039c3eb89a113ae2884508853f0d1e310c26c892b266a226c1fb942d13fa23cc50347d791321f5c4d18e51133922664ec8e5113a11f5e29f8719060a4f4c509868f146a2df4a2d83f7140623cc4fb47cf927a009400f93d7019e379a375c93d0b2e12ec39481170dd61f3c2a68c248f9f24f43758e45022e12442cb84bb0e520f4c26f89ed14361e9c5ef87d713a635741a883030a56151c50693eb1bee285a375c93d092202144f085c709761ca408b85970a9a53142e887270292045c012801f02da05ac1c680ce8d4722644948b74892324f4248808512ae0dfca208025003e30d2248c93d010a1a8c4ed8c4f010a24f435184bb12e2045c96291a706a202bc37589dd09222792375c93d0aa212ec3948bf68d47264c25d89710d461bac4f9871717fe27c42c08dcf0a2a150c4f394a327ae270a375c6a3079e34343df46a3897616643948bff0f9e26444af89890976174439485bf17fe1c4c06e899309761bbc351817b0dd649144cb46eb8dd624da351c9710b9a171c11c86950d4645724fbcc3b13ed264e25d872919be12ec3d2808513ca1e64a3444bb932612ec49e499398a2264a62ec59307a6137c6884c51810a31444ab4c538d1e1eac3ca4c51a48a05d449b49bd86f23d3a25dc4bb12fa264c4c188250a962fc44b88951131226445ed892b11ea1edc34789bd12d602ac2d18945095a494a4dec66b0b0e1edc4de49939306264c25d897c989f05ec4cc44ff896215fc27f85050b3a4d3c93b4c4d918231a23c7c57f08965274500878f118213fc2ce4a4f8afe112c3ac91a48977260c5278c4d097626245278887127912ee52784bb189b30cc4af44bb949e24f461f859912e2264425d89511a6631261bd811b2c5d12ee3cf83cf249224b44648177126e343425c8c690975293e61f83d309be37dc4c48025003e293c2c089710f7e24dc4af853906fe2644a20879f015e12e42ce9143118130f638d8c3c98871a3c38d878e987f02144ab4c3d8d1e4c22612cbdf1ab9293e52786eb019d287e3cf8a1e810b02146124c1f8e2e14dc3ae87a52a19244e8c88c1e86a71e6c50d408586a602144898d3286a7) (ReplayFast.packedGroup 6 0x364c36d8d971b3600b46c7818b09ba01dc2d982bf1b4617a42ec83450012212c0e981c51a1e36ac6b683a90e66206446686f4801317740008d43073a365c1658db719ca1be46d580d90e66002407e813316a11be60008d43073a0b2c6db84dd0b660afc6d185e907920b146c986db031200b46c7818b038e0bec6b68db30c1a0d2c40c86b71172369c31f84832b4517766cd80770bb20d140008d43073a0b2c6db84dd0b660afc6d185e907920b146c986db0312062c27084df0a321434394875117621bd40e382fb0c7e23ec6b68db30c1a22f22eccd970a3614342ec8ce5028204cc51245d98002350c1ce81d3038a17622d9c0011a860e741658db71b3600b46c785711b5e1e2c10c85b280ef01dc0008d43073a0b2c6db82c51b261b6c6cb85710ae60cf40168d8f0316146428d85dd03a6071c9308ce51ada0b648fa8c670fba1e2c40e82fb069636ca2eec0011a860e746cb82cb1b6e146428685dc80ef00046a1839d1b2e0b2c6db85190a1a01dc2eecdab0ea21ccc0008d43073a365c2b88573058a0cf46c985190a3603f45a0813319ca07146b682fd05b2319203bc0011a860e741658db709ba366c3b88daf057e368c2f483c90bf61dac1628d930db606246cb818b038e0bec6b68db30d0247d4306863f00ed17666d58d6d1b2e00046a185190a36143416582c51b6e1d446c982fd0e660b645f244d78696091c8f843ed8a3614340a040d989ba145c2868443088a1204707402d87da33940008d4309ae0b2c696802d038607446b68d971b56014430580d91b4610844d187e9180a06b416c82c71b25036602880011a860b2c696802d09ba0eb420882c7134603646c944d787da00046a184dd0a2e14346db84d7038607446b68d971b56177439985d91c1e0eb424084448bb336ac3058ce500a200046a18da3084218bc46c8c05035a0b641628d9289af365c1f68ce51a5a00b40008d4309ba04c40e181d11ada36ac028860b0bba1ccc5598da3075a1044a1843ed8002073c6a140018002365a1d4c60b2b890e762b9815c8697091c14742fb8c260bea189c819101a580a004c4dd001107ae0f58c5d0f723292157c50d251905b62108bfe825701440374001800235b46cd816d1b1e0ea415781cd19ca04cc09542fb89c2137c2f79390855f05b46c78dab055e1af46d742af82da363c6cd82151b5617840cb880d10760ea40008d6d053e1ac411c8db304d7187c475416d800235b40c684e109be05b46d9861f03923394017826b07360abc32685d70bb217bc2fb819b1b5636dc408873310aa04cc18742af800235b40e580011ada0724672802f04d6366c67c9223102223fc43188551b5e0e6c17d84e109c636ac1578da3062636dc39987710df230946c9431389ba14349a6804509023aa49b042af800235b40b68db3039233940178d9b19f2488c409887b1b5e108458b8da70332343c0278d2e84d7366c1d580011ada05b46d981c919ca187c0c684e109be145c28c850d04d619342eb85ef0bee17e46d58db70ea2368c221873308423282135c0011ada05b46d981c919ca00bc1358d9b19f236bc91188111026215443187ef039636ac18986bb1b4e0664687804f055e18b403842af86960c4427084e30616309416a8391055d0c4e6cd8cf9000235b40e48ce5039636ac0179223102621ec6d787711b6e137435d866b1b4e56dc6d1848126990bee0b68db304d61a7a0b6c16d04d600046b681cb1b561a941ed8dae82db0bec0b6815f000235b41de8d9f02c60c4c68742fb80020bec6b6416d800235b40e58dab02da1ab46dd416d800235b40e58dab02da1a946d780011ada09ac0e4839d07b708cc154439d99ca15cc2b8856f0a3614341de814112e204cc583416d82da09ac6cd80011ada146c28683ab039233940a081330d222c720b6c0011ada05b46cf83bd05f736ec0e586ad1b5505b6345826b0ae615c428d8351067605b417d836f19ba00046b6856f0a2e12ac189c0932cad0bee3488b8884d70a946cd80011ada09ac2b985710676138427182af03620b0a157cd9f073a146428d8d9305f60c4c16b8c60825733940178d8f032607841578daf2ae6085c409812b0fde013403742af800235b430c802f09ba0afc2f78da30bda066c408881310aa1fbc18780750e52104431e412b8326488c408880d10aa20ec184829f05aa08e44a14009882210842118da32ab2369a000c4dd055e002440987ef07da368c01b812b05b2364c0c88001109633941a7c051105100061a7800907da368c01b8d0f0fc636cc000812b05aa366c408885507560f6c6c78215048a1f621edc5730a3605ac28683db251a07546dd85190a1a36ac3a9873517ad0f6e13983bd25c10d3e00483ed1b4600dc687805310261fbc4148ce48257366c00483ed1b4600dc4088855101630141d587d706160c246968729025204cc09a812b0082339426b8d8f042a0d3c43f83db1b5521fe3b5819309c221fc6db82cf0ee206446d7884b0bde342c687487f8be24ba226bc3db03aa36aa1edc81310f6202c6028cd909ae4b1c396804d00ae014c043887f1a1e10448c9884b07b254a41ed47d787561f5a685c4e109be014c3f181ad1b6618149c845b38ee229b21f6c815117e204c3f784dd008a0fb46d385b31b565294b098ce5082200bc028813300e50fb602284dd0866))) (q (ReplayFast.packedGroup 6 0xef4ada527797b24d6a93ac37526b54976336866f16ad494e5898682940f281c74a4f678d1e3d9a616c6910d1e30b21efc45307bd48f61b7837518c548e63ac875b1939486e25b8c5f8a7a1c6c62f4a018966280262fc68f07ee317a2aec7170d1e486c1fb855ca4371c5c2c7862d0d460fdc9b6520f955a23cc55751ff870a50640649460a3fb0ef483f51f9a47247ea4a1c725128547d638c83030e7947c6399909091b332cc46c4c5386be314a5bac4b70c5a2dd28d7c3f7115e1a8a46bc8d710410f8618191af2599020e9c984c901060f828f7c5ed033547a614d8a8b06c64a7a5bac68f0da623bc44a8efb16e9479614d8a8b0d221402661c691198530f62598c3c8f1f12c43c749138b2e244a3d0c5870f41477e81d8ab688bb15bc22e4c358bbe30d28dfc585237d2fa62988be8805700acad54243805e090a373c7650dcd1f5e2fb87d6962f00c458b4433808a10ca8e9c0a32cb545beab495d281a7163c0694c3d8f6e539a587c7a918791e863d08b0e96f31e8c5bc45218a42486a8a1c59522dd0036094800c9647450c59149c78f5e271a8dfc7b32aa946f604596688fcb1ef43f2409b8aee026a1f9c59311e64abc1f9433fa5ce0cfa8d2c7ab15e146662ca87252af936de1e883d31b6d465614d8a84a32304940db82fc913b067c194487f8e8a227219fc15507160cfc43f518ba33e462a8bec71f23e6467c97a515fa4ca1d9c8cf91f32af913fe34a84ff2c55457625280849f3719ac7cd4c0b993231640f28c0aa2ab2c4c3405137a26e0b3a1d8c1f903ee175c014872507613e5e1b1835f14e1324e08b859702a63e5c6498028a2870d8c1ac8c26a27757b42674c9399264e6a89bd281059942d626292d8871b0e34b0c4157824a24440ab954e901f203c2764ef98e420e1c08d8ef8a137200c56d4cbf8cde19b465f4bbb87ae2eea83ac3f7095e2fba1d1d0fb0746434281dc29b15013cce79991e52035405628d916288ef11dc2bd47bf8f7e25f2649c57302d5323e7f986b91fe932366468c8f191a12dc6494f9b897e1b427cbc153018a00a27c9c50d24c93e1e38b8a8a9ef703248c64f67896650b261bc58d0e320c1431684b7245e0fdc4828c37112a51927abc7dd046d3d564648d5c9e9f2f649cf4b7b8e2e19ac3ac879d16f53a462ba857727a9330e33486d0988b330c347869118893a3601c8442847b1c6c11e4e81a9da134273ec5750aee0ce2733c1a52af1396e2ba87868f2f051c3ae83710f2d38d60f28e349cb31c84ae34e359b36413270bc5f50bfe1d426dbc4ab0109338e3138ce290df52ac08c91c08abb157c2ae434d896e21ba0dec387023e06f4a7f834d239902860508c4e8abb15749994cc986f202c49764c5fa666157499a4a018d1e1d642c3866b08962804446891526a9306e1b88c1a83b7076c664869318bd076e34881da9b6702842bd49d1aca227425f9cbf31b6e083c6d94db79b6e3ea26e7c5110a261892124d04904923c926ddc763067936de5f9820b1f2536ce8218209211d36bea8d8daf268a42626d7d3fb04163e6a6d6c3d107a6128c0424dab9d0236ac6d6820b04323e1a6d6cf9704263dea6d5ce812826086ca694da7857647e26d1c09711ca576c3c44d9f812e080241cc8391671366ea9395c10f11365e01b85ed0fc51bfe3af86ff0f0d35ce6b9952117220dbc5e84d938b1a4c626c7c2451fa135d614c8691215d35cea908ba69adb12f49f44d5d8f5251b26aaccd32419350e6a1812d025e3ac26a1ce8d02663d526a0c1fd2bca027c0b54d2d8c9a47da693c1e506de3d5a68fc44b13b516e62dc92dc9a3b0a9c1df4d17827a0454a004d11859a50040ae801b2275343e2e291fe98eb1d8c63a41bd856a06f417b46e7857a1b9a685c5a32c46169a3cbc4a3094a1a2c057917d0f2d33e6a39813899cb0d7cade4cddac3649d43664a07aaca281a58dc13316352e8626285a686b716143ac87a1060e1c5c37792a711110c761ad831d19ba0d9c1b98ba099bb56745cc4cd9a07640f43979034994b048c1c68172994305249739331279d224e449929d0f0d319628c865723e531865d885e298bb35ec8e9933e984b46f4612817b02ea2942612cab517ff05dc5234bd78502016424f8b89813a033a5b0c49f099d11160e7847f075a07442224b5f8b72347a216c5f3085a14a431e854507e12c7603091e890bf2d845af852d0a662d921f3c7b510bd0f8e6bd83e707c6133a559c60b2409268e0c6818f0515217e25f885f22b1250e0dc82fe9213093412a8ff691ff043c1ab48fb9aaa021245ec8bd0dd2154cb1b83ff095a25044a280fd26ae04f409c811500fe4bec1f78c1514c64df406e48d9898a114c98548bd81fa22f48b38a5a917b03f4b1a8a3f06ba4d5c99f81ef18122504537894501ba4d6cb1b8929237e0ffc09c84ad25320454297807f12124bec95f487f871605ca431c27d2bc920a641486ab0d863962414ce6d0d6e39523ebc4e109ba1f5a3eec2d30f064aca1d4c24707511f5e3c187128f73397c73887331c0d132e12384ca8df31dc473344df831e138426f86530bf6175a37ac8551039177632685f70f061a022ecc49f2c2916ce30f82850381132e16c83a98c1a06a206cc2d9035101de0d3830100dd00b63b88cee8013090426540018002350c0cf80011a860e741658db7058a) (q (ReplayFast.packedGroup 6 0xd86a04928d26c6152c1b0910296630354191893e8bfb073c0e885fc964f38bc71985a5054e50249b1932122061a1460a91189643537c06883eb1e992bf61cb90fb18562e645c58375176d0c8e31a832295f72bf457d43238b4a4a342a583228c6b49f40a7928d0b4e14542a0854902ba4d8c8b98de727ae024c020931f015a3ba48818e2f1c66133ca9a849b223a313c31a493f976a03545ef80d5176a2c845938117127e2ee2593cb2716952c865a58b21166243425a5cab516960a9ca244bbb8c22015c0d54b3196622d941808c78976b03545da8c2527be2ee626a8ba722152ed6aad8b4a973b2e445ce837517a12d2e7178e3326422fd2593ca3715260c048684aff840e02b22fed5f52225035606a8e2f029217f494685a724fa14542a0854902ba45a40b593630082024c881931f19122d840568ee90192450c88e8aff0c6b4134593863521312c9e1208a7901ba0f5c53b4aff8cb657a231ac207045e08cc7d8911902761a944059113180a47740e58f5e8bfb2c9c06a8b4b0bfa2bfc8858ba7169618d455a96552792226453f8ae9060e2bb438b91e8974f2ed45674b4b8c6a2bfc8858149169603245d3816b0a2a2b3c5dc8bb5897a32125d3c63515fe442c55a8b4b01924d4c11c848902922e9c25e8ace95ff052426a8aff01922ed4af88bb982d6149c9c44bb58c6a13542088aff156a03249a985fd047212240a48ba79e9a38b4718816f02d62ba41a8810d27c628dc29f8aa515da2a4c71f8929116a2134457805502220c1473b95c30c524f0257fc63502922d2c091816b15fe29fa5a5c39121f62c8c5a8923d185d2d1e5a38691188d2d1e663869318b118d65938b4b029250645a3910b159e2bb425e897d154a25e453f8c85273e249c749863522b22baa5a3c1492832489c5768b4721f648f45d34b47968e16da5a5cb271642489c5748b4b22162264549830521a12d2e0a49419244e2d2c20790fb285e44745a88691174f309c1b58c1896a3326463e836718b12d2e2db8aed168f1a4488e849f1e9a05ac09085b31ff20934122904d21320a9ca3b4b2196422c9e268910b28fa2b3a590c11702a652144be89792c892bfea17911d0d222bb257ed56b16a112ce51380b114650fae5238a7501622ac21b0c36109650c8ea049363220649f41f58afc836303f4612413594f202c456540d581aa06c409a8c25104a0c8a3ecce9501b90c8e06a81b1026a3094191836107d705d4443436186c22ada191c7d92812169419183eb22062bfc18390d095ff2efc5dd8bc895fb292c06e83d714911f66a0485a507d61f624d6cb4701d22d2a443ca3901d228c23c8ca490c5a294a191d4090b4a0fac57f413581aa04d441280d5026a06c419187912b02221c2d2955b21a204cc9808ee8910f1694946854126c6440c41c88872ab61dac71a81ee910f2c840748b268f231694946854126c6440c8688afd02663ba4aad9300864b03a456a4323878611cc1528398826b06c406a9479064a04d4ac0832315da221c5678a93161624ac47a89790c6a54c44e54323974e2ef45e88b9d135a26bc585892b11ea18d44e584bd177104d61928d7321f60e64ad990d1078e29fc09a8aed28f21d749cf8147124e24b49258805064628dc087813302ca3ba412681c91ff104d65808ba7177a2f445e3812f026a4e7c4939193280e3a543748bb90a9e482a192ca51159e03a49f041b1a4fa06c406a87910aa6294419290fb252e0e4a3c8ca51178645b20d8c1b11c5e38cc3c88bcc836306c45da80d4979b3bb4912857900724c1a5dace41176a2f0e0748ace976b390457441b181aa390452840d5976a06c406a927d17a22f3c5d38d9317ea32ec48a91190f223beca9c8bcd2a1e0f125dac1b101aa49f45fa8791159e03a4668866b1cf91e461e383c3054649ec1cc41b19cb203547178e3324fa2f445da8bcf174e2ef46c98bf5190e1d643d08cbb06b224545e1911921f63bec1c992e50f261e4408d8bcd0d161c542a99233256214a4a9f8bb90ca60a840d884bd051a12748854f5fab363fe272cc0d524fa0c9487d8393159e03a48b6872122ce3964164959297eb1a145fa911895ff440c57ecafd15fe0f5c57d4c89a36e133c8854a9186b229123ecc4b3220509ee2c3877881ab322406a94090b4a4d8c94691030a9609ecaa0911f01ba558c377831d95a20f5c562427ba51a152ca0485a526c6440c2d39119182a081c88c84cf2206426435e86ab2226447430993030c7a2d8424c91cf0bea32cc7a68cd31f6208dc11c815b006e09fc13d80dd1ebe1f6206acc8921820354a9c911881ab50242d293632206169c60a85e5040e028c112822f209a3ec401b82a113320e5440590fb23ba0c7406a82d51e9a2d8465c9657223a3ba45488ff8a18332248608e7d9cfa4462860d4090b4a4d8c881955b182b558c3368c149913309473e8c888fb31f647fc4e7daa720f1a6c9cbcf22b22ef2644cc8922311f863f091e6997719ac5de4c8995d619ac5674bf597ea451465d4bf58cda19ac5fa4c87872a35cc87d42e1a0e2430489982e120212ebe2de85cb0d012eb632d876889672eb45d7441788961a3c259841699071d746c989271835225e6418c870dde322220bc58f1162225c4938417091d080622a91c5040239f223cc5f908f2494a940c0392a11311e3478c46a4f7) (ReplayFast.packedGroup 6 0x30148ee887b11d2069c62588cb07ba19cc16f82dd011e02442c2875b0acd01ce774800900e63ec4017845f0906121488591030bda106c4d083d9040e36bc43e87f1108601c47a68051169e3fe2039d0992232150c004845f213244647d885e7042e3ba401789990d564474406883b102621ec40587f323ba30147168e31095a120488183d9083e105400680731e9a013c4cb904d0db2522c7fc823904fe57140d3829f21f6183c172835d0a1602cc05c889b011a123a039c19903ad00360558009801a04ec00480730102073c7d840819c6638bc0398233001200e4056808922260264049814d0102442c0f6845d16be4bf48d141eda2161abc88e40898bde474a040c0730466002401c80ad01263d34aa2904d0b3238bc719949b010254e4889948d2206072401b8ff90c160c4c4004073801201cc11a85fb00720d82039c00900e6442c01c80892a4636bc0d7c4bf14c50226004807322163ec484c808901971b248894089840e1174208949708b2440a039cfb1213200e43308599095a06bca9180ad209a36bc044809300e63d3488e823f268e1354342948d0822032a0d7c599095a1984103822d209a01cc88e942f09aa3d342088435047e022c065d10327fa2df44d0880b0afa31a48ee88c303da223c324846e80e7526c3589112801338bc719800900e6010c2fd808184660c8a039c08100e6442c00482331c5e38ccaf9801508ba110402285f9133a4c1c202864f253a1a1a040c07322163ba400482331c5e38cc2f781af23a62c4c0ad8f71025a166422e80ad113201142a88431087d01ce7748fb1005e002411982950cc216647178e33095a1354268953916be1044201822700e6444c040868b0c9a4d1ca469103088614ac34d823904de3fe40b686d1291e51b2040cee9005e10442018e331c5e089ca9c8073222608cc04085f7291a447c3c391030aea53b404980ad00823dc42f593850561020620182331c5e38cc8e98683015a2c4caf6800f008201140a480cb287e02041528c2480e708cc7178e330bde4d1c0d7911d1626056c0e58f711ff253c40968051051e111c0394009801217ec021823506c338bc7198323a3a602b2004c00903c242647d885ef06c20c8c20885ef221618cc22793472952029c22c9103079e3bdc37f9175097e259a22cc4bf1341113e88584298d6e4472004cee921323ec401785990012444c2f084d50822066c01788130fde210c3588f4d285e4472004cfb1213217bc0048323840e1162004c433220617b42cc84d5082212b4017866129722df44d0880b102615f46348c0523ba1fbc4618843111e3d34237942f089e4474004834b209a3fe413c8dee8277003409d88ed039e3ec488c859908520d84214910b007255148268211082211941919102885300e4aa2904d0422526c88984d5086a440c21485f291db446484c813b001a23b449f854288cb11944d0493f88762bf2476c93f06c31174885413b82760d84774911903a2444c11780432a8a02b482680930c8a3d3455981c31ff209344dc91030582010c056814d11da0572559c1c315663fe21b0c13b06c20032593cd1b1b450d8684c911906c22bf635e91129243446488986bd21310d8684c91190a8642640218ee90b3210cc881803109aa10441b08f4d10861fa48ee899712410d862cc8ee909aa10442199103006250bc88e836100a216d41a54921924241321b0c1c71ff104ee7749119001a3ec41b0909915fa150c01782170276204c3f7841110863d342cc942f0d56447257ec00d06c2270449f800c9383426488c85438d86442a1b0d1191f620d84108904d012e081c735911d1dd216642a189c122162bf4590c6a522252bf6aa280452206104404b8e6b223a10bc2688afd143634f415484ab162f51a4a714afd84ce098c7a68ff90c822fdc40c49c1882208448268097040e39ac88e802f095a27047a6804f00e21fa460286410d4a3fe40e591129383025c73591a904ce19749b488e68a8716642a184d52215150e04b8e6b0a8526b602295448a874474354911886c33ec4774802f0b32150c885813b06c2204c21987ef222626b420886a5223a50bc4218f4c935b442c49fc59909a90d86881910b0b323ba426a841106c2444c697804f1e9a50bc2f9c6a522390d86697805106c1150e7d8893f220612b4774802f0276204c3f785430be61aec8894543808a3ba499c8ef70822150c038804d009e01447a68ff9039609b4754944a927f3ec42f38ee9005e4e1c58b4429a85e07247a68ff90b62202c0c14227844e10a499094772a4e4ffc5b1463588320f6222ec4bf08b917c63368cb088bb130455e44598d06194c6d7436183963fe2191c1d5086a444c160c6bb2215035616d92c6801b24fc06a800d12e60c8c31a85a506c1003659083c7127e169459090991876035449f863524fa053c7178e33191226b4191845d2ad2291c006854b0e421d3c3a985f10c62467c2bd833908b20b0222ecc89187618d493e814f1c5e38cc57e854b2b961c843a787530be218c422e8f4d27e2126ca0b445d8be2053c7178e3308ba15ec6278767233e413434d818d1212270222ec14f1c6615d422c845b08ba4d9c420911d2a7e1aac88c4afd801a291a4d6c0d5127e18d45988afc801b477c4d6800d155d2c8606a893f0c6a2c9c5988b211662035449f8b270c6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19cc3178009054e072c3f88c090aa2150e35686b92229100e191882109a2135420186730c5e0a8c137826d1d024ffc2a148218c5e0024191881583961922317c67306460a9c317465582ee2902322c7890caa1a6a317c8130c5e0024191864500720054af985ad015a465c0ea809301321924af884d11d021d4c2ca85190e3e195c34d464580123024317832303ba18ec26a96650c8a04ec22385f9089e106c64248138ce60a9419147f3a05a432c1088f9c8fe30a9c201808f2a8a34f458b95ec8c5f18bc3f1c28300111bfe37f8c550f6a316a37fc7bb0f5e315a317c67300120c8c68d87890ec21d7c46a86d9054a135420882a718120054af985f3086a4e4c28585510bb61ae43059047049a200441088bf0c5e1e8c67446d98c8a192430982a50d351afe7f89043049e4422343c3c1245919ce004802b1b4a56b400446498c92441c35c91048c931afc362910c8c8b191488486a7220d191635986bf22290a4e9a98393052518d60318b8888cb3acc2328ee48c1f1e3469594c08c0f3ebc10890488bff018ca25444f889e44022fec5fd21fe108c76e45fd8832106c77045db8bb617847d645518aa244322fcce991dc6084475945f38b5a024c90880ad0bcf0104a194447888e441a2f2d10f208a09547a245b1836205722d5d03f1f4a084487a45678212383a21ac4351fe915467d582112089150e2bb939d0159142e7a3849f9e2a08447924465849e3a8a22cc4591fee3f4412a8f1e88b31164484824f1e911166824825b1e49113e7d382112081111e82182111f5110d67bc82111fa110c63af93b90ef510a662887b30f4e2bca191c3c700120c8c1728008884f0834816441f95761e7455c43d98316178c1ec875287bb2a143ce8a8287b317fc63243c18b2e58c21d1d2e7234d0d863778a82847f08fc792823b1e3d08fe11f8d8e86bb4a040f0434fa44a3092191cda500550c4e48882fc85cb0f1cad642e3a16a1444a3d4227819a089c8e142df8e1256b216ec4f907e101ce04e80728583027413e8b1c856314442554283ac160926a6b8aee848f21048f987530a221892120d4c10f19089e03080cc83db38a470a84e71a6903b68ee959a81230924120823f1e91022675c935c8103091ca7040778c0e18347f9407384f254f2006c0d701d90026006807300ee00240e78ee908be12140e891032226070c2fe85df006256dc7fc90d110ea21ec43e80510c16237a03bc073001a002403b8ee91f62121488185ed006e07548899557044d01de7d88073001202047fc807722160144017845f090a440c2f6841b2b1102067d8802f00e6003400481cb2226089c43d88132c0501de03b807381020034004911900e6444c0448fb1012202247d881c31ff20b0409d904d08be1204881816d049a585c7a640898276413410880891dd207247fc860b027641341088645240a3d3413a80592896127c160408988be090c409887b2b6e440c35d8481221501ce040800d00e63fe488c81d11f6204ec82682110bce07447d890d1011200bca5c88130fde0d3a09dc2690cb2023a040c009223a020409d81ed222504ee00681d10275089e2f0845f090612148859103006e18d209dd11d0276444c040800903db120c357910a82773ec4040911d001a002422f81cb1ff204eca788483090a442c88180890bda00dc028841b2bba538209dc081027600247178e330ca6476c38e88e482770204119800c8103447400680812232075459040cb806e1f8a040d11d2232003404081d1164102067748fb101963fe488e911901020844826802f0bce081c09d87e31e9904ee0068e331c5e04ea0ccc097028504ee1338a1b2bca0aa462783c28197446488e80731641020688c80810be6444a048c1cf1dd1023e11293ac810300340e89119001a0204044c1d51dd102067d885e7223a003404081cb1ff253c4028860d137e06aa040c5e7001a38bc719822500e63fe4a5c880b180a43441478641071e08e47a690fb1436313caf2407383960036040910b001a444c3649098801b0224040910b2132032c7d880730122193404080090c2600341038daf146a2d6c23e88e5031e1d8c34c8787231a12948bc83d110810036004800d00e60244047904d213207347fc823b090a440c0c1880b101a16c441d8f4d1a5a0a241d1829e811f01cc0048e2f1c6611f4472822d189e023a048c081221610a484c408983a60032040c07700e7248400681d31382446484c800d0012117c240910315fa3ec401b91192132085c7168e310c4e07347fc899913422744405852f180a4774355911d00e6413411d8c4b1776001c04090d080e712b40368e2d1c62025c5eb8f4d048a014cae28bbb034e183c213888311560b9417190fb0d4242f2006d09900123ba4039800d00ee442c22f84852206106c0658031038e43447fc805100e21fa43f58c0510ee0f642d585e90506447c16c82c7217901de2418008801b446484c800d040e2dcc04b86ab223a1964a4586d9040609fc7fc90fb271e434491483a305b62a22006d1192132150c88c80731dd24264004800d15fa426488c86ab223a12048818031038e43447fc805101124134322823b011e02447a68997298616c441387e9180601da048c28914b1023e84c83a30782297a044c0970cb2522c101827f12e60e8c52f40818c8a17944058813102a) (q (ReplayFast.packedGroup 6 0x544c2ff41418bfa116204fc04304690176066809f03920b94066809f00ba19cc0e684f1038a176c1ae96550381027e04f81410505027e1358db7019a07840e581410ce609041ee802b054e1a1404f85e509061922135c0cd0ce609ac12041e182820f1c015414184de166c33980cd0482188430781e1054e0ccc13581410c924412199c475262223f423f862f066511d698684d509a619d423a9235095519ce33e84038ce6100a33ec2a507b519ce2cd860f819a072c1e3409f831a194c0e58eff1436027c307464982821ab4884460fac3a178c8f986810c1e1d4a322c031186918be0c6864d0c3e32cc68785d68c43071c9484619829615ea066c0cd07b70f1c2cd40cd819a0904326861904ea1a6c2e485c71a1e32cc13783db054e318438486808c330f6c1378241019a1864659864d054e1a0434d85c911fa343c3848c6087b709041ed8619854a166a307c78119a511668828edf084243f2145c149180d091e1e883d322b9033622c828b0482033421a80cd048252dc6db84590ca6063cad6802b2c3a091a2cdd5b1156a1eac57644a380324f0a123c2470bc5116622c80cd048218dc1e141ff86f60e040ff4459ab5a09042f780cd0c621162232c097248d11660158653031e1bec66a4435854a37ba145c43508c90336066828b039e0f1c251428b8b36077c2cd860f019a0904aa684a305160a942f1930d07ba0b2ca89845928660342149c2930f521922307c28b2522166e25180cd03a20f1a251c4a3005508d611a8093262d128e14592910b3618841458241019a1bec31880430945166e015828b019a074494844a3831608d404980ad090636b48bb4465a12a1ab484844358d6a1b1c887428b85160b921dcd42b16c90a2e12080cd0462010c1458093015a120cad682a509450a2e22c95ad054a2f52137c6730c5d033613780cd078d09be21a828b04de033430781d703b2526c35f83b92c0d10d601580cd048219f42418c0917e61acc3659094851700ac12080cd2b5a188404984350cf619dc14581d703b2186401c949b0c7618c46d680870aa619140c88cd70b1258d41c94435815a00e40eb429395e61ed432440cd819a0a4c1538241086a166c2f986ff09060904149859b0c620a9c2f9847d01261a0cb0e82a70d02193c31d81d507862c7404d84a122fe03442cb85b70e961afc2328df9026649aa341cdad0df645dc01192d90a22148c94a459b854e128c24185f289472f542cd86be886b033422c843485270f6c12040cd854a56b414982a10482024c066848309a21354af880ad093a18ec0228e8c82831b14359910e819b0a4c04982a52b5a09c4150824102821a0c3e0847d03ba4c3402c84a301991f06056803903b91a0ead68683005505066d6809305420a94ad6802b0df609c412081d50c621a0c3e09177003a033496c85110a4a050461247c1805656b434180ad008204e461246838fc645a2199ce810d0615d4199429385421f04152802b0fe230944009233297a0a4c28c851f2b5e4c82400c1d524491fc63e082a50fe200aa37dc6fb24291fc68d387e38e1249c23e0c2a52b591a0e34186511d011bfe0ee930d2a264af236cc7b50f522bca353c7bb2b4919ce3d487bb15e11926576879d15d5191642089008b37166c317d42915d1022605280888c4308fc146826e8c330164680823f04dd183e7ee901b049e4252137c26f0f821eac62c4229845234f2048c0911e65176e30c862113860a1c1ae450b919e0deca3a44f1a466270c0e0444f8b6e290221aca7f0f522a121ecc05b123108fe11f967080bf017c1e043238a8a153c1d6426f98621ea4617424989a6546426a42418646002412081d10492073c2f182cb0e1248945bb868684930024141860f048300241918249048204ec21a42418646002412080ab049209bc60480a508be13c40e483d90bf2205428581cb0902013c2a8844f00621084a5995b689e300241918249086b072c278426f8552072c13784f087b3595c91388728493090405280ab00120c8c4098249027634f48c7862f029e3bcc71086a71c490926191824101560024604843507b209240ea85510c92176c30586b90902585c7d690471e8e113c40080371b01092600482410156092460485f90fe604cc912868687b319cc1e183d9001209040558c090646204c27887f303aa17e412480a50266191458e917f0d0f569c5b3879d16d1191622c8a7f0f6a2a0a278c54309e118be71186a71c4d185666f8df889e34434353910e87b31f8c124c78d0e120c8c12080ab102600246048b27086a1e243b08673049215442ed860b0db21ab435c84811f5a411c88a844f2a6a00dc2858d811001092619182410156204c3c487610ad615c45938d2b0f1a19cc00480a5015207549dc84f10db218bc1ec9179161a34e49b586150d0e1454124815c87b31d841ec462f88b22f52278c6130c890f662618633010a008c44942498c2e13c4912855484830c8c12481c306460924317822f008607440c595a12be616b405691970126026412087f109a23a042ca86ff2be20f6237fc009191e1bfcaae86b9208e09347a347f18c920022317c249064600240e882a5080756b42f187090055092600483230c5e19cc41084d508061fc409d861f0c8a0a9c0e58c090b5a15443f981c10e6a595412447f188060c8c41084d109aa) (ReplayFast.packedGroup 6 0x12fc77e4899800a2f5c400470d800a270c52a400597b21e7c40089c313c613e4b1a8899137e14e40538bc701561c6c2c080dd179e0dac5859447124e464c22e84ad000a3474aad82a7033e017c89b92f92bce563c38649bf86fe347244ccbc701561d643cf858111321c6c06e8a27176626fa4f1c4f917c614e438d879f0b02037426c89e3148a0daca2384bf16ad278e49e8939022214e43ac871b0f3e16042c580ab1496278c5b48a4f06fa3a44a1388c1149a0aec77d88ab014e030499e4be3944624e449e8f0097b32f8c29c8bd9015616044c8829315aa2d14a36866b1556230c3ad8e930ee61ba41538991168a2f1c4009635077e0f1c0cf805f24b61714af34be390022f64b1a8a3c97b3270c52b4bcf8e362a7c53984bf0d220dd477e49bf937e2f8a5aacb551d9d2ece06e852d01561c6c4f18e45144e22641ba890293c72ee49fc8a4a938705dc4008bd70f6a200427c858113861dbc06e852d0156278c5e7871b0eb22eca4f1c99113c64fdc4b549c3ab7e05dc40089c317af28ec4c289891e01270e40089c301562f5a4e1c79f13862f3a5ebc4f901ba14b42be815f11fa2f3c38d875906ee2ece481947108ba029cb3980f500f62eca5e7ca3d131a3c02509c10914252f360cf891897932fac5f44bc7854651ba5dec0ab1461273e6b094ee90030a9c445478f95e22b443c78ada8fc33bec400446187024b2a102c7e104090be60cf8f5705f211823a4c6bb212118c637789de894701f4a9541d780f259d202fc63b0c621d243a2874313a20b4c167925b2b1e17444e781d709464c1457e805e97732ee45208375164d0dce54c8a5706e62a125d4c2d301c20b3a5c9cba917264ebc5e9470d8a9e1c325c8d41f177a2bc25a8cb510d4e0dac6134b5396a60dd41bb8b9096a72d4c5e84bc38f3a32625dfc399077d2ef63ce8aee97730ddc5934bb78cd61c6c6614bb595a2426c5404bad8e2e1bbc9e392e497331e8c64c4b6d913228f45188a2b16da28e25b7ca3d11322dbc5184b8b8f46118a5becaab154e2df454f4b8996ea2ba25c3c4bf16dd2df63d180e896eb09bc5e18a5096df15fca234b5581fe1d545aa4b6d8afe307a59eca3b167a2baa5b4d46d14952d963d78a9696c702ac5464b5b967a28ea5abc0ab14952d563f39196969f51b454f46a786ea2d421dcc6a7077110162028409099d2d2e2c98da11b652c065b28b0101d22d525a2c0a7240e149428d851524120dfcab480a307812cf60bb8a54966305dc5214b2794e20de4521479b8e2e1d643cd86ef29b22222590ca4301d22a32192c32514ad2c76374882291fb329c47e4b1794364ecc2554b0d9bde121a582c6e90ee237f43a8419d856a0dec914819d226d2bf601e803b05a52ace0c8818b226d2a468fe90d08de7215418446678de6199a51ac6912c3528062e385cd0d3636b24e9c35101ce45924e8c191250d270e4c8879f1311270635290a68ba706442e0818b0ba61c4c167470d8e3e1c323ddc7a90f7632724dfc37506ce2d1241dcac121a120865788815954e2c2c54a450f8a1e20ea2edc815104111d63d185da88af183c23a420188ae08024d0c03f23a91f7e29787de933b1eec950499986c64792123c7ab23d10476123811c921f1ea44874649860a192230cc4e30c31265e092957092e71e8c5ba463584f218d21d8c18f076124fe2ca915e924314648be4919a4863442422c8451a2d128625084a69213147c63249018f3a3372476c0a523a523a63ce8a00888b111470743e387c64e52373c6e717621d4205ec0c9010a02f241bc7b51f3512563d48c9e80bb1e6402e40eb83ca03aa1aac25f106e1252075c75d06aa0a5c348939f124e24ac925883501d6097c0a2938091bf2eb42bd48d5a05e04cc75a48cf967a1bbc5a048cb82f228fa45fc6950a0252ba367c66d05321b3a443ca3b02f62ae2441ca8301922b7243ec70b2741087e336821e90f73d8c84f84e7216121063da884090eb31a4a478ba290e71bf4391484389b2161445848418b024f9c25c8d56907714340a195c123651b5e3d780e884f71e7413d441f8dae107a40ac7bd10292086656879d195520563d787a3195d204e4098b6b0f3a2db236bc7ab0f6e2bca0f4c6d703d1204e3d787a316dd203e08480dc8df71bec5b548018f261e543ac875d0e36319a3f8c0ad260e024c28d91a6803b007400f964e803b593c251800f003a01641d147e38a76499a3e0c14719051dde0998cfe8ea7161406e474b94ea490454446ff8b1e307237dcb0501d22d5a365c0dd0d8f039c72846c582663c1235fd2e722d11ace2dd94528d072e1c55b439f97b21de20f4c39f03d231aa33ecabb08eb11d4523439f93a60e7a339c53b233516362c69450873f0e7c5cc46498e324ad2317c6ef01b9188e95180dc8c430374278c4f12375183e1b28a908bff298cb3b8a3e84f719ac13d45e5945205d4521444b8896160c23745db86b24622278cd6509021a2223fc17514ad11d61b88a9a88b3163c38d931d17b5100e2c2880e87b745a428a85a286bb16143bb433394720b960ba8a5284d7221c5114241897e2aba004c05d001108d637a830883c329fc53b84b9231a29ea066c0cd21e1017602e8402819b4424129904280bb01741ed80cd04da018c0f095cf242107861ed82a7019a0174120826d00c621cc0e0862316be))) (q (ReplayFast.packedGroup 6 0x1ee9f7807b2b7e02ac0af8b890a6e05dc82f876f02be2dbca3c408d81562b5203dc15f00f64fbc5498a71153214dc3488b270f2a24b44648d5d16c501ee0af807b01562dd203dc177011a34740af8bb90a6e044c00288fd27de028c2c8966d0732053c05587631b9604942bf84bf1aba240c77e88c10aca157c34586910d1e1ffc4558165144e29ec1fa80af1d7212a403d8248824b03f4518408d82ee28f468e80fd2cd900160928e8917220234002922714aa02340928e890b320be4577408d824a3a245c880ab000a489c0928e892aa6495c04680a7023e23f4051859914a624e402a8a4b0052161c3358d1d054e067c0db835113fa533c4ef94970dde359406e408d854e04941df835101560014915808d021e029c92b95531d121664913805516fa051c09a8a8115a22ed473f86910cd636844958ac511ea12f43668627141904d60a3810f0b3203a429f871725ca24a449688b5100a059409a8da1157a18b44e38ad7083a0372046c125000a495c7448599244e02ac04641d98d3e3cea092c005244e076452a81d9000a489c09282ef0f3a2f42177c7b5024b0764002922714a20014aa982ef100207640558539000a489c5208a5716d2230477d939f024a2912177c1d9100200149138be283b30a4c17781d915d515860a7833a87df029c9dd41d9800a554c17785d3154a1584576810f000a0764574872114fe02ac567858706e2051c3ac8591273e19ac4018927125624b456c8e9311ea20148ac877302ca02bc27c80dd108611241f78609895a12f497e8c848ba70bbc0ec812515d1158617781d90e1a2ba2092c00506f6573409242ef900205dc17743efa9da1a2c58285112c3d0496002811f244e0decb1791cd2a8e23f409242ef89f20374296800505de554c6ce8a27147a28ac9cf892d119251b45de42ef800a0bbc08f837b189258bc8e68937024b04940538560864b3d5449642ef99ae24ca0ecc7291001017e51e898d2c4900160028e8900be2a5402f81d9029205740738a97153239445fd41d9800a017c74481d916ca2a520ecc00500be3a2454a805f152e001402f82ef0b320fbc05581d90ba616640ec924319ee069415183bf06a20c921f7c00500be0fba2e9c0e71ca2203a1f7c59911e62c82192cbc901b90bbe02f8005064a275c1778b34864b001402f8e89064a1e643d7927d16650c96002805f1d120c944ea8b3305df029c07e82ee864b001402f85990156076419280a707de037472880e705de228c4d342efa9560464177432595f203a459741d9973e03a4639405f800a3a245c8800503b23a24577800500be02ac5e380a703b20c9409480a3130a26245418ad315e60e8c9cc8375015e2aa44ee8b2915ba189c6d08a0c864b28ec4c28989235907660028e8917220014051805f014e07641928129003a174c5e38e8912fe260c1d182a711390c962e980ab1d123684192923915e22b4456d871b12e9174e0a4815d01ce1c6418293d317f50766002805f178e3a240ec86090ba628e2304cda10c1228e20ecc00500be1c640ec45d382923a242a6927d122620820ecc14902ba2f1c05585930cce07644d985d3106e208493e4837944e28c451786910cd618b425e8900904305247449293235a0ef466741d9815639141bf946903b224dcae946679b4202142e9860914622dec5194609914e4d4a2e9ca3d131a46b2192cda1010a169405581d92731017e0028e8900be0c94a0f8aee864b017c0028e890b322bbc52a82f981d202ac56942ef82ba49648cb41d98b82062c0c785cf2ad219fc1de823680bf0014744859900be02ac0ec808d1722166474480550eb20bbc5298ad1154e20842c3866b124e223c74987730dd2494406e87c115b636846b68ac485df0c140d282a3077e0d449ad8be91252284c06e41d981560014744859907de49f43a9879900aa1d640ec82a3077e0d449ad89271d260bbc17c866b0ee50be606e8e890dde174c07e898310dd0bbe1a880dd15a2459407382f883b3017c0d2c2a7177d0236409826a80bf001474485992b7e02ac9218b9101ce01545dc924504d64d6c4938e932326223c3ac871b1d12017c2c3866b13ea1dcc374808d01ba1bbc74a8adb1b422b12046c5410d12475c25693ec80bf4d6c49487fd116a3a245688a4b060a39dc6718f5080ab0c945784005800a2a4c0028a9700aa001440080ab178e1ed454c8a71151a1d643489635145214e4a3688c1118e3bec47a8793106e0d44b1e4055800a2a4c0028801166228a44a8894d1e0100160028aeb00aa001444c89e3178e26fc5a88d1d0b6e1c6c40084f90ea60444094829301ba450429982a72ab6249c494819f2326213402f91371cce076202ac80109f2226400281a513c602ac3a987590e36163c11c811112ee25ec5288293159e0374924866b09b214cc493892b125a4dd474988f5100a0fd433387730dda56fc55281470f8257849398ad9015e01540468449089a1e5ca7680b5095a1a2c3fa86cd0c1223420d2c00514a22004002889915da2d4c05584f90ea61d6438d811114fe0a4c56780dd1cfe19ac29989271252464c749884d054e067c3b991370dd20aac16982ef01ce069474a81d90c762b0a4f1c00515d9226640080050e1b28dc4be89791e0100163868bc70156226429c800515e61c6c541829315a60dd434889c38afe) (q (ReplayFast.packedGroup 6 0x67453081af279202fa0d7c1af067e28920d7c0bf244e28fa05fc0bf029e07bc0d781771dda28920d7ca3f017e06bc536848b91f6199a0d7ca5b0e3630240d788c11df64c4c93a8a590d1647fc3478a64835f02fc0f7848b02ee06bc05480a512822514a118a3e835f07bc60481af18d1122e05f924514490ffe3ae871b07fd100e4028113028e059424588ac87ff044c0a384fd0f2d02fe52d8a5d0e3606740f7852d0afa3024585836b125a511c40284bf097225044a28a6314ca29848c680af2bc202fc51f419d87fe067452d81ef0afa302490e88c11df62c2c52e43ff833a07bc2be8c09243a230477d8895029e0ffc2018a590aca49245878a3f283229922b2c19d14b5100e604914114b50ffe0ce81ef0afa302490e88c711ea230c8c988c11df613042968a6d14ce490c07384ed0dd2460433083ff06fa29648a086912b2a2f921ffc14f14da1ba48c08763067631b46f7419d87fe07bc296857d181248740ce88c287ff07bc2be8c09243a23041ff837314b10ffe77d8c09273e297219fc17703df07bc534833f14be0ffc744852f0a7614f406e85d3162907be201835103de29a419f8a5f1d1230244a08945255a17fa0f7ca69067e297c1ff8e8903de29bc53587170eb215944e38905116a3bec35194ad2ace2992201cc09080629a42b283ff03de29bc3168bac880729a419f8a5f1d1229aa19fc33f14d6100c53488bd1449100e0ba8a69067e1b3420195fb0f2a1c345128a69095a07bc0a4815d01ce0ffc5378759181247245ef93cd14b6037477a8c5f124e29948c992af0dd51e562d1870d8a9629aa201c6cd080605740a495fa88071b34afd8a6f0e1a296453481490082039c1ff833f073607bc3b5859318122504512853d14d62514084854b01ba168c15484030d220a6c37490951b8e343c659865712122f8437387688f1f50f405e840e8e1b29a402080e714de042407b80dd07fe07bc3ac92411812296c4a089451dea02f449383a323260294375ce9514c51b36534833f117a48fc5c0433f867e0c1c36686eb17da05d40a78a690aca07bc6048b8517be05745cb8be68dd71b3419f8a690aca07bc0ba91bf170a247c0a488a92a0e0572366c33f060e29a40f7856506b60e845f4433f94d207bc19f86cd248a53944ca814f0aca07bc57a815d13a645ba366c729073629a40f7876b2a062c6219fca6903de1ca41cd876b2a0629a40f78b1916120d641a1833e8d4f02a4044466786fe45bca19419da3260672304c58129e90cfe0f7924f0ac907ee0fd833e8acb159406e45d381fe0ffc2af841119ed15961ff841109e1157e34484811c85107614a841d089d147610c820d208a412c399902c8a032dcc105821920e512a6b1384a91f96084c7c644a9841e086c839446b82f224e222ec45d214642a435490aa88bb117435d86af215d11764e090a4889f352435b86c32299107635886c9228d06e60dc834887bf084c7894373870231b2192c2990d2207949cf836f0a010be66a1886104262dda177cd3d1b550a9e04e8a1b231e15ea134c26904ce36da069c3f701a50a8e2358e94834b11745d340058dd6001209ad63b0b4a133a092cb991929046e5dc837280bf485492d400580be348c002408da8f2295c9cf892d11920494525407b89860f7a02fc05f000a023403d82a3178e11cc528407b80f6023408d800480f7001402f808d034a01ec05382ef0156489c05181350e2e25f44bc8a7f15262b3c1d186a7015e506c6508ad8834b0234002813515d9023602f808d0546554c5e395bf077e02ac5218a5314ae29141a88a4b0e3214dc5c3408d800a028c04681a5244e02aca1980a705de0a9c4bf8983150220545538ad107461a44496875d097e23243c78c69018a042c06e42a780be0a9c2278d1c854f023438b8537000a0694177859901560524a199227014603f45b68d1d054e0d449df892d119235745a78967151a25ac59493cf033e189c4fe42ef91f62d120d2c08d00be294c52085370e2e0694522939f125a23246ae8b56834b017c52080050d2202ac0d28a4b1772270a046c0a300be295c4c6899115e22a14055853715aa029ca3683a3118202bc44a91fb19422b7a03dc005026a294202fc00502be017c3e283c3078e0a8c03d8351104a164406e84d90156299c1cc95b5011a0bbc53f8acf154a28dc2c18147273e1d743e0810f124e24ac49688b115b223d4402844902ca02bc30489ca85df14b40bb8a2702be05dca3c8a31064a4e7a046c00500be1f141e382a30786057c53383992b6a209428e407b944256cc1cc405f80be001403d81a52aa62a045788aa7273e24b4464808d023704d4574408d82ee28e492f80dd015614b46ae8ad080bf057c02f8005026a02ac5c4405f800a01ec0d2955300be05dc2cc8a2701562db202fc05f000a01ec0d2955324be03742be87170a6e023453994e9097e02ac53c408d8afa1c5c29b859906f21a4477e84c1279202ac642405f80f6554c051815f11fa05dc174811b24be03742be805f1592487446188c523264a64503808c80bf017c92641a586f6053c63a922a80f7001403d81358f8e556a03dc07b15e22ba44bf898302ee28e409a95bf102a02ac4968ad1119212fca5a8c69158a2d5406e4135952a2bc40bb8a3902be2a048a0892d11920694055952515a2049606e852d1ab9) (ReplayFast.packedGroup 6 0x5c2eb4029802e00a235fc88f1ad919fe2fe8ede8c6316143184667858a0cd22ffc20b29910ede85483b7210917062e09348824b1eec09245d58baa3f0410790668bab086c1098f848ba700146cf45d1a302222a177c00505de02fa2e6c327077d05a611b800502d202fa2e3d597156916fe28c851f23d5130e05280a9098516a66e692a91a6115962f68037083250e4b0144c3802e1afa24ac4c30f6a12522a3cb3f16cd130e5e18c9688f319b423c42e78c160b9a25dc66f0cda31c2248cd591ab615ea23cc66f17810f960f28bd487a751f41e984b9159d0f4ea3e8aca85634a34158813487a31c841c840ab815602fa1e7c1e5068241321a9ccd30b4508de11b8dab017d0a067dd8fbd0f063efa134c66d299905a61de84a882331d8c9b340a3814602fa056c017031e4ef2042cfc52225009e02e90fa804b001405f8fa31522083c81e401f802e3bb407e9673029a052c67c4017803e005c6b3897c803f007c00b83cf1a1a16642ff401fa9f6005e01280170f6e0d4a00bc017004e05a200bc085015a046493e8017003e537c04385bf0b8e11e431e85d1004e1c4c1e791571e1644fc210896482d3262423c862f130504660138025073611e43e64025804e00944f88005023202b401385cd0b7e1a0450b4119804a009c33389f0804b009405680050b9a16fc0138681142e57ca012c02508f227344f74025804a046433389e8823302b401380850b9a16fc50b84c50d020014685402588be05a40128667023100962df80270b9a19fc0568085079e005c1e9802522c2131c8c186f11b5a09d414081d32a2105a62df802708be173433f80ad0ba211e43898085079e199c08c866b22c21bc461d81d52161046623c89ef13d60f944f340ad804e02b40b489f108f227bc4f586ef023227a46e485d10b7e1c4c2e6867f0faa480a0b4c479015a009c3ea85bf0232173433f83531b921744389816922b619ac4b5416984d211e405680270faa16fc08c85cd0cfe0d4c0b4894b1b92124433583d0892311e43178a0487a344641a184bb12ad09a623c80ad004e1f542df81190b9a19fc1a98dc9017e26ec1a3911882d308e42e685c70d36009c4c48479004e02b46e4897d04d205a43ea85bf0232173433f85d10e26037429b8dad095a16744608efb0dde456c33587cf141105a623c8982823317342df802702d20462134c0270afa1604508411988f202b401387d51b9202142e385bf023202ac60b80bf098618f413483d1143a54044f74269817e16a48a890ad22260aa4109826920d9046623c80ad004e1f546e485d10b7e1c4c8ad80ab017e16a485b82a904d241dc109911e815b00140138353023202fc23c8017004a1f2c05685cd0b7e009c34085d108f21c4c04283cf0b8e007c60b84c30c7a19b48ad913d22a20f4450789fb09ce10847bb8f0901fa4c121e8c0270c5a27da1dbc73321610d4e0138988823311e40138119076e0d4c50e43b788f21ec450f4119804e11e41a98a14804f009c4af83b7023215942cc8479010a260c074896b098a05d4b1b8936876f174c49e4119804e257c2e98546804f23ec2e9866711fa0f4450b8c17095a007c0138025002e00141db8565017e0a94280847918da0d4424885d30aca11e44d889ab135226dc4d7857d02310f4604283d30ba6199c47e83d10906500c63645d391f6057c2b284791306264406e89570e2e1bac9688929116a1754333895f247e24dc0bd94dd12fa174c6bf45d588f2260c4c888fb12ae057c37592d1125222d429895d50eae17544b2919b247e24dc18394110d991bae1ac836b0d9b26944af46a789520b2c3c645d5810a17342e395831ef61a6a2e9c085002e0f4c01385d5098e174c8c14667802e009433345658aca171c2ea85d10b7e173466a80850f321a9c5d08479140a1ef44f446a7810a005c01280050b4e13140564565802e009422f856512be199e00280ac8acb11e43de898289fb13f41d783b5219513f684983ab210911e627e89370cce152c2b280850b2a1a9c0a4928d104a2fc44d992af0b461e642568559129611e44af8991131225447cb8bb712d51a9e2b28c2912bd199e2b284fd0f7e257a2e9c0bd1401159674484fd0bfe159467980850b2a27e22b2c00519e6174caf983cf07a617342df8681090e12b414a8e89017e0a942b2946912961e649e680dd132225f44c4869110e9174e6798e8909fa17342e885d30ed257542ffcd331279174e2e9837f077d174e47e837d077d159615288fc89fb02142ca8cf10ba2009c27e9245058513f692280850aca02ac2e685bf09fa1a0460b84ad079e34342a992af002e165467889b302b604e484e891903a6073ca5e87990fa20efc1a8897d01ba26444c489510a5a15f453e45a9853a257a280c50116e640a410990b28acb02142ca8cf1002e009405680fd1799151e619897c89fb03f438482d088f3252c61d8005053202fa19fc4830b510b9e0b191bc817f02fc53741ef8fce1a9a0c4c18503120b9a0d7c1090a8e3434b39936f079e04f4571938a82071c1ca5381490b2e13748c0876308f102fe05f80dd03de040c0bb94fb147d040e0818a24823314dc6a24103817e037468683cf01fe151c4a08103244a057408c8925232d067692783ab17d102fe05f923f033902fe05f8a5f119607ba0cec1ef017e297c0bd8a24817f)))) (q (q (ReplayFast.packedGroup 6 0xbba201c3690b161c6c58594e9080624b227fc7ad09fd2d3e5a2856096933a549778d6c968b0574020899096831c6c6294b3f8e6643ca508c94912aa24ec4a7926912dd1efe2dd87be889f2744227479da68228422add5cd0ab507ee0c781fa8c131e7c30445f38be60012339c7a30ce507be3ce81ee8a4303f429044af895e347a3cdc5850f3508061008004961306345844901831e24020ffc1ff0009142e28580049677064437085d681d71eac075455d8f461572041c5490105231628f88c4966b037451883d7145d2cce3ca878886c70d941b18a4081632b6c52980b115012cc69c580dc965f2aec33e8bc896570004595820b04263762595cdc7041a3882129c25904a63a7a593d1cb03512c8674282131d052c660358028962f1c0c3d84b159fda439c0b690dc8fe73b641098eb0870f1fcc1c38f7d043640da1c3c20f04263e7a10bc3872399085610a8d471abe08646a84215842e085410d8dd8842f388410b8dc6842333ec0008e2104223542587cd871b1a1dc46bb46f98ae215bc58286f91c391c0e08280f70051042e08587028c8f03dc08280ac83e3191c04581f09613024c0318028960b398472f857a95f337546eb857a9203184c4804af58ec6562a571c70905a52b5e84186a5210d2b2e83e86a520f12a46372876894fb037455683d7155d29be21084191dad29b654d8abb06de29d244ac0fb0e264e6c44a4a6ba10e40641278fda94d302f41d144bf897e2ad2532cab509722ac241cc4211072079458f4a63815e0c92530c4b12b0d0ffe38d8113124e0ffc49449178f5212e471c8c4c820f041c26e810b074601941e04527817a0f421fdc3fb01b90f4629383d122d1205e2c08717102e0e9448b4a5f8ec6158252ec5fb0d0124fe2fd87da88bb05541c59424889f1434270893e883b117420e86bd089d1efe2e184550f7d296e02e8e2e94b337e41058dc2947f120c2d3470b9c2e1c2c16741f7a39a07dc4004a259f264aba510c929109a252a24ec4e32bd612741e04a1f814628761d18a1b81ee02f250bc37f098528563849180942750cc09191a701f2041c04991ab00ca00a2508cb4309f21f4a1ffc8af07ea0ffa4fbc14925264d4ca19839101861c4a38ec2ab13ed081e103871c924b081c4924a0f840e49b20ccc207033102fe5a480be8fe3081c3f847db840e1f6a2e0c2070b81040e1038102854f081c15343ef87de02fa506d427017d28261038b16800b001405f4a07840e4cba287c2070a1d119e1038466940b081c61045ad840e16b20ffc20703fd119610384648a17081c28545f3840e17ca100c207040128061038bae93fb081c60543b1876202fa4fdd495017d055e0ab80be93f3081c8aa49f7994602fa4f8c2071b4527be1038d9a93d7081c5af49e9840e35024f3c207276d278e10391da93bf081c69e49d7840e59aa431c20710c5177610385dc93ab081c59548e7840e239a4e9c20717c1273610393469397081ca7c49c3840e43624e0c207182523de47b80be937f081caed49bb840e57024dbc2071435005610380149367081c97b49b1840e4f724d7d547017d26ae64580be93534b3c05f49a7840e3bca4d2c2072a4d26561038d8a9323081ca9145898b1202fa401c803017d2626103948a9307081ca3b497d840e4c02470c20711c125d610391c492d7081c8c746778cee02fa118c231017d08be11780be846708cc05f422d845a02fa053c0a7017d088e11180be844b089405f41f583ea02fa0fcc1f9017d067e0cf80be83fb081c0fe42a9840e0aa2342c2070d09080e10382028cf719ec05f4681840e1a020a1c20702850a8615080be83e707cc05f41f783ee02fa4b2c0fd015214860ae85790a9a59cc290813c92bf001405f943329f2368c24186a68e3b1c74990495780720104771812d1edd254640a943292970d7ca1d4089815202222afd23b1a1a03fc47d855f21bd25169128579007214824a0c14f24861d8c19d94251bde0b248c0493f8f8222a43a84209800224fc10582091aa124fe6e3820f1a8d24f65a0834516d524de668834519292496020815b23d64c1a490d0cb0e664432488c921122242a2490c20b0432419a1dbc3b71242084c84b91f120fd248681390190e66408248fc2131d5d244e8979053042643ca488c21320410f961099024824b0f9409240ed980a03b2484c05d2231240632c85d68ab71c8440082fe83df07bc1b7939f0ab653da0f7cf4f242d005e00b81ee91fb005ca2641fb802e07ea47dc01716a90fbe00b83ee8183005c06048dd802e2cea468c01728d51b9e00b86e68863005c2184089802e0222189c01706250f0600b83c08747005c1d148cb802e462a041c0170105231e00b8c928763005c1d84157802e055a462c017124122f600b893e837b005c0de48b1802e3282449c017112522a600b91f2914f005c67c48a3802e329244ec017121105ce00b81728f0b005c3c24899802e4e8a44ac017258121d600b939890df005c9734837802e591a290c0170a410fa600b83e89043005cab640e5802e039240ac0172ba5042e00b810a900b005c9e74803802e4702400c01712211dee00b877a8f83005c5d847bf802e4c6a3ddc01723391ed600b93928f63005c9ae4795802e4a72389c0171d711c3600b88dc8e0f005c8cb46f1802e467a375c01723411b3600b91768baf) (q (ReplayFast.packedGroup 6 0x12140218483026617ec22f81c3039e062c15283bd000a0e6c15682f7061e1ca439982b706cf1e0c16587d7138227e447688fd09ee1c1cae4872a85ef214c42b88770fde56dc39b9000856f404c357900a855b01240f1848303a2073c2428441008617ec0e1822903160ef4002864d127e17743e287c70efe0ab42b082b7244a4f8458187330ede3ffa11ac0510736035606a82db04690ade17b82b705722084386901512850ab60c584c283c7078caa6877f0f8e1f143c183bd055a073c0e8818b000a010c4a88049244a4f842b383671bf222da2b3c0431c3a22da1b3c7331c5222da173d0f9167e430a156c1e3000a17ecb0786512a9a1dfc3e389cd077a0ab40218049140e22dc5a98e811c6d0ab60f1954d0efe08a41568001000a010c02488b6855b078caa687c7039e08a40c583bd062a254452f922528f1078e0e181cf03a208a40c582a5077a00140f182f90596011c1738367042623541568fcf102a281c4718f22855b00141cd81331d823aec74f8733140e0b6c1858e8310a23014156436786ce430c0998eda86cf011c0c583671fce4324768902d049626e42b390c486cf04cc7518eb3049620545038e8502c619bc5c642e78df60014173836702663c1a37dd0d502663bc21b3c00507360b9c09983671d7a092c75642e79fda40dc8738a0705ce3cfa1b3c1331e063ab439982db0c162c9a170c2e10009078e0f1818b000a0684170c5ad0f61078e0e183bd16ae08a41de8667077a0014023818b03c6281c3dd41e3877a08a400282a503860b1416581e3039e1e641b387c70f924894928925d0df6533446782e086cf001411483bd03c6073c3cc922516021f145ac41e38386073c114818b054a0ef43cc80050b32078c3e2804314be25442d68a0715fe1c1c04c815d05961e2c3ab8761058a0bdc1b388310d361a7c30e84a5244a11c425693e110be28f49f78b1090632d4c74090512256084c8784367a8161dbc5558b9f06ce2e520f1c3bd000a010c0f18a07081d078e11483bd137a16640e783bd052a0014912925d16b651e40f1883127cd2d6692e9560845308a4ad04b57858a0bda471c25711c508a615283bd04512d5666988c50ea108a61149493029e531a5a9c4ad07a646140d24b4f949a12e452840c78816031c2524b198f060b4a110c0fd2565078e0c98005043a08840f1834528f226f63339242934b26fc2bd49838a36145c2718b188e57144428a806a8b570404aa2449f934a16aa1efcf1b093e086c1ef46e387a6111e22386e30426086c7c146e3a0c6083c7dd45f19d2e084c74e43df87be3c6a287c005026a294c65f8b5302c63c6a21ac16314a1080e3c1877f14be0b3cac7892483fb10d409a813b251e029447987c70e5200142c981fd054a277c0478143248616ec2e586b325d21ee433681db1cc61ccc73c41fd826a02944798729000a164c152813b011e050c3598e071c121a9470241358e5200140fe81350f8e1a141c38991008a010472192430a1d04d610181fd000a0f0c94685a50b4e04d428884cf0be20e1a101c203078d17c6002842f0ba609fc13e95ec84071ca400287c70d0a08dc4c88097008a01047219243040616ec0028685046e26440208e0a83fb00140fe8473077e1a1411b8b45085e053c0a5815b07025002287d549141d11e620794330082281a0fec2a50a1e00143e38685077a17c40fe8da10d3e16b4a25840f085e154423c8f1b16a6058c31c825d148118e68379115041e3f1a23cc69f0cde19b435284791982310461f89bc885f277c0a78b4483fb17c4002850f0f8e0ef43cc86390c66164c4c1842f168a15cc0fe442f8c6618e44c185490b4610bc2568da1039607543138685052a1ca42c98211002a16b4a25840f169e2bfc38388b7013205743ab80e70212489437182f705922bec7e4872b1e361b5447788f11df63a4c5a9816317261d4c69b921717491b8ea0786e2969f1ca402087551d15260eab4814f0de22d3a2f8c0050a1e1f1c1de87290be234e4359808f09e2260c43a938d0d0a2bec08d8b53934a43d257dc66f0cda2b4a278c4f12605260e34287290d66023c10896650b2635ec74582cf00822a4445b45f19306143c1de80050f8e1a14921814f168a154419a862d0e6617c41648fc88be319bc2f84983800a143c2cc87c70d0a0ef43cc87290b262d4c4c182110aa216b4316852112fa0774969861f1f1e1a6c57d865702b60be25a9c00513be001428787c70d0a0ef43cc87290aa20054316852112a22d4a290c1010a412d4e2d692110b3225f457d81330bf23a1c61c8345184517564ef85d496a31a143288b508a1f04d42874b519cb62b062fb960e826b0014342928d078604d4286851115822d4425582710be52d464e6827319652cd613892109583164c2ba89bb8aee24940ae450f854a143a2eac5510e6a12a2287c50f0ba920ee4db8c4f03f9143e002928d0a1e0f0a2eac729000a12a400a85ad0e6a1cc494685a524fa169ca0485110a2a133c4e592110aa2175441d8fc90426086c7c5483ba60645e469588050c263a6a2eac00512fa4d8c2fc81330f46175459a91008bab00143378b588aa317542a8450f968a0cb4287430d90762b04864872f219d07f64db89bb061a07f2010ca052361004e010801315fd26964d28213041e3ed24d2cf81043641523d6c005134a) (ReplayFast.packedGroup 6 0x2a4002818f136e277c0478b0d2926490c0a785bb118a0b2490f82dc81bf111c72b8e550285033626883d3085e111a010c00f01aa0a941de80051bde54e42e084830f960b6c207869f000a03345a38021026a2944a8f8a7e819b001405280a9019a20042ad80df036e1ec40708028819b1a7c12880cd023643da066c69f03c23d0c87880cd16e1094634f825103c209641078f171f6609545b84259823641420f0c4b9098207843488ade84a30944107811b20ad094608d8fb6826b3c741078f2e80433d2421a90f6801f035415283bd0f8e1f240078005004236840fe85ad026a10bc23c849f24220f7c0b18a5283fb1314947868911b10086a9c8a0511d64a3a007c7c90f8e035415283bd0f32001434f800f05ae117c47982db081e07f43308def04b2120c24280210a5615044e082f702da02c412e82e7188a161437782510c5a2b243488a7684a344c46a6906b29b609445ca42e785ce41a41078fc285cf18b456482d30eb2039c69b80dc84bb1a7c173825d219a446c399910e84bb097462286ef222218b453b42f78d3e0bdc184820f1e823d142b28f4286133c7478c86af1e2d0bde7978f2b0d5e3ca216dc0d10046130a0fec3bd01aa1f1c3e482a5001e0b5c05288f30d3e164c14a8005081e0b6c0fe814301623494684821b1a310b6e24f83df02c605b4058866d0c72097453b8b9512e62e3a16bc0052a72281caa282d6801f001400780a9289654e421782d788f2143a156d67301110966a9c84830b45092e5e98345175508d65c1870c84531c4c2a981d681e303c459e41e3a87a23443dd41ad8aee126c0b741a9996627320c0c259076505b661f8a5481df0b2490f40d5800a08a40e7816d01aa03bc3f98ed081df0ef4114816d030200140e781c301aa06b430582a50736078c75a82db01de06a440e885506120c2c17c873305963b02077c005054a08a40e783bd02da060406a81c3035a078c75e8eb50326094c12b8ebf1642585c35d80ee83c7060400281cf038606b43058367000a06b410982f71de106b67568ea304263a7a06ac3bd0452078c22f816d0302070c0e781d1054a001411a80d50426092c0d68ffd02660ab45fe9004855b04cc1cd848120121cdc3f68855061e0c2439982d720220b1c7f241ad800a084c22f8051035a0ab437d82b7224906b602882ad0df606b439b8481225506b6305839b0fd21fb46028855035a0c3c16c8733217e0b1c89942ad8736106a125c21308be3fb486a824b062a371458a881f09021fbc872873714e6199c17c40d5846a0ef411481e302da06040e1800501aa432c8618fe7049626e486284810d76431a06ac16d04520ef40f1845f0302070c09980d5055a2ff47f742ad838605b47fa8229077a078c0c084810d763fc206ac13308be0e6c02882b7055a035487a84810d7643c2156c39b01aa43ba11ac00502da08a41de81e30302070c11a90371f9e0ab435d9032855b40bc24090311372264c12b90392c2e3c8a11ac16d04520ef40f1845f030204cc1568051046a415435d90510902413c15bc4212b6e00c4b2f42ad82da08a409983bd03c6117c0c081c31fb22ff47e984810d763f520c0c1c3039e0744002839b12260ab415b8fd7206a04cc16d83b30612095c12c88571e5641a43f788092c2e418403a84c103010ade1cd82b72192106c7f942b7800a0e6c10990e70836403a156cf031dc2084c75d416d839e074411482a5077a05b415682b71dc23bbc17b8eba856f05b40f181cf03a208a415b903509061214099844120c2106482d441b84960eca15bc16d03c6073c0e883bd056e434c24184850266110489491230833489420d8a2e856f0ab40b681e3039e074411482a5077a092c15b43b380a204cc16d83090dea069a15bd225137a120c242844114ee0adc1d985fc856f4414871831516350ab60b681e30386073c0e88229077a3fcc7558fd71ff60c5424184850882401c801841b056d05b60f181c3039e07441148193077a05b41568ea31d4a3a7c18a8483090a03bc2208ea708320ade4de8a9c855b0ab40b681e30386073c0e882290316064c15283bd000a0adc75a8483090a03bc2208eb7083248942618a7704a63afc49f85dd0f8a1f1ca6a8ec086cf3b6c16d824b0352207442a839b06120c2c5bb873305963b9a15bc16d03c6073c0e882a5077a121415b8edb0496120c220867f14ed0ade0b681e3039e08a40c982a5077a0adc24180ef08323bac17bc315049626f453942b783c6120c0e781d104520a941de8005088226f460742ad82da078c0e181cf03a208a40c982a5077a3b4c7688eb11d420c541258483090a03bc2208ed5083226f4611416d856e0ab40f181cf03a208a415283bd000a0bdc15b82ad03c6117c0e781d10452062c1de902f09061214220903106ce26f4261816d153a0db452442f78906121422082f706cf108c53790da85ef29dc4c9824b03ca435c54e8a5f127d0ade15681e30386073c0e88229077a3fa47f38fcf062a120c2428feb088226f42118a9c855b04cc0f1845f077a0e6c2418485055a014406a82f7061e1ca439982b685ef214c42b88770fde56dc39b9120856f078c242845f077a001415b85dd17fa449a15bc1e309060ef415b912d0d5e44d215bc04903c611f42428043090617ec0e181cf03160a941de836700090ab602481e308fa))) (q (ReplayFast.packedGroup 6 0xe7405582cb035213240c585710a1a06b43c580a50e060944129863b111607ac3ea8e751c5e08646f242538a1a06a40d6818b014a1c0c07e857105961e2c12884c90a2e146428d84430ea2212c8d3888b184909460e89262835b120c0d4c5170a1a10fc0e9843c826b35a46b5857a810b084470d8e191625009600281ad13a21a144f580850bf6010c3ca802502ba15cc09a412d825a06a45bb412d825a2dda0d4cd4304163d6c0998e8e825b350c096812f04163b12012c24b010a06b4002868513a227ac2fd89950bae0094239863702b606a42ca843707a6084470d41a9849602140d680050d0a27444f585fb0f2a056c4ca85d70ca22734021802508e618dc2bd8651140e3a045a982111c31023628c851f00e50216012824b0c6e06b404683c6804b092c0028685035a0ef44e889eb0f0e1e542fd91ed004a0e0c02f4025800a092c34281ad077a34840ae8041140e27444f587870f2a17ecb0e85ef16a20a5431b825103520ac45a98e811dda4f841378005010a0094399914a84a30ef48f6838100bd092e1df800f078507861258091172906b60d6878303c20f1a108c2031626374c1058da8840700041058dd083c306b40f0815d029615dc2b99243286601243c183c30c6e17dc00289cd0f021ba433085ad116e2cd4021810100720ac4740800916a651e438494012b02080c10781e517aa0a02101d0651a860ee20f0c049035a1e0c1e186370bee00144e687810082056c16581e10ca22c4c6aa8a5b0002083c5038b531d0235620f0cac1000906b63428004826b15b445b411b9612077a06fc20b062e3702066c0f10011018665987da80570a6411c82a900c200ac3e8902880c3166c030829904720aa452385b1029e2a6c1b6839520390186000829904720aa46c8814900c2490c3b18041116e24946dd8af5058e08da030c1490472256c54d815d102a0e4455d812327020c92010c00f000a008404687830d0a120c5f989b30c9e28142ee82090636249406689c10e9a45e403040cd804202340078783000a1a142418bf30bba1d14030cf950d921abc030408d801e0014010820906360efc16989250af21dfc03991cf06560b3a030cbf900c24252039cb1313f2583c3bf91ea80c3083c7cc4021846e003e04680cd00e600842ca800f01aa0a941de8005035a046c04992111972538cb2b806101be102c0ee845325b2184c696869b070e127c10884870cae35cc216815b26a204d208dc5950406046ca9c81a90efe0784253411b88a65644326811a8407127c1ef816314ae29041b78a44835b0ef48b48525081e023401082a501be130c96c85c90b9e1a6a06fc2a50be5023601083bd01be02340a481ad12e1023606f8005054a033403980210b2a003c06a83bd011a02942418387093e08446b9926502b6052c92c88a7026b51e41018135025e295c6938a40826b2c1c1b78af6811b1e642d684d5242209441088135011909460d48e8103c315bc4dd408d8b5a484424f821107be35cc45b8163007201043aa82f9011a2bda09ac101116d03be59e921728f1037e06683bd0af2057406f88150b9e27443be86de81bf0a9406680730042003c06a83bd052a1e6406f87c50efe1df41678005093e35cc4e883870ebe15e40ae80410aea1d5c256948701c238349c5947927c2217c0778cb303022bfc38184812a3206dc30180af1972189c09a81e104070dc417441e183c204cc1298a4083c32c1c1928af6826b1b4c47788f91df62324a568c6905d22f2a077c49f1ae60e1c3af87610eae175c11a84090126029474d83df13fe1a2c3bd81630b3a154404688c10e5a517c5ca40df8af205740208005019a01cc00783bd01be173c2e5864f0f9604d40f0948701c21c84910887901de13520f0c0d5059d04d62bc815d05923bb409a40df819a035406f418181260294a764135967a09a4a3c40df95221b7c16740cd80e600842ca800f01aa0a941de80052ad2297c19a8561029e490c37285710aea1d9c020881501c2037c08d80cd29da5464077c0a5005103363e584ad01c2205402082950f321a2c659869b113a1f6c30f849f07be03340b18135014a03bc26a4135805208a438683d9167a14ac5d188f9119252845ce411b894a129c204869a81bf024c65c9657019b1f2c3e081dc80e70ef40c78951000a025c152896b004216544db89df029e0ef44d8808f0b8616ec6f7813b001e03541cd80cd00e6484465c81dd0b5a0664ac183ed248618f416487c5167a19b45878e071c7a39b40c08cfe819b52fca7640bb89a21b8a010c00f01aa0a941de80050042037c05d80a9008213441e98b19088d02ee1de82a50042037c34f800f01aa001405d85770af202540ad814b05a624643c1870f0e02197c38640bb8092297c776815d271603343bf878304060afc49289d1059e1c8c286851b0a32145c000894305fe1b340e481cb09a20f4ca4c80bb1ca6391c701813310710336066840f093e0f7c08d81632b9a2d3c22384d109a602944ec87028237046c24f40df800a25044ef40cd85b6239a010c021001e035415283bd000a1f2c066855303ae0ab426883d30b56111a066c005019a0b6c20780a9014a1a7c59e866d01be1204269863b0a9e498c09a818f13be00a43d880e1292504d624f83df173618e206fc0a5000a0b6c34f80df026a18e40f08b46826b) (q (ReplayFast.packedGroup 6 0x24ec4c78047244e253c26d83cb0f3e48fc49a85390dfd035649d8047244e253c06a896f0b1624c426d83cb1c8a122c50b9207131e24d44c38969021a1c6c29c879f1156298206ac98f008e03544c085371276052426d83cb0f4a03a44a480c926a64aec49a894f0dfe15644aa40e981aa260402387a50a6e24ec07d895d01d204ee91f893481f7011c26d83cb244e253c91f893502221bfc09d89550916261a06ac93b029224c406a895d283225244c7813f126a21949a980fb01e6234209fc047244e253c26d83cb0a72044409889870277162c38d83750f3e4dc49ad4131808e14e4913894f09b60f2c2458955131e1ea437f40e982f6011a06ac93b008e58d4035c17b1269011e49883c912f6011c4ae806b1302152c074893b2866209494688151a16261c3cc8351131e12b43ac80d512de13144b4866b08da22344488efb123a4d6c3e78dbd142103a64bd806b130203a4412898681d325ec023895d0ed61edc4c7875906ca03a44b780d5022712b468540e9808e1dac4bd8d0b131e011c4ae897b12620f2426d83cd095a13144b485870cd611a44468efb26f22f6c3e78955129e06f44a440d587960f3434792eb091d01ae07489350a7e011c4ae806b130e1ecc1e481310e32253c08980dd0b0a1bbc27488a512364adc4aa8bdf01a904c6023895d01d224d4183806b130e1ecc1e489e501ba044e08994fb1275044e023895d00d653944c340e980d61ca4023950312f501ae023895d12f60f2c1e6806b129e0c0c4c7835f01d224d4b1b84ad248a25543ae89f30ce625bc263896281d3011c4ae898f0f4e163c035894f0e320c0c26d83cb022214fc37f88b3115e2554427892912962a2c155894902ea117449d40d582ea24ea035c98f12f601ac92b893480d725ec023895d0e2e1e9c1e583cd060e05d449d8bdf24823e3c091814912aa25241a8816b0eba1a440578673092e258c6d0896e808f25ec1e484db0796011c4a78e89244e260449d859100d6261c3e38e412c7636d42d28935095a39944c78963021e1c5c316842480d725ec7448981008e253c913893b0dae25a44c78e89130223cc4b1853b0f5e489c49d85911262136c1e5871700d624d408788af12521a8c989956712dd01ae2af86cb1c75011e4c7897b1d12260402380dd0a621c6426d83cb0b1e1e8c035893b022603a49ba88ab12d2261c48288f31c82258ca08893480d73a244c087a3008e0374298893109b60f2c43a923f12aa1bfc49a40479d12260449884db079636d42af8987131e2e4449a853f26ea1bfc49d887512a900b61ce802d0ae615c402382cb058a01ac19e8653035101ae0e783ed038608c42fd804b00d603544e685710ad2145c2868aff140e1fc474d84cf0b46309206ac1cf0316120c05289830a1a168c0e783ed046215cc2b8856f184a119c4b8406b84ba000428c850d03a21d440e181cf0462012c0c585710ade145c01280d5054a120c052833f07861e1c4c1893f2b92544c2db828303ca323472e402d805a0b141ce402d8ae604c40ae822f03a2010c26e804b075a062c2b9857109c6145c28d82cb0f160cf40e18097027600a40e7804d00d6281c22f8251005a392c7038cff0eee0ada016c5190a1a1d4426e804b075a04fc016822a84a3146428d82fd0ae21e2c2b986f91be2094454b402d805a1a9473c87331c1100b628c851b05fa094c6768ceb19c200b412c4253884219b465b413f9c3a1a947124131845e074426e804b075a1464286825d000204c41658751027e084c70a8e1d1c52094c0f281cf19de26e40e18d7684a708bc12e8001042637e40e88e1d0e66137402583ad1c2a324421081cf19dd04fe28c850d03a21d442b8878b04ba000411784dd1be61ee47108e71062e326c1a3876d112e035473a413184ba00040e884dd00960eb40e7813f0562392c7038d3b1be6397c67f84210262094c18b8b38856308bc109825284bb08bc021818b0386025c4eb81cf1305094e0e884dd00960eb428c851b1bf238546f48e1d039e070c09f8cef0c2a0bf46bb842105b22cb20d4c5730ae20cf419c8265011d012e26e81a91c1e012c05582b103a209741298dd88563145c26e850d03521114140863309bd0a0626e82bf1655012e0d4804b09ba383c0c584e30a1a02942408269894600a212ec1a9052a012c26e8e0f0c02062c27084e30a1a2cac24080970052128c480882884b30b6463f42538352198402584dd1c1e18040c584e109c614345958481012e374401484a312021aa46ee41a98352067a016c02d1a0908ae28c851b05fa14343a88e4f1c0237b46be8e490ee20b643998c7e835306a411582532b422caa129c5170a1a094a115c5170a1a08ac129c1d1039e110a115c39d058a0b2c0c584e1045638547148dc71bd20f242f486db04a6074c17d87b5038e33bc712863f1aee235c1a54253873a08ac6fc82cb1c52146490f85fb008e06a40c585710ade15a428b850d0886387442581c5139a1ccc3f88d190956568414680b084570e740d480250bf6011c0c585710ade15a428b850d0456110c42581c5139a1fc425595a100020a341058a5907560fac689422b873a0b140d4818b0ae615c428b85190a3614340e9926105f6071c21f822b013e000419e828d041636fc6ee8d712c86344c18b825b1821094670282d91b0506b605180288353) (ReplayFast.packedGroup 6 0x1860de8a2d01f628ec51e9533144e1a440558347055219b484a8061212506f651e8047144e03ec51d8933000a06f451b8e8914721c5c34881ef146a28ac495887511ea09ac36788f30c5a28ba0dec20703b228e451e8a2701f628ec0a7938b01ba06f45118379230e4592103ca3d03b228e438b80fb147600143ac8047144e28ac1b7834525fe216c493814527163a4c1ae80dc83b303ec51d8005147a289c0ec81ef145507660ec8a3d008e03ec51d8759144e06f45118379029e1604499824b06f628a438d9249125a232427c80dd18d221f4a389459145e231414341d9947a011c07d8a3b0eb2289c0de8a230b0200140078691053246d40ec892b125a23d44648ba30d9e487425694710c4e28bc2a78ea9197246320dec005147a011c51380fb147624cc9138a2924ea249c495882f11ea1a4414c81bd1746285ca3841bd81f628ec5158345043e289a07dca3d00f7081c0de8a2d00f628ac5338a390a6e1c5c9218041029e1d8c07d8a23008e08bc4998231144e0de434893bf053224ac49688f511922674a368a2f14620294128800f1a3647b49ed867508fa120c37080e10f6a334c134425183b24994ac1804b131208220ecc0d109660762118c37d18d901ee10381bd145a03ec5118047045e0dc41188251147214dc97f892d119251b45188253054a01ea129c537008e0dc497f892d119251b4518892b11ea289c1928691015e12cc4ce918d145d09460de8a2d0f8a24cc44c4231837a28b414a8231138a28e2118c22f0532289c14a80fb14460dc410381bd145a011c29b92ff125a2324a368a3100f708c41288a3304a628bcb10807b0789094e1038537008e03ec511837125fe24b4464946d1462208c3748d4b090a282a03dc4f50f0601ea128c20701f6288c1b892ff1256226c25c868f0ac6384c1fc8a2e84630dc497f892d119214dc023858f01ba31b426c857d18d20e0425684b914520ffc5194207837a28b407d8047146e1f1c744963b0b4a28e41358a2f098a28cc4b9829508e506f607d8a2302f2081a07dc2311456122c51680fb037908c60238311046228dc0de8a2d241a1f1cb1d851512bd08c6023822f126603ec516943312a216dc0208231004a029453183a2846308bc02380fb145a24cc4a88311070a277c2db9433008205a4165878d001e0c9466d80af146202941d1422f947a001451682070b3203ec612422b8146029c4584207837a288c1b28047146e0e6c4128a3904d623cc517862d0a76081c51581472a0a1d7423189270606492c514822b14664abc2898515032a0aac1d5832084570ed44b94207946e06f4023882504d623cc5178a39029e1d8c0558a25053a25cc51941bd808e28dc2c98933286604fc4128815008228a451c8b37060606f451587630716289c8a08929125622d444d922f145e36844798a3314621fc48fd80a3015e0e8a0dec047146e04fc514882514720c0c4999433102a0d44020875d161611d4339892b014602ac517889b074628c46d080af1ece28ca09fc0471266048ca19924117be01048d38a27145602bc049939f01d624ac055889b146247ec4588a3281f703ec0a4859702ba04140de80a3014a04fc3f88763145506f651e8149271603740ae8105104a28dc49988b1074628cc057890e827f05240ae8933102a0d4451e8047104a28dc9c580dd0a5a15f40528093234e048ca38889f145104e62a283a30a4e041a07dc149166228e402d8a3b029205740738041126620541cd859901ee03ec374813f027206a45158391068202f405183a2827f016c51d814902ba039c51c80fb0dd2166409f8a39073638fc51581a98fa647b209fc14902ba14dc09c8a29060624cc40a8351008e24a4496892f116a232443891f518d21b241dd41398292057407b89330082048c8d380af11a2243c51940fb999645ec45083031df628a471f8bdf1455016e0bc805b144616043ac80fb068e0d0c0558a2b17be4f3451480dd0a5a51c467240fb80b61d6402380fb14522f6c4938e932b3204e409dc66d015504e602d80fb14522f6c49688c9008e05e4511814927160374a388c6881f716643b5839b0fa2047c02d8179144649045138bdf1456048c8d38933008e422414a80fb1466234405389e9079d03ee0bc805b1446048c8b48351234e02bc9208a2717be28ac3ac804709fe22fc51881e50155016e02d80fb258a4d4cb25835101ba0674b1a897f01fa047c098c093020204e4086c059005103ee02d81791b3a294c07d925f033a037202dc17907361664023923f08d6290c38d8bdb124e24a474988b5021a45b43ac839b008e58cc07a922500b6040404480292bfa19c4051410d8a6e0c0c966888907f503ee307836306ca43844d78ef90dd20d1c40b8a5281d31e3c53a4047808e166c035c04700d6209420f406b808e1eac3d18ab6808f011c035879901ab1c244e8889880d7011c7448292808f2e44002879904de164c2d2928d2c76143428a84ad0f46081c5538ac5008e131456d868f07ee01ac54081e506de0a641aa80af234e02c2035c79904de58ec0238593000a4a342868207090600143c68d2b02ba27c416582a5046d011e2d28ac52c7612b46da80dd000a0094568878d0cde1ba49be401f803e01ac0238177126901ae06a895d008e01ac91f893a81ab24ec06a8987026204ea06ac0d512aa))))) (q (q (q (ReplayFast.packedGroup 6 0x293c1fb890b156a23a453e41058ed62ab45578109020a005c6128d9d156d04165238aaf0cd62aec25e826b0b321a0c2a584f901ba1afc44289271cfe29d4082815d029e19f49be92e30dd2141460086270fbd04162978abb0eb209ac4ad80e717ba276c3748449023e041460080c10c4e4cf45f7410992b649040918bdf0056469c0a981092866031455b8d0b008200a42a5872109390ba647982e9156e0cfc31042e985d20d2e27c80dc85d309ac0af854b0b4612b49578ab11576209455c875911e62ab41fb8cc914ea38e448a84d90a5e16149ba8a8906964d2c54d82e9242e01b44d5434b8a96495219fc15f0b321ca414388f3155a2aec38b815f04d60cfc45a922f138e2ae41a5854d24aa00621a5c0fb0266043c1748a9a867f164c1358abb12521a8ca828ab11536114c95784c50a1a345468543398a9a4abc4798ab10aba2ab2190d1f9156106a655d87292b5a005c55a80fb0fa606a4190802b17fd0c8600b82418f3a006406e41a98e2e2ad407d895b23da1ba46128bdf15120c148b88d29120a2abc77d914114ea0e2c261410f81f6291c0878abb0e2e1ca4299858f09b230940bb814f050e057447980e7155a394455c8763144a46bc5584019861e03ec17d8ab7151209ac55d895b0642291c0a4895102ba0d4402081a90242006400d816b116229a40578ab105ee29d434a8c3713ba483a0d4c321148e05240ae80e7156e03ec182853115760ce455a857d22f61ba40d4824086730c84523895b12a20d440a48ab701f60c1455d871b04d60ce454d875d0ce62ab440288f31b42028c5578ab10cde160c4fa433982920574020895b0b2e1d8c40280a50fe2028a190cab701f60c14088853115761c6c135815f02ee0ddc55a828711e62ab431686730b1a2e2c3ab8ab11536053c512430f85f62adc2988a8904d6139426c895b248a596454d923f148e022434189ff06150bee17d830f062b491454d430f85f6209455a852d0afa13644ad831106122a241858a4726a6024c4fb430b95761d74135836b0e36240c2568b0b0b16100c1ff8ab08613367417dc825156a15f417d80fb0a66090655a8a9b12b62aec135875d02ee291c4a881eb0056179c1a88a8907221c6c5348903014a090217dc0fb0a66256c412924305f62ad407388c1118615f477d919309da1ba48f6918127561e6455d8a8902ee45045238a7505ff0e2c4a842fba4860104412876304d62ad407d853312b651b46348aaf184a299405284530b2e0e8c30c88d085ef02bc5588abb28662ad4487880e805707ac54d8149156a256c9208123157609ac5368a7502d61d742f388d115624cec55780ab13be00aa0f5c14901ee057209dc5e7184900ae0f2802a802f04ec07e813b05ee04245578a9b0e5207ac55c8ab50a6e256c00b80ab0b8e12d209dc2fb01ce0bdc0848aaf15361ca40f58ab9101e1d6c09d8d3685ef2ae49e680dd05fe039c17b42ffa48a0beea198c2485ef394455d41099572161c335845f0f5e1ca454d875b12b60424a818ab5097e14dc1f3859d068a230c74980a70ee6273c31741099572161c33587af15361d6c07d853f05ee2ad425f946d1186223c74987730dd21bbc06e810927da13ea17bcab90cd6117c3d78729153616643418bfb0eb62b9469b42e9948e03ec0878abb05d22ac495784c508a614442a587970e2e2ada174cabb0eba09ac4798aad0a7a043c60d84b707ee0d5c347921b124e24a44958a7515123a4c94c889b25161f8c2478627156e155c4128ab9242e26a2173c15d26de1c1a16ecf4b1e82139c78842db8292228a128c043140d086e31c82510426086c7c442d788ae33f433e42b7945e05ec56142b18bf217c410d820f1d790a1e341826b808e2aea134ca5b1ad2086c73a42618592056c19c425d956e0d1c57741e9890226b2013c8e5072607a47dc8027041e416212cd42504ca36ea129c17b00b509463038638846325d446f422fa58a09c49a9421f8e061cac94642178ba60f12103c30d037a084c66c906b0e6241b20ecca3f004906f60de90ed21d61cbc87341bd837a456c3999150837b1cd4398914e832b010c38389d282cb1014312414781f6043c0888a42827f19643268236822705d407dca3d00c2044c516800501f628ec09f8345046228aa09fc0fb1476044c51680050cda044c516804700c204fc48a8efb028e28ac58583731451051e09f8147146601840898a2d122a3bec07d8a3b0eb2011c130855914523b245114147827e245477d806101f628ec3ac80472696310c514413f81f628ec3ac80472b321de43ba8165146d044e08980ab008e03ec51d805b146e051c514813f14460d940898759068e19b4a728a3909f203742c295ff122a3bec3c9868b0d1e4a3c51941658b0a188a0a3c0fb14762f6c49588f50226016c51b839b028e28cc3478d0b015612b44f04147873613146854113808e03ec51d805b146e1d640308a310b0e19ac0899243279a010406e93e5042e28a438d8bdb13ea249c51986bf1b4228ba089c0fb147628ac1a180fb1476011c02d8a3104f6245477d875917b628a409f8a2306ca1e4c34592e30a06142413587210f4228cc42c87ff0736161c515814706424de40b282ab089202bc25585250329018607d8a3b144e28f402381bd145a016c51b95330d221f3c49588f500c228c433581130da1) (q (ReplayFast.packedGroup 6 0x165419e93f328f206cc0dd80df1bf6386c6bc81871bd506ee2ca8d951b5236646b7818785b203745a78a93151e245c54c40d989c215c4000833d030e2964a3c81e503ce078c46e86050376036418b820b1b7d03666f48e291c2a35dc36d85e9079233d406c41e38d021f6c07880851c4a1adc6e341458042062c01280a9012a198400780050f3205140a7870702b651e416886e90f06177459e80f10eea245442c923701f62ddc680865514fd07860f580250906025400285930f921f1c34485a3140214340108a5d0c9e24949d241b7804a00140a48a1723d6473c4fc41a9899248044454191890e168c1f884072bb2222a096c7252321038e05287028163018c908408780260b1400783bf05ea0dec71d8013018e164c04a8191001e001402189df05c22cac47992a50162167c07d808705f1031e70788f3075902c634f841d03a6277c17c80fa812b004c0c8800f000a198401282c7058a121424191e103fe038c0f18095029e05241df88a706a2031c3e487c7265a168c500893f0a261454161928f08c2034406e81a901f605b405886311592078456f8a8511fe2aaa063c00500260b140ff80e303220254453800f077e053c01280430052078c241847d036e0e04063812d058508f668081de825b172c2e2800f000a1a64680812d01f506de009800f03fe0efc00282c501c6064404a88a70292053c01280430052078c2bc856d0ae60b1c8f0848308fa17ec11e8801036e0a4434f80d1050e276413582bd0a7214b429a42bd801e00140688b3d01e251e4420823f14f50a4620584a1094a193434d861300b2077a143c00501a2276434f826b167a2bb4a3c81ef14fd09ae3e288210aaa185c993423d801e07fc1df8149029e0e620ffd4c7002507b600081ed041616a20d4c1a903fe082c16e41ff9e7a3cd42738f0e83533c9c79884e71e19004e007802103fe0efc0078005012e06a4370832705e2218c35087ad0522004a117c00501c60cc40a18d07058507fe0078005035200840f582150826025c05481430592341c48c41eb801e22020d4c0210352194c00788e5057a07aa0fdc37f0706496a0f5c3bf064e07fc92d41e38af215b42b9833113cd004e00982c28353003c11b85cd001e08dc00287ad141e172c683925a830304cc07d408787b2021a00dc01b2482512c0a8417f950a079455541738062108402885b52cc105863e382e2829b23441d1413b82aa0e2c6d381fb067504764378172822f10842ef88db0c89043e1cb8260820b04148d282410bb504163de87a3157503fe87a86bd21e503ce14e801681d3062c0c78236817b120c342402b81fa3bb4b1992591289006615080190b2e0bb410d802b0fe22bfc05d8575030100ae176822f054a00ac00b80fb02f62b643478aec805703249da8525234d006615281b0802f09ac55d80170b32006452382e9155e1a0c082882509f22a2455c80dd0ea619ac38d83770eb2492426c89270d7e2ab46d08ab1082e0584a0d4019802e0064082810f0482540a00cc019021e0d2c1358abb1512005ca19895b102a0d4400c810f104a2ae49ad89272326223c49687590a96168c25680fb02221c6c2cc815f02fe2024073858f12b2007c26c84e50a66161445684eb09da00ac558921b07fa2ab445d88f30cc611442378aae805736849578a7c8033005ca19804112b6157c08b935301e6037446880bd00324af48bf9502802f005c01580e8802f256c612801701ba3b3c19f80ff029a052c1f44017823a04141208017156d047655a852d0afa13646128a4715120c2c18a40e981d2592cb1a80dd156e006400b40e9951209ac55d895b021e04ec0d480e907162a6c0f58b0b14d2249c0518e9309f2037417d8ab925b6078a074c13b03522aec54480e9156a03ec29c871b12b60e4411e811d03d6234208ec59712b60e8c8d3845b0a36047468a84ad0c122ae211eca75156a2a241358abb12b62ac417b823d0746078e0528aae8353256c20781e305ed03a64ad835106ea03a2082c4f901ba06a41848ab9148e09ac55d87590b0a04145588917156a152c17485a3155e12b43254105948e0a1c1748da102090a1e6ce8c2483531c841358abb12b60524091802b17be0e348d394330a96209454d8a7514da02bc04980411572168c3ae81ef093a02ac4688321155d043e0d48149021e2cc20d4cab7148e06a42cc82e9050d043e12080fb156e2ae4187810f165d0c3e55c8ab715761b1ca19424192b60c941208339061e037419fd23b1a1a23ec86f4241864a2adc0d48355155a3684558833f04810d564ad826b064a2abc55b81a90b320a1c4a883512866039c55d8717082212f43ce80dd14fa0a8e2c182a2864b1dac55b832506720c3c942432584d62aec4ad80fb035223cc556862d05d2291c0a480a9015602941d1886f015e0d5454d8b29064a1d2a1aac8f3155a09ac55d8bdf0ec64f5c5448a25185a30dc5584339956e2aec4ad835506722ad43e98357011203f492187e7288a19f458e8aac867358dc256833886ab256c55783550b320cfcb1b82871562131c41b4355956e2aec38b826b156a12fc1ab857f0a6e0d54523402b97be00aa1abd62900550d56a748314867f1664557826b067e2094341433f9576048c5ef9241104a469c5368ab7021302bc4ee4105955e2ab425e8abb0b0e19ac0828ab10d1e) (ReplayFast.packedGroup 6 0x57416591810ea2023404383f31bc25344b2081db02da3cea046d3290332378c73486b11cf5020e007802101d2001411b804301060efc0468149070a0e0c2db80c101a603649a983a302d616b404c80950b66071c7b494fb1c1e50fc266809116a6361206cc005001e00840698251046d034e060800f077e02340108237008603a40529433074648fc07185b700c6025600780050122034c07d8095041608ec7fa40d381a603ea048c09101ca03ea048c005043208340488e1f01f503060078021046e07140028021001e08dc0e983bf011a0dfc2db8383070a010c07480c102a20e8c11f80a501b2086410980df1e423f3412d9025001e08dc0028d0f0586405c16c84bb0f8a50cc33782cb023631ba06cc00f077e02342db823f0042001406c820b1e5a09147ec40d9811a003c01080e9077e16dc11b800520463f841268f390183094402c80e32865025681b81331d79023600783bf0106008411b80e9000a025404693e10346036408d81d3018219b459e878b0ebe1dec07d81e301cb003c00280df0266247c76340c1800a00840078237012a020c04693e101b2046c0e983bf018202440c08ee28183001411b93e10236074c2e8947901e24a6c16290b901f6034c09980c081b3003c0108095010608dc16582c7248651e406c80fa81bf003c00280e50121036600783bf004208dc00282f903a6036406f812f01220864072c2132031037e06f8f5d0d7a3db206fc21904263d4a06cd0b9025e06dcaa8408d81060254010800f046e00143e2808d05960b1c9218b3d0cda51e407890b92aa203ea046c00f004208dc02180e909f20234707860109020fc419180a50c76128c58b408d800a003c0108237010602543e28b3d09f219b41df879901f603742c280d902ee2bb406f8a7f0532217484280d3011a51e40e282c524563f8483d82d91525037e59e8351000a0e041be80df1525036604a80830f8a2cf4002800f004213e406e85850cda0efc1a8879914ae036414c8a4107020df452180dfa4ee03ba06cc0fb167a08dc00290852126034c04680f1038a0b149158fe120f60b6452140958042003c11b809501b2154c07e9225213a074c3a840d981060084007823701d20014163874527be039406c40958106003c010823701d2001404a82c7244a4f7c07281d301b313540d281b31b09025601095d701061f2a048c0052196109c8fe4087967a18bc9f040838042003c11b8005010e0b2c3e487c702b60b149c580830b7a17147768091023603a437583bf06a21e6407d80dd012a03642c28af1154e07bc1a292171502424c886891507021ac43f04091800a08dc2c98b2b038e18f44798da104a2468c146809081b308dc5778aa9023642e40e9813301a63b8c060c20b1d790256336866f15de2b4c08d808591e618f2041c00f077e008411b8043010e0014165815b0f8e1f2407480c701ee3bb404180850122024c1288b090e064a9402c80d10b6e0a6453580fb01a604cc33681db1d99024600280fb01ba02543368a8315e60a64048869107c9025611b80c10236074c069809505320d82069cecb02664212060ca811aea2bc2042c083001e0084043815b000a08dc06f8eed018e164c59580e90d3e195c9528da10bae47dc4be8e108107037c00783bf004208dc0218087058a0014165815b0f8e1f242c98b2b01d20df404186570bae1da430989d3023606cc6c2818712221b24811907b062e2a9a041c00f077e0df41c0946f0042021c0ad8005046e3bb407b804305960d443e387c90b262cac07480d90b8606d43b4828d22c6274c45b80af0182020c2d194cb0a56049c0428799028e037406986ef0cda078487440d394aa2b745638aef15e632040694127800a03ec09381e3843208343559048824f361487486b70d89036600783bf070251bc0108237000a037c3e48593165603a42eb872701b2071c359828d1b421524049822681b3003c1df838128de0084043815b1dda03dc11b800505961f1c3e4859316561e6408d80d9083a049c2cf852907ea03ec52980dd15de2bc454a853309b24dd20f0d0931d9604cc49e40df8042003c0d18236810f1f240078021046e010c074924302ba50cc170814b0e0e037c47980c7254a07841df808707320b0c2de85c50b9618f434c80d8810f0e0404341e18042003c3e387c9046e010c07482e101be031c95288f302ba1c1c92183bf28660b449d284f12a5e16e436e8699232203641cc41bb83ca42e481582d91fb106de7ac820b1ec506ce0d989110432084c35d901e836706cc36187488367441435e908e830f424c364910c828b424c88686b12229046e1db80950a3a17fc49040df8d1212044da4085a12e02148584095a12e08641059070811b21ec7b58771010b084c813407381f60c14a7e8a928043025401281eb00e600840c580e480e707840468025286605242cb80a9014a07ac241800f000a03dc03987c5077e17041bf85b7074606dc46882090096000452e81e5191a0212039c1490b2e00940f5848308fa025400780050f9619e43bf8dbb00e625c4104804b000216dc1c280df03ca34b42508c8d0406386206fc025286603dc05480a503160e8c3818059023503660d9823c811b003c0f58021077e0d442fd80050316009405281e10906121404a814502ba4e2c04687030596464406c80730ad6))) (q (ReplayFast.packedGroup 6 0x2ec7a3800701023b8c7d6802f009e08dc086812900de1fac40680d9010e046e8f79100821b02040868ee281b3090c0c1910d08664402040c0072126020405dc6b7220d0206003868b010207340a24081800e08dc8498f471f5a1a2c7fa80530102206440680bb0306440421981448177021c6cb9100800f3d1c0038ee301760894823883f104e300c0e480d881bf075488640bb8d16001c77180bb03aa3dfa065c00f223207542a1910c8177001c7718f471f5a075488681c90bc23fd406585ad134202ea065cf471fea3eb424080bb81964402003c06d00c23b8c7d68f47009e046c09380bb01be0aa411c826504c643d40038ff481bf00bc0278489091a441c0f484d309a24404208845f028502ee7d6802f1e8e013c82380bb08be037c244848d220e120426991010822050e2f6958881bf09540458fad005e013c06f40bb9e8e411c12a808b1f5a00bc02780bb01bf037c05a8ff50fea072c8e39603221902ee24480ba824f08940559047181a122424684d1220d046e290810d81f603be09990ca80c33b8c91282a5219604cc03040e5809e095c0b196671b89037e029825b198903663208ff4800f19040b1881f0fee001a069c4890d310306057941a8107004c1e340118bee020c06080112c1d030604187810f060b2c33a84830b4e03045078def042e09841c581b081830c6c104892481070b2c041868513660c6c104847d0c9e10aa04ccdef1aa5004632786770cea009404c85730ada05240a5814f02b622dc01c8043002211c40608ae3069e50044ea87dd23a24a32060c0990ae615b432786770cea22dc01c8149004a036432980990ae615b432786770cea22dc021815b004a041458c8dae8023173c33b86750b5a02640ad80110a220b9c2b9856d0c9e22dc01c927f008600940a48c25104a1f749464011813215cc2b6864f0cee19d445b80430072056c00880250182034a06cc825069d034e0a78149072a4e5c14540c18cea11c401286510cee19342338ae31d0257b426787dd0b4902660ae80410c9e194466980110cea009433b864d0ca610dc4928aff140e32a428b800101323a6c15f8209099e0304069820f1ac634fc684864110321a5c0f88341002d034e6a88e151a3238946cb8d768183072c0e48442817335a41078e2e8133145c326809f009644ea008c6750ca219dc3278011016e026402185930b46143445b40b782b60d4a04cc01125e61a243ee85a6802319d4012800b0cee193c2e78099029216b43f880111009026604c8675004a4f7c61240998cea009433b864f0016069404c8043016e386445b40b78132010c33a864f004a19dc00581a5016e15cc45b40b78ca62c4c0168210813319d43278651004a19dc329800b034a026405b815b017210aa05bc6750c9e009405b879905be1e1a05bc6750cee194c0d28b19016d02e6248820f0001026633a864f0ca2009400581a500ba442c70c8783013102de7df910b041e419204cc42b05a5025e4438aea812b1bac19a8155072d02464378de6811b00e4049810c810f1204022899080d701ac5794085862600ec0ee40838bee019a039c01303b1019e3298680809b07442f1403d806e580a01ac9751349008652489731499001e05b80070171004e0028083001e0efc01e837d12ea09fc13e82390026019c0e281d30042025c2e995a1137e172c026841d090201a4042954b010e376c79c8fe1215e427c21584770c823d8c1178819025e00d4039907a810f03ec09780870d623dd4737842a810f2c140ad8f72810b001404282190d7a1aac8874085877e174c2e5809707362b5c0428af92156375c7ef8f37045e056c3208acb1ec2207416c812f0de5021624080970d4a3cec6ef8fe32142014c21584770c1606ac7b2822f103204bc01a8acb00e71fe4afb4069a9a259046ea86a51bb9013603c82ac807b003c1df8067007a0134041832d2981013600289df010500f6041800513be01cc0028083136e004c03381c5007a074c00783bf004203a4193837f065e0cb48c081a327160b4407b80970ba6262465c80290c7e10bc026807d2a322d541f88b0d00d2021c2c9847729a23784b2081db1bb901a6994842b1c5601a410c8de280e7004c002808300f20ab423240678106003c1df80210ba6197432d80730009004e0418021001e019c04b8005042a104c0098085008226440a1815b040215ec32d85d318d902160338013059901ce10a8413002610ac16640699b1239347398ddb1bea39bc0c280810c1a0f242f4850680cf003c1df8083004203a400280690bea019c4db8073012e174c02189df132225ac2e1832d06fe02149e692452486334c16587032302064459e848103521f2c12484d30cda0b0445e8e070eee03ea039c65923ed019e00783bf06fa0e14041827d00d217d4033802101d2001404b85d3008626444c185c30b96489404280fb00e603c45bb815b0e0636e4118407380d200140419225001e0efc1c0838506fa025c4df8043132217d42e985c3010a03ec01087c50f164f84165807316ee218410c9514810b1f24042406980ce003c0ef4067838e0014041800f077e09dc4db809713be25ac1968cd3000a020c00783bf04ee019c28c851f1075019e002800f077e020c2e9827713be0cb49c5850b06fe0dec47085c30382075c03480971412019c02180211322) (q (ReplayFast.packedGroup 6 0x6e40ea899f05621a44349813316b900c600791ed0ec6053c01b4019804e1c2400c86790cea2c9423e80d50efe0b4c227842a804f00c43e98053003211f401886790cea2c9405595ad1b5e013c1548b43014a02a468a8027023e08d413880590f0224948f582cd24b21c1c59d82f305ea27642068529178a155202cc11f046a2d0c3c389d105a60b3c4498029100203f417a89d9081a15545bf4053803211f40188b25015656b46d782a9009e37dcb1687810152017c4e88ba905b500c60188a3f00310116a19848308fa02da018c0190efe120c23e835300321dfc3c18b25015615cc49282d2803308dc018802f00a61f4c38480530f8602ac1698041003100c602980310e121f0c3c591810ebe0114269922124b5011601887090f16014c3e180ab2886011400cc23705520064169403180a61f4c00b88f3046e02ac15480a9014a148402c8031003a55dc5344059846e148414a802181f60ccc23f81750041014e05584a91b4a0412027c0b9000100fe05280a914d100f62b686c1026900de2b08dbb06fa0dec164966c806709cc34f403182a209c4a1e402f91e61314229928f255e07f413a956e805705240784007807a001c88a802f006e09fc13982370086411c1428ff505123d1c8498351005600c42cc803f22321f1c290801701e603ec01980ab00aa0b94183853f0e2e550c0ba8929237a22d4305873c807f11cc0824037805e00ac0188e211c4600dc01e8241000a1f1c41d91191a36411c023817e807b00f40158031007601ac88c403d80561dac01d8b91223100ee00987cc806f00c41cd8521005e00ac00391151c42388c01b897f2076424c1548cb30d3e02ac19994330292368405180410cae4ce4562801d074647dc2ec8140806f00c429080fb060e00dc0ba803994ae290438b8246806f001c88a869f196600c429080fb060e388471181490cae1a6c6d086130c3e07f499c801d221a3fd48808ee30c5a05cc5648a770e36091a017d0f5005e092c00b402b80623a2401590f5005e005a015c02b00623a2400b854b000e44547108e23006e0e4c1ca82d50e4208e41398289050a09fc07490931e8e3fd4823829d00a6022c1f781a70a52206440f861d0d2e1fdc46980b50c7e034a01bc0311d12005c00391151c42388c188814f0cae00dc11c827305120a1413f90931e8e3fd4823829d27b2014c04588271056300c3fb95c5016a18140694037806200ac74483970062152c7108007222a1a7c711814f0cae1a6c8cc85c91d12005c27e82a907dd00ae0188e89002e00ac07d8007222a3884711815f104a052468589570cae00bc87a85d91e8e469c09181210b663fd4019869f0d360e4424c8605189e46f48234033800e445413980e921260e8c14e80a2806324240098007222a005c01790f5006209cc27e4031802e13f400391151212005c01790f51c420aa43e887d30d3e432c01889c900660e540919601006e03ec099801d1dc500de091908d02a6154c9619167039201fc0ea81cf118e0384042403387121d8c612936722ce028c1144031942a0e42017c3a52195001e0038ee3219604cc91280fa801b148407d4007800e003434581d302890036003800d039e3b8a006c06d00c2001c00681c31fea01440e890cb221a04cc017823904ce09941478f4721ea207c07287ef000601ba017c2a9044500368238007001a3b8c0e881c3219601dc7fa813300a2093c0d5881f0fde03ec03780752af600c420883ad220100360e78007805e08dc00680071c42388c01b803900763fd401980a7161100ce31a849b016200cca1e403b805e00dc01c800701d2424c01d90f509fa424c0038237001a388471184d71dc632e495e849b006500ee1a883a709ae3b8c046943d197100e601b802f046e424c0748007047209e413e81f31fea43d41d384d71dc60234a1e9093074e001414f8a47153620f41b48c03075100de01790930d6a446400980f2806702740b38c4f040900be01c80331dc600340038fad0d16024c01780d9044a202c82380ed1fea06340318703100500be8658fad006e44042f68ee3005e04cc154839b001e242488c92250b323a240cd88111026201c2f9816102fa057c06840399f5a00cc771802f001a001c11c826d1fea0a3c40c880d01b2046c01bc481008a281a019c0df000e432c34580cb001a3eb40198467039243d47fa838f012600e457f88190902203401e910080673eb42f08197101607247fa80ed010d0036003804f1dc6432c02c8fad006e3dbc92c803300763e4400685eb0336445c2f691010872529401f932509de02b408a813c801b013c77180071f5a3dbc01988110ff65544046800d1edd00ee0278ee30d1603bc7bf4037a196013c7718081221a043440580ef009e3b8c01d800700b21a2c0e680ad1fea035c07090bb05b2075484983a9103200dc8ec85ae821b0204886804f1dc630140e68ff52196001c05d82c92176132c0ea909281df075411b40bb93a22ea404640818d5e441a01bc03b00b23eb40cb819b006e44040498aff01fa191c23d941d046e4da499680192579013e7c8804f0176424c7d681cb1fea0204043c225208d020601780ed1016488a027c0bb21263e440278e23000e099c71089d70d1602744db95c902aa0a9a027cfad03963fd4017904701de093c147881f0fde04aa003c0072126) (ReplayFast.packedGroup 6 0xd0c4b08d0b099e2af46de866b122a001c77d8685273e004c53b404382f603ea018c03700622b1a01ec03d056a0cbc4398157076100f60fb962e806f00045564033815e23444ee8abe8063094c561402f856e2b0c0bc923f149100b61c595690716053c50682bb014e028c08e402b82f648fc07d402797b60c040888a20804b047c9a980fd0261006605381ac802f0a6c9bf4015873e2f6a009c0a30192029c1d1400f8002062c0c780268013000400b4005984a00060098025002a000468d80250012001400a802e800b092c00480150002020c132808f0b860cbc0a78019031e003c002802d1689006601280151a36000200ac025000a00ac68d89f1005600943c6870f1a3634ac3c48009000a006411b8015054a1e54946815d0be6092c28a82c9234e00c2015c025001200ac00284a9251a152c5c8402b8056092c2c98005055e20ea015c05f01050096039800f000200940048033003211f4002824b029e4e2c01b832b050600aa01bc33d059e1d94a8e40338c6e092a016c001029e001414184550b9616ec015865309e609a4465402b809e00f42bd400f8106003c0198025000a00b40158455140a00042e0961d0de2019c0a786eb0b7e334c573874e8067020c0028009005a003c1528293095213cc1348198805f001414984a8805b299c000402bac3a1a02004c083008601bc009818b000a00b40e781c30056164c039928d0b4e144428a8009116e274c01781950292520a004c24b03a2073c01580730012004ca0480c71d121694016806f000a164c41d928d0a2a068c0e1818b0af2057416582c5069200cc4e583990dd6181457d81bd172244f47849151063a045a019c57902ba004c94685130a223a240399225000a00bc0528033043e189406886f10b6e00dc0098005172243b201bd153006e2e44a78893d026601fa01bc733040d00ae0008013005647b4016806f0496001401b8049107500de1258013000a0004015814f06fe00dc02681d1005a2cf49f0866d037a068c02489f8806f4914000402b829e5302004c1a30496070c0e8806f0026062c906963b0b4a144c28a8009004a2ccc3c68d2b1a3605941638b61037205ac1cc4009806e13140198dce8003016403180010106003c0e78009244a00b402485fb0056001202cc083001e018c01282a500b100c60dc83988003020c03188e5001e00040028063004a013c0188b2500d6092c02e8b130292033202ec063000a28044f189b303f60182000c063004a00c400782a500c6001402e8b2500d60a0c43e849507ba0794000802b805627e2035c1af01fa21142a9822080c7020c03181d100d6003c03b8005010201f40e7922481030214041806300d6003c04381cf0101021e041800f00ee00140368009244a03c2042c08300c60744035800f00ee001491f807d21da073c0c08081800a002403fcec304263c2203ec2830d0e073c2f182cb05f1018e0358083001e01dc03180050db212a2035c06b010501de00983c7001e34ac03b815d000a003c6d8807c80ef003c4f8800480c7020c031806b8d3a092a031c06b000a020c007807f00ee020404286fd00c62b846ce8ce680c70014041800f00fe01ac03b8081010a12a402e83870496151c09781330562072407892270b6e018c24a81d503ca154435c8f59059206ea042c4a900ba0e1c90c82d324e2151c0ad8133056202ec0b580f081030014035807f00ee020c00781cf001248942a382f905960b1468185e280ff020c0078db11a5600140ae807d84de1a9a03bccd1126e01d6336800680d701ac037c2a5010501ae002806f05de003c03584a90f4601d400c878d16861c049a6878913fa333465e87610cde41741eb8cb5070e28643da85d480eb01bc177800f000a1ca40358283095101be00289df01061ca4002800f03a2002403790ed00ea1ae4092903680eb439c109903480df073c9128005001e00240e8807500de081a03ac005001e00240e887350e6601d40de821320ed01d60e79225001e0024037c2cb00de34ac0ae406f800a0be42a3405380a6084c105908480d7277c002406398f60d1463140618bc64f84078830c80bf09941254059800a27bc0184053a032086481b40378f2a00dc3808786806f1e543668788806300640e88aa303860a940e7800f052a0684002818b0326092c1a880310732267cb3682cb014a1e3445883a30cc2120c24280af088200dc10e882d1066097c137906d0d5e419201bc69f024a0794646900d049e4522018c1a103162e0c01b80a5288a05740188801058e34ac04f809b05fa186c36640379706068c0c582cb058a038c09687848063062c05294450f620b1c4cb85230625006601b80a9014a006459280131686014c33a86790906035401885731a42056c0a5870124b224643d88893114e2004392840d0a5215543da807d29e500c600c801300a60f1c055806101aa11f424186790cea00c401b80a9014a2c9402c91eb00020494027405982ba03dc00980d504961d7c3c089d1059e017c02c8893100a2b340df83372b9210c40ee406180a6006400983c70062092c01b80a9164a02ac1c0891900be056c3c0870923d609bc02740538032004c01b80ab1b6209bc2544037803202ac4b287c70b423a2494684732c7650d40398031098a05a43c68d2b070e00cc0ae821b05921ab42a89179054a)))) (q (q (ReplayFast.packedGroup 6 0x19b436a88f11d2657fc23f4035823e029c4fd89ab0146016443c8028804f21fc4e8402582ea24e200ac54b0079001e004802b006a002401994e50002094c52b400180120524000817b1dda03ea000c077000e0524019802500024e2c5ed8929109a0d7c06e84d9033a00acb1a80fb06020444013853308b2570c30880570b0a25dc5ed892b11ea249c74987590b1e007c00a80ab159e09ec3358dbd075e48c43b986bf08021bb442388bb0566113406d88428003001c019802517b624a43fe8927232601dc0af8521286603ec02080e70602044401382ab0002037403184d90b0a14cc2a5921308b2005409b84eb07ea1054051806d07aa002c221874315660f040259136800350cc0208075000e0b542cb815f00661374a04854101f2012401d805d12a202ac05183a3020e29a403f88d10e3e1d0405083e3000100960af803315da0094016c0790a82018a012c075006601741a594330082263405183a3015e02ac56a866b01ce2d240058da115be30f450d8a84800f00cc01b8007001200b40bd825301f62634012402d801249040198035005601ec0168aa514fe2bb41a187cf03de249c0558e9304f62b3a016c12300564234004803300ea01740558123234e024ca1980410a96490424e88d11612133c17e82c92441001e01b803300ce2a1c4a6834300c203ec0bd8a9312a22a640298075009a2a343d0866b151e001c016801280c3019c019852100c22a4a01bc03317be019c01b806184a62a6201bcbdf129a019c0198a9305fe01d403b8a9914e212b414d86910f9e24ac47a86d113c219ac0558a8c806702240198bdf006e2a5a019c06114aa00cca484037806e49140444037930a022417f8a8315e61c6c023806101f600dc180943300ea557c02084ad15161a4412389271256464c44d88f50da2025405580a5042602440578998812b50cc073804101122bcc4c28ad30cde028c04880af1ece2b746d080c50016042c3ec408995e626140308aa90eba025407d852115d65244b2592c526a603742be852d012e2a5c0298ce50472030c441808909622b4a04bc09501f614840309491130a009204acaf315521d740308359008e2614094817b02ea00dc52a943300ea010404a8a97248200d49958123150600ac057809301d601ec2a5849d0156234456991f915b90256030817514aa50cc020898512a22bcc5548359008e0b54180881b143e014a01ac03515d65394528814917be0e345528aed16460d0c9278b30806b1ca42c9852101f605d401d842900ea16949469409095a002c286851501ba018c5798a550e2e05c40a48bdf1f1e0e348d38035121a3102047c7111a96282c2428470811705e452b4085a4820012031c76b0056037437780632866039c63b9193120e148407d802b0012507c01d83070e721694316800a80c7037429080fb0056018c1838a5706b61e6c1a3866b0156292a03cc03b251901ae0558a9e809353ec49c40338a42044a015caf10056148407d859312fe01ac0238033011e01e454a83010e3605d4529895128660524020881b154e0e2c5408247010a1d8c3f88a2500922b6a03cc03312fe01ac04a895117be49049958079154e218c0458a80812b00ac03585210665023e4bf806b06a20d944a88a528067011c015897f011e294c4a8943306a2028c05380ab01ce0e8c56880af012a1c5438d8a9517be49045098aa7150203743ae939f23f2249c56d91931b4200ca04ac08f14a600ac053897f01460e8c05780ab15a250cc073895106a2011ca0d8adb11a2368407c800b01ba0f5c25e82a2811f00ac29080fb02ea01aa015c06b15d200ac8b5408b8682079414b901a8003000404a408780020262042c00104b9020e00082d681030004082407f800204e203ec001021d01ee00083d080f3000423340778002107a03ac0011a1501ce000965c80df0004154406b80022ada033c0011511018e0008a4680c3000455c405f80021f4a02cc0010729014e0008390809f00041c940378002025a019ce95001500c6257935f0d4a41d2017c0010b610036776922502020032005c00b159100b600080bd1a15003603c8706801700c40168ac3104a2b140058a9d001a50cc07b800d006e0d640168ac30a4200bc019847506062cb4920812301d62c7a019c02d158614844cd94330082028c05583a300662d32017c037060e11d400680ab014650cc020803706b2258455e803307450036027802d001a2b0a016c0370b3200ba005d245001601ec018400b809e000401680312486010408c800b0ec600dc4a8813b0fe202944588abf009300040a78763053a1a3c154869f1bba42548f589c30756014a016c031248603dc02093cd02321d8c01b80ab014649bc024804f12a200b41d188b106a22afc34f91b70d1e44e40bd8ac3157a037441280330639012601880a30156490c0208119099e22c40274031800200dc02c8049158e053c0188d0b02ba010407b805f02ea017405580a3099e29244b0814c80bf0034018403d8e420ad4385814f02ba03dc02080a3056a1c840a78019007a0c4c0df86ea80bb19b41a380bd000d005e2568661002d00563368347002901663d58036806b000404981490156120c01a84670a01012601880490a4203ec027d1b9006d012656380010062342c01b8a9d06860124026c0ab090601d2024c001006e) (q (ReplayFast.packedGroup 6 0x3422e8013104a1c144548747112a0012009c0030002003c0a7815d00220b2c10a8763001a1174209857b008222dc2298d1b00be1484479829d0041003e0078001000647b402f8013001e00ac0018001029e05748c0876323da01cc49284dd01ba14c42b786610f32166429080b701f600242568483053a0c1c9d58087063e01540ba93ef06a2292c944866924621e446d08a4c8027000c000814f02ba46043b191ed001e01cc02087f1008a017a007c001000646040a7815d0ec60464009859712a2040c492838b01ba01bc6f7800f1b75004e0008003104a053c017400f84120a0416281ec801b104c11b8215134d001e02f91ec8007003c01580070006002400084f90e1203744e88013002a006c910800b023e003400280850292048c53f815d234e010407580e711a202ac56c8031159d006e007802b0002000c00a80070012004c1ac875d0e1227440238a930e363bd4494884d001a03ec088830105d6206c38e4013800600240098aa4801f003c00ac009002705e40bd80fb001a48fc49c400f800625e4007800d01f5003e00380470012000c552835925a224ac41a8929116a25e438b8129060e537400286270292057402080f7001e29a423a80a2801f05240ae80f70082000c4bc8951000e0024552835900a629fc09191a7015e2344584808d15b207740ef8695033e0a54abf4007800600245768043000e48fc52b400780062bb40bc80088007002429080fb02ea148407d80090006001c54c898d08fe2aaca19932b0082024c4589241150a148407d800900022094015830701022b7c00788f30156002c1a0834c801f4cac92080010126033c0328a8515be1a4c95e8009232a02bca1988250056020456a873f0fca189c00585490886056400740078006148407d800900022094015830701021c5c0038247002a478c521894d150e29c4a1984750026010405580a3151e2a3406083a2802b148407d80090002209401583070e2e001c1238081002a3e3c995924106a202bc539875d08ea19cc055800b14f23684a0d8a7a802b001c29080fb00120004412802b060e14fc0408083148a00e43ae84751246189c4d440078a4203ec0048001104a00ac183853f01020e840038015127229143ae84750ce6248c051800b0c4e047c0538da1135200a406889d8802b0004412802b0a4203ec9959241015e0054539869116f2002c6d088f31542277454f401580024cac049943300824904412802b0e2e148407d83070a7e38fc3ae8475125219cc49180ab116a002c313873b0a923684374801b00464af46ff8443001f3e3c2c9808f24de031c2b8953b059d001e001852101f60024000882500560c1c521894d150e50cc0128475001d000e29080fb00120004412802b060e020416a81110e32478c00380150b1e000c5228e3f0eba2ca449389290f2221340478da111e60bac06e8a4d14960c6498c400385aa001c00a8009075e478c000882500561c64040852101f6164c3b5801f2866039c0208025047200740018953011e03dc06e803f0fe22a7c3ab866f121a160c00589f51b422a82012c14900022094015800900a625441ed816f128e008c25681711b42002a00ec001014650cc02080e7104a00ac29080fb0ed6007c11c800300d6254c00983a302122a82001c71902220c1c29f8e3f0eba2ca49e58929125619cc31586290ffa213444d88f5001604dc0c4864905d615240288dc50db6168c40c881f095a233445c87ef0fee1bdc346807109b24cd436880030802190c0598492802b148407d8009131a11fc555895128660d04029800f8082287a003c00905aa478c29080fb000e263423f8aab12a250cc02980e7008208e450f898b0002209401587190a4203ec0888009060e14fc040801f26b20a74434886b10da0f84424888f116a1ff432482eb0e7a504409b86db0c52002c6e2808f1b424cb4479881901ba2b7c2568ad50cca112a003c0090a4203ec0008825005614fc16a91e30e3204441838081048e001c007829d077621a443688491df627b445a86491682184402b8bbb2822219a007c001104a00ac16a80090a4203ec1838719048e50cc020800f00a60a8400a80131b420074a3340158002209401582d50012148407d91e3060e1c6412394330082003c02982a1014602ac0408a1d12ce353c060896c801f00040a4895102de17242e7800f128e032450386990542268a003c00905aa478c29080fb0002209401583070102164c0278939148a00e487d8b2908ea0a843138791014e028c845808f01fe15246d088f30cee55d43bf941524c600a2000c0090066000400a8175025200143db80070bca009496a805d08fe02ac3ac8bdb0e36292c49385870cd627d45268da1001646ec35f80dc804b00540948001000a00240ba802d0065005600a924501f5005607d8007001200040278025002a00ac91280f501fa50040e79080804b0024000803300b6022a00ac0010a42294400494e50065001e00380011b3a001401980071b3a03ec0048001004e009490992d51b3a00543a281d3039a10ec0ea8afd25060b3c98f9081057201643e0813f051a01740fa4015a5aa047c3908014804f0024003807724264b5401984f901ba16146ce80fb023e1c840008027006a005602e89a9002a006402c8878806b009c25687210c4e1d1401a8347053a) (ReplayFast.packedGroup 3 0x140008003104a166404080090056148407d800d01561d8c5ef80bf00aa1c5c0ba836314823e1c348892912562de445a88f5001657442a48da10dd2168c5268017230100160019245000a003400180010232053c0ae800f230208b46dd80e1003219ec33b80a3015601043b18091018a001ca2b88a919a61b9a007c011000200340518003029e003c2c480ab1b765684112815d008204647768005012208ac95e83288023000c0a78bdf005d003e5738002801b000c0a7800102ba003c006806f05920962006c0090006053c0ae800f0592000c0a78001001e057400882cb082604640208763042a22dc3df91631a36))) (q (ReplayFast.packedGroup 2 0x1c007800b02ea003405584cf0022460433d8c5d01ba280c1158a4a8023028c0a7815d00821d8c08c82c90b1222c403e400f800a00040018119104a00ac29080fb00120c1c2c9800d0156053c0ae87631b42003c8c082c90b1236ec34f81f9044a2d2c27087b500d1003e3b18677046649e47d08df8800f) (q (ReplayFast.packedGroup 1 0x4fbc007800b245e241477d817500221a2406e8a0315aa292c546914111ee29e2008c0050002000c08c8825001200ac29080fb029e057407383070102) (ReplayFast.packedGroup 0 0x4001814f02ba039c00680ab000a148441280fb005600241838081000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40194 : (runProg 6 (evenMask 217) (s40194,get4 s40194 0) p40194).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h70 h72 h78 h84 h90 h92 h94 h110 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40194 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,Z7546,(R u1 Z3 1)⟩,⟨Z1091,Z4626,Z1091,Z1091⟩,⟨Z1807,Z5494,Z1807,Z1807⟩,⟨(R u113 Z2558 113),(R Z6542 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z182,Z3651,(R Z7644 u92 92),Z182⟩,⟨Z1190,(R (R Z4823 u8 8) u72 72),Z1190,Z1190⟩,⟨(R u70 Z1982 70),(R Z5707 u127 127),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2782 u120 120),Z6712,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u90 Z499 90),Z3849,(R Z7778 u94 94),(R u90 Z499 90)⟩,⟨Z1419,Z4932,Z1419,Z1419⟩,⟨(R u43 Z2216 43),Z6016,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u90 Z2979 90),Z6873,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R (R Z4039 u8 8) u72 72),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1603,Z5219,Z1603,Z1603⟩,⟨(R u45 Z2332 45),Z6380,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3189,Z7415,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3506,Z7573,(R u65 Z28 65)⟩,⟨(R Z1121 u6 6),(R Z4732 u127 127),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1853,Z5532,Z1853,Z1853⟩,⟨(R u113 Z2616 113),(R Z6586 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3707,Z7670,(R u65 Z239 65)⟩,⟨(R u84 Z1228 84),(R (R Z4852 u8 8) u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2035,Z5758,Z2035,Z2035⟩,⟨(R (R Z2838 u120 120) u127 127),(R Z6796 u92 92),(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩⟩,⟨⟨(R u107 Z556 107),Z3879,Z7797,(R u107 Z556 107)⟩,⟨Z1489,Z4971,Z1489,Z1489⟩,⟨(R u107 Z2237 107),Z6148,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3035 107),Z7095,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4116,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u16 Z1628 16),Z5258,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R Z2482 u110 110),Z6420,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3268,(R Z7451 u92 92),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3555,(R Z7598 u94 94),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1152,(R (R Z4770 u8 8) u72 72),Z1152,Z1152⟩,⟨Z1886,Z5564,Z1886,Z1886⟩,⟨(R u49 Z2682 49),Z6620,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z342,Z3758,Z7728,Z342⟩,⟨Z1293,(R (R Z4870 u8 8) u72 72),Z1293,Z1293⟩,⟨(R u56 Z2066 56),(R Z5837 u127 127),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2855 56),Z6816,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z3990 u8 8) u72 72),Z7833,(R (R Z616 u80 80) u92 92)⟩,⟨Z1521,Z5009,Z1521,Z1521⟩,⟨(R u107 Z2269 107),Z6296,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3079,(R Z7138 u94 94),Z3079,Z3079⟩⟩,⟨⟨Z988,Z4382,Z988,Z988⟩,⟨(R (R Z1673 u92 92) u94 94),Z5290,(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u113 Z2510 113),Z6452,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u56 Z3284 56),Z7479,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3601,Z7618,(R u65 Z125 65)⟩,⟨Z1174,(R (R Z4804 u8 8) u72 72),Z1174,Z1174⟩,⟨Z1944,Z5653,Z1944,Z1944⟩,⟨Z2734,Z6676,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z3800,(R Z7753 u92 92),(R u65 Z440 65)⟩,⟨Z1371,(R (R Z4889 u8 8) u72 72),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5974,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2928 113),(R Z6851 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z726 16),(R (R Z4014 u8 8) u72 72),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1580,Z5044,Z1580,Z1580⟩,⟨(R u45 Z2308 45),Z6336,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3139 109),Z7233,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R u84 Z1041 84) u92 92),Z4536,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1770,Z5446,Z1770,Z1770⟩,⟨(R u49 Z2526 49),Z6486,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3328,Z7508,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3473,Z7553,(R u1 Z9 1)⟩,⟨Z1096,(R Z4648 u127 127),Z1096,Z1096⟩,⟨(R u107 Z1827 107),Z5500,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2578 49),(R Z6558 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z194,Z3656,(R Z7651 u92 92),Z194⟩,⟨Z1194,(R (R Z4839 u8 8) u72 72),Z1194,Z1194⟩,⟨Z1996,Z5715,Z1996,Z1996⟩,⟨(R Z2786 u120 120),Z6742,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3860,(R Z7784 u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R Z1434 u20 20) u26 26),Z4955,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u43 Z2224 43),Z6110,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u90 Z2985 90),Z6880,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4044 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1610,Z5224,Z1610,Z1610⟩,⟨Z2382,Z6388,Z2382,Z2382⟩,⟨(R (R Z3208 u94 94) u110 110),Z7420,(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3522,Z7577,(R u65 Z34 65)⟩,⟨(R u70 Z1127 70),(R (R Z4739 u8 8) u72 72),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1863,Z5539,Z1863,Z1863⟩,⟨(R u56 Z2633 56),(R Z6594 u94 94),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3713,Z7678,(R u78 (R u70 Z291 70) 78)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4857 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2047,(R Z5782 u127 127),Z2047,Z2047⟩,⟨(R u56 Z2843 56),Z6800,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z565,Z3883,Z7803,Z565⟩,⟨Z1504,Z4977,Z1504,Z1504⟩,⟨(R u107 Z2241 107),Z6160,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3052,Z7101,Z3052,Z3052⟩⟩,⟨⟨(R Z958 u20 20),Z4212,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1636,Z5266,Z1636,Z1636⟩,⟨(R Z2486 u80 80),Z6428,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨(R u56 Z3272 56),(R Z7455 u94 94),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R Z7602 u94 94),(R u65 Z70 65)⟩,⟨Z1158,(R (R Z4775 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1890,Z5569,Z1890,Z1890⟩,⟨(R u49 Z2700 49),Z6634,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z346,Z3762,(R (R Z7736 u92 92) u94 94),Z346⟩,⟨(R u90 Z1343 90),(R (R (R Z4875 u8 8) u72 72) u127 127),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2086,(R Z5852 u127 127),Z2086,Z2086⟩,⟨(R u56 Z2859 56),Z6823,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z3995 u8 8) u72 72),Z7841,(R u109 (R u78 Z648 78) 109)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5016,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2273 107),Z6304,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3095,(R Z7142 u94 94),Z3095,Z3095⟩⟩,⟨⟨(R u84 Z1021 84),Z4410,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5300,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6460 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3309,Z7484,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,Z7624,(R u65 Z130 65)⟩,⟨Z1178,(R (R Z4808 u8 8) u72 72),Z1178,Z1178⟩,⟨Z1964,(R Z5662 u127 127),Z1964,Z1964⟩,⟨(R u56 Z2746 56),Z6684,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z463,Z3817,(R Z7763 u92 92),Z463⟩,⟨Z1382,(R (R Z4895 u8 8) u72 72),Z1382,Z1382⟩,⟨Z2176,Z5984,Z2176,Z2176⟩,⟨Z2946,(R Z6855 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z767,(R (R Z4019 u8 8) u72 72),Z767,Z767⟩,⟨Z1584,(R Z5050 u127 127),Z1584,Z1584⟩,⟨(R u109 Z2318 109),Z6346,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3153 u127 127),(R Z7253 u92 92),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z1063,Z4560,Z1063,Z1063⟩,⟨Z1775,Z5457,Z1775,Z1775⟩,⟨(R u49 Z2530 49),(R Z6498 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3351,(R Z7523 u92 92),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,Z7562,(R u65 Z20 65)⟩,⟨Z1102,Z4688,Z1102,Z1102⟩,⟨Z1837,Z5521,Z1837,Z1837⟩,⟨(R u49 Z2591 49),(R Z6568 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3675,(R Z7655 u94 94),(R u1 Z213 1)⟩,⟨Z1199,(R (R Z4843 u8 8) u72 72),Z1199,Z1199⟩,⟨Z2018,Z5722,Z2018,Z2018⟩,⟨(R u56 Z2796 56),(R Z6755 u94 94),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u43 Z522 43),Z3866,(R Z7789 u94 94),(R u43 Z522 43)⟩,⟨Z1466,Z4959,Z1466,Z1466⟩,⟨(R u107 Z2228 107),Z6120,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u90 Z2991 90),(R Z7044 u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4048 u8 8) u72 72) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1620 u127 127),Z5230,(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6404,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3234,(R Z7425 u94 94),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3534,(R Z7590 u92 92),(R u1 Z39 1)⟩,⟨Z1134,(R (R Z4743 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1873,(R Z5550 u127 127),Z1873,Z1873⟩,⟨(R u84 Z2663 84),(R Z6599 u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z320,Z3721,Z7683,Z320⟩,⟨(R Z1278 u26 26),(R (R Z4861 u8 8) u72 72),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2051,Z5794,Z2051,Z2051⟩,⟨(R u56 Z2847 56),(R Z6808 u92 92),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z579,(R (R Z3895 u8 8) u72 72),Z7810,Z579⟩,⟨Z1509,Z4997,Z1509,Z1509⟩,⟨(R u43 Z2245 43),Z6186,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3065,Z7105,Z3065,Z3065⟩⟩,⟨⟨(R u84 Z967 84),Z4244,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1640,Z5270,Z1640,Z1640⟩,⟨(R u49 Z2495 49),Z6436,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3276,(R Z7460 u94 94),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3581,Z7606,(R u1 Z91 1)⟩,⟨Z1162,(R (R Z4779 u8 8) u72 72),Z1162,Z1162⟩,⟨(R u45 Z1904 45),Z5575,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2713 113),Z6648,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z350 u72 72),Z3769,(R (R Z7740 u92 92) u94 94),(R Z350 u72 72)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R Z4880 u8 8) u72 72),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R (R Z2099 u72 72) u120 120),Z5866,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R u56 Z2864 56),(R (R Z6839 u92 92) u94 94),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4004 u8 8) u72 72),Z7845,(R u109 Z657 109)⟩,⟨Z1572,Z5026,Z1572,Z1572⟩,⟨(R u107 Z2277 107),(R Z6314 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3102 u92 92),Z7165,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u84 Z1028 84),Z4492,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5306 u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2518 113),Z6470,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7492 u94 94),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3619,Z7628,(R (R Z164 u8 8) u20 20)⟩,⟨Z1182,(R (R Z4814 u8 8) u72 72),Z1182,Z1182⟩,⟨(R Z1968 u6 6),Z5685,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2754,Z6694,Z2754,Z2754⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3827,(R Z7770 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨Z1397,(R (R (R Z4902 u8 8) u72 72) u127 127),Z1397,Z1397⟩,⟨Z2197,(R Z5996 u94 94),Z2197,Z2197⟩,⟨Z2960,Z6859,Z2960,Z2960⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4024 u8 8) u72 72),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1588,Z5208,Z1588,Z1588⟩,⟨(R u109 Z2323 109),Z6354,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3176,(R Z7264 u94 94),Z3176,Z3176⟩⟩,⟨⟨Z1068,Z4584,Z1068,Z1068⟩,⟨Z1781,Z5481,Z1781,Z1781⟩,⟨(R u113 Z2550 113),Z6514,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3359,(R Z7533 u94 94),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R Z7568 u92 92),(R u65 Z24 65)⟩,⟨Z1110,(R Z4706 u127 127),Z1110,Z1110⟩,⟨Z1849,Z5527,Z1849,Z1849⟩,⟨(R u113 Z2605 113),(R Z6578 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3683,(R Z7659 u94 94),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u56 Z1205 56),(R (R (R Z4848 u8 8) u72 72) u127 127),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2025,(R Z5746 u127 127),Z2025,Z2025⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z6784 u94 94),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨(R u107 Z547 107),Z3875,(R Z7793 u94 94),(R u107 Z547 107)⟩,⟨Z1472,(R Z4965 u127 127),Z1472,Z1472⟩,⟨(R u107 Z2233 107),(R Z6134 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3009 43),Z7077,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z906 u20 20),Z4080,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1624 u127 127),Z5248,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨Z2435,(R Z6412 u92 92),Z2435,Z2435⟩,⟨Z3264,Z7431,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3545,(R Z7594 u92 92),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1148,(R (R Z4748 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1879,Z5557,Z1879,Z1879⟩,⟨(R u84 Z2670 84),Z6608,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z325 u8 8),Z3735,(R Z7693 u92 92),(R Z325 u8 8)⟩,⟨(R u90 Z1284 90),(R (R Z4866 u8 8) u72 72),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u56 Z2057 56),(R Z5816 u127 127),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2851 56),Z6812,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z3982 u8 8) u72 72),Z7820,(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1515 u94 94),Z5003,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2249 43),Z6216,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3074,Z7114,Z3074,Z3074⟩⟩,⟨⟨(R u84 Z971 84),Z4332,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u16 Z1645 16),Z5280,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2506 113),Z6444,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3280,Z7467,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,Z7611,(R u65 Z115 65)⟩,⟨Z1166,(R (R Z4799 u8 8) u72 72),Z1166,Z1166⟩,⟨(R u109 Z1930 109),(R Z5580 u127 127),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),Z6662,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3793,(R Z7747 u92 92),(R u1 Z414 1)⟩,⟨Z1362,(R (R Z4884 u8 8) u72 72),Z1362,Z1362⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5903,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u49 Z2898 49),(R Z6844 u92 92),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4009 u8 8) u72 72),Z7849,(R u109 Z664 109)⟩,⟨Z1576,(R Z5035 u127 127),Z1576,Z1576⟩,⟨(R u45 Z2300 45),Z6326,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u45 Z3108 45),Z7223,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R u84 Z1037 84) u92 92),(R Z4512 u127 127),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1754,Z5421,Z1754,Z1754⟩,⟨Z2522,Z6478,Z2522,Z2522⟩,⟨Z3320,Z7497,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3637,Z7638,(R u84 Z175 84)⟩,⟨Z1186,(R (R Z4818 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1975,Z5699,Z1975,Z1975⟩,⟨Z2777,Z6702,Z2777,Z2777⟩⟩,⟨⟨(R u78 Z492 78),Z3831,(R Z7774 u94 94),(R u78 Z492 78)⟩,⟨(R Z1408 u92 92),Z4925,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2204 u110 110),Z6007,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R Z2972 u26 26),Z6869,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4030 u8 8) u72 72),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1592,Z5214,Z1592,Z1592⟩,⟨(R u109 Z2327 109),(R Z6368 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3182,(R Z7402 u94 94),Z3182,Z3182⟩⟩,⟨⟨Z1077,Z4604,Z1077,Z1077⟩,⟨(R u43 Z1792 43),Z5486,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2554 113),(R (R Z6534 u92 92) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3413,(R Z7538 u94 94),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3464,Z7547,(R u1 Z4 1)⟩,⟨Z1093,Z4628,Z1093,Z1093⟩,⟨(R u107 Z1815 107),Z5496,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2574,(R Z6546 u92 92),Z2574,Z2574⟩⟩,⟨⟨(R u84 Z183 84),Z3652,(R Z7647 u92 92),(R u84 Z183 84)⟩,⟨Z1191,(R (R Z4824 u8 8) u72 72),Z1191,Z1191⟩,⟨(R u70 Z1985 70),Z5711,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2783 u120 120),Z6735,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u90 Z501 90),Z3854,(R Z7781 u94 94),(R u90 Z501 90)⟩,⟨Z1420,Z4934,Z1420,Z1420⟩,⟨(R u43 Z2217 43),Z6020,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u90 Z2982 90),Z6874,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4040 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,Z5220,Z1604,Z1604⟩,⟨(R u45 Z2334 45),Z6382,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3195,Z7417,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3517,Z7574,(R u65 Z29 65)⟩,⟨Z1122,(R (R Z4734 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1856,Z5533,Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R Z6588 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3708,Z7673,(R u78 (R u70 Z281 70) 78)⟩,⟨Z1229,(R (R Z4853 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2043,Z5771,Z2043,Z2043⟩,⟨(R Z2839 u127 127),(R Z6797 u94 94),(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨(R u107 Z557 107),Z3880,Z7798,(R u107 Z557 107)⟩,⟨Z1490,Z4973,Z1490,Z1490⟩,⟨(R u107 Z2238 107),Z6152,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3041 107),(R Z7097 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z4120 u127 127),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1630,Z5261,Z1630,Z1630⟩,⟨(R (R Z2483 u80 80) u110 110),Z6422,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨(R u56 Z3269 56),(R Z7452 u92 92),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3557,(R Z7599 u94 94),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1153,(R (R Z4772 u8 8) u72 72),Z1153,Z1153⟩,⟨Z1887,(R Z5565 u127 127),Z1887,Z1887⟩,⟨(R u49 Z2687 49),Z6624,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z343,Z3759,(R (R Z7733 u92 92) u94 94),Z343⟩,⟨Z1306,(R (R Z4871 u8 8) u72 72),Z1306,Z1306⟩,⟨Z2076,(R Z5842 u127 127),Z2076,Z2076⟩,⟨(R u56 Z2856 56),Z6817,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z3991 u8 8) u72 72),Z7834,(R (R Z617 u80 80) u92 92)⟩,⟨Z1523,Z5010,Z1523,Z1523⟩,⟨(R u107 Z2270 107),Z6298,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3083,(R Z7139 u94 94),Z3083,Z3083⟩⟩,⟨⟨(R u84 Z1016 84),Z4384,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z5293,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2511 113),(R Z6454 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3302,Z7480,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3602,Z7619,(R u65 Z126 65)⟩,⟨Z1175,(R (R Z4805 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1949,Z5658,Z1949,Z1949⟩,⟨(R u56 Z2736 56),Z6678,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u65 Z449 65),Z3806,(R Z7754 u92 92),(R u65 Z449 65)⟩,⟨Z1374,(R (R Z4891 u8 8) u72 72),Z1374,Z1374⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5976,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2930 113),(R Z6852 u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4015 u8 8) u72 72),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1581,(R Z5046 u127 127),Z1581,Z1581⟩,⟨(R u45 Z2309 45),Z6338,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3141 109),Z7234,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z1042,Z4548,Z1042,Z1042⟩,⟨Z1771,Z5447,Z1771,Z1771⟩,⟨(R u49 Z2527 49),Z6488,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3333,Z7509,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,Z7555,(R u1 Z12 1)⟩,⟨Z1097,Z4656,Z1097,Z1097⟩,⟨(R u107 Z1828 107),(R Z5502 u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2579 49),(R Z6560 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3658,(R Z7652 u94 94),(R u1 Z206 1)⟩,⟨Z1196,(R (R Z4840 u8 8) u72 72),Z1196,Z1196⟩,⟨Z2003,(R Z5716 u127 127),Z2003,Z2003⟩,⟨Z2787,Z6745,Z2787,Z2787⟩⟩,⟨⟨(R u90 Z505 90),Z3861,(R Z7786 u94 94),(R u90 Z505 90)⟩,⟨(R (R Z1435 u20 20) u26 26),Z4956,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u43 Z2225 43),Z6112,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u90 Z2987 90),Z6883,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4045 u8 8) u72 72) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1612,Z5225,Z1612,Z1612⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6392,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3209 u94 94) u110 110),Z7421,(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨Z35,Z3524,Z7584,Z35⟩,⟨Z1128,(R (R Z4740 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1864,(R Z5541 u127 127),Z1864,Z1864⟩,⟨(R u56 Z2639 56),(R Z6596 u94 94),(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3716,Z7679,(R u78 (R u70 Z293 70) 78)⟩,⟨Z1254,(R (R (R Z4858 u8 8) u72 72) u127 127),Z1254,Z1254⟩,⟨Z2048,Z5786,Z2048,Z2048⟩,⟨(R u56 Z2844 56),Z6801,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u16 Z571 16),Z3884,Z7804,(R u16 Z571 16)⟩,⟨Z1505,(R Z4978 u127 127),Z1505,Z1505⟩,⟨Z2242,Z6168,Z2242,Z2242⟩,⟨Z3056,Z7102,Z3056,Z3056⟩⟩,⟨⟨(R Z959 u20 20),Z4232,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u16 Z1637 16),(R Z5267 u127 127),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2490 49),Z6430,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u56 Z3273 56),(R Z7456 u94 94),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,(R Z7603 u94 94),(R u65 Z71 65)⟩,⟨Z1159,(R (R Z4776 u8 8) u72 72),Z1159,Z1159⟩,⟨(R u45 Z1892 45),Z5570,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2705,Z6638,Z2705,Z2705⟩⟩,⟨⟨(R Z347 u72 72),Z3763,(R (R Z7737 u92 92) u94 94),(R Z347 u72 72)⟩,⟨(R u90 Z1353 90),(R (R Z4876 u8 8) u72 72),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2096 u120 120),Z5854,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u56 Z2860 56),Z6825,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z3996 u8 8) u72 72),Z7842,(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1541 u26 26),Z5018,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u107 Z2274 107),Z6308,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3099,(R Z7143 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u84 Z1022 84),Z4412,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5302 u127 127),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2515 113),Z6464,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3311 u120 120) u127 127),Z7485,(R (R Z3311 u120 120) u127 127),(R (R Z3311 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨Z139,Z3615,Z7625,Z139⟩,⟨Z1179,(R (R Z4810 u8 8) u72 72),Z1179,Z1179⟩,⟨(R Z1965 u6 6),(R Z5671 u127 127),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u56 Z2748 56),Z6688,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z474,Z3818,(R Z7764 u92 92),Z474⟩,⟨Z1383,(R (R Z4896 u8 8) u72 72),Z1383,Z1383⟩,⟨Z2177,Z5986,Z2177,Z2177⟩,⟨Z2949,Z6856,Z2949,Z2949⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4020 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1585,Z5054,Z1585,Z1585⟩,⟨(R u109 Z2320 109),Z6348,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,(R Z7257 u94 94),Z3158,Z3158⟩⟩,⟨⟨Z1064,Z4568,Z1064,Z1064⟩,⟨Z1778,Z5461,Z1778,Z1778⟩,⟨(R u49 Z2531 49),(R Z6500 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3352,(R Z7525 u92 92),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,Z7564,(R u65 Z21 65)⟩,⟨Z1104,(R Z4692 u127 127),Z1104,Z1104⟩,⟨Z1840,Z5522,Z1840,Z1840⟩,⟨(R u113 Z2602 113),(R Z6572 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3677,(R Z7656 u94 94),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1200,(R (R Z4844 u8 8) u72 72),Z1200,Z1200⟩,⟨Z2020,Z5733,Z2020,Z2020⟩,⟨(R u56 Z2797 56),Z6758,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u43 Z531 43),Z3868,(R Z7790 u94 94),(R u43 Z531 43)⟩,⟨Z1467,Z4960,Z1467,Z1467⟩,⟨(R u107 Z2229 107),Z6122,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2993,Z7069,Z2993,Z2993⟩⟩,⟨⟨Z883,Z4056,Z883,Z883⟩,⟨(R Z1621 u127 127),Z5233,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6406,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3235,Z7428,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3536,(R Z7591 u92 92),(R u1 Z43 1)⟩,⟨(R u70 Z1137 70),(R (R Z4744 u8 8) u72 72),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1875,Z5551,Z1875,Z1875⟩,⟨(R u84 Z2664 84),(R Z6600 u94 94),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z321 u8 8),Z3722,Z7684,(R Z321 u8 8)⟩,⟨(R Z1279 u26 26),(R (R Z4862 u8 8) u72 72),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u56 Z2052 56),(R Z5806 u127 127),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2848 56),(R Z6809 u94 94),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z3974 u8 8) u72 72),Z7813,(R u16 Z582 16)⟩,⟨Z1510,Z4999,Z1510,Z1510⟩,⟨(R u43 Z2246 43),Z6188,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3067,(R Z7109 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u84 Z968 84),Z4246,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u16 Z1641 16),Z5271,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2496 49),Z6438,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3277,Z7462,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3582,Z7607,(R u1 Z100 1)⟩,⟨Z1163,(R (R Z4781 u8 8) u72 72),Z1163,Z1163⟩,⟨(R u109 Z1918 109),(R Z5576 u127 127),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2714 113),Z6654,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z351 u72 72),Z3771,(R Z7743 u92 92),(R Z351 u72 72)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R Z4881 u8 8) u72 72),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R (R Z2100 u72 72) u120 120),(R Z5867 u127 127),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R u56 Z2865 56),(R Z6840 u92 92),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4006 u8 8) u72 72),Z7846,(R u109 Z659 109)⟩,⟨Z1573,(R Z5028 u127 127),Z1573,Z1573⟩,⟨(R u107 Z2278 107),(R Z6316 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3103 u92 92),Z7215,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u84 Z1031 84),Z4496,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5312 u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2519 113),Z6472,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7494,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3620,Z7629,(R Z165 u20 20)⟩,⟨Z1183,(R (R Z4815 u8 8) u72 72),Z1183,Z1183⟩,⟨(R Z1969 u6 6),(R Z5686 u127 127),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2759,Z6696,Z2759,Z2759⟩⟩,⟨⟨(R u78 Z486 78),Z3828,(R Z7771 u94 94),(R u78 Z486 78)⟩,⟨Z1398,(R (R (R Z4903 u8 8) u72 72) u127 127),Z1398,Z1398⟩,⟨Z2201,Z6000,Z2201,Z2201⟩,⟨Z2963,Z6860,Z2963,Z2963⟩⟩,⟨⟨Z776,(R (R Z4026 u8 8) u72 72),Z776,Z776⟩,⟨Z1589,Z5210,Z1589,Z1589⟩,⟨(R u109 Z2324 109),Z6356,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3179,Z7283,Z3179,Z3179⟩⟩,⟨⟨Z1070,(R Z4588 u127 127),Z1070,Z1070⟩,⟨Z1782,Z5482,Z1782,Z1782⟩,⟨(R u113 Z2551 113),Z6518,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3382,(R Z7534 u94 94),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R Z7569 u94 94),(R u65 Z25 65)⟩,⟨Z1113,(R Z4708 u127 127),Z1113,Z1113⟩,⟨Z1850,Z5529,Z1850,Z1850⟩,⟨(R u113 Z2612 113),(R Z6580 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3684,Z7660,(R u65 Z231 65)⟩,⟨(R u56 Z1210 56),(R (R Z4849 u8 8) u72 72),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2026,Z5750,Z2026,Z2026⟩,⟨(R (R Z2835 u120 120) u127 127),Z6787,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u107 Z548 107),Z3876,(R Z7794 u94 94),(R u107 Z548 107)⟩,⟨Z1475,Z4968,Z1475,Z1475⟩,⟨(R u107 Z2234 107),(R Z6136 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3018 43),Z7078,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z4086,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1625,Z5251,Z1625,Z1625⟩,⟨(R u16 Z2455 16),(R Z6414 u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3265,Z7433,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3546,(R Z7595 u92 92),(R u65 Z63 65)⟩,⟨Z1149,(R (R Z4749 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1882,(R Z5558 u127 127),Z1882,Z1882⟩,⟨(R u84 Z2674 84),Z6612,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z326,Z3737,(R Z7701 u94 94),Z326⟩,⟨(R u90 Z1286 90),(R (R (R Z4867 u8 8) u72 72) u127 127),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2060,Z5830,Z2060,Z2060⟩,⟨(R u56 Z2852 56),Z6813,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z3983 u8 8) u72 72),Z7825,(R Z613 u80 80)⟩,⟨(R Z1516 u94 94),Z5004,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u43 Z2250 43),Z6218,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3075,Z7115,Z3075,Z3075⟩⟩,⟨⟨(R u84 Z972 84),Z4340,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1647,Z5282,Z1647,Z1647⟩,⟨(R u113 Z2507 113),Z6446,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u56 Z3281 56),Z7475,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,Z7613,(R u65 Z116 65)⟩,⟨Z1167,(R (R Z4801 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u109 Z1931 109),Z5584,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),Z6664,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3794,(R Z7748 u92 92),(R u1 Z423 1)⟩,⟨Z1365,(R (R Z4886 u8 8) u72 72),Z1365,Z1365⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5960,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u49 Z2902 49),(R Z6848 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4010 u8 8) u72 72),Z7851,(R u78 (R u70 Z702 70) 78)⟩,⟨Z1577,Z5037,Z1577,Z1577⟩,⟨(R u45 Z2301 45),Z6328,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3115 45),(R Z7228 u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u84 Z1038 84),Z4516,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1755,Z5426,Z1755,Z1755⟩,⟨(R u49 Z2523 49),Z6480,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3322,(R Z7502 u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z176,Z3639,Z7639,Z176⟩,⟨Z1187,(R (R Z4819 u8 8) u72 72),Z1187,Z1187⟩,⟨(R u70 Z1976 70),Z5700,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2778,Z6704,Z2778,Z2778⟩⟩,⟨⟨(R u78 Z496 78),Z3842,(R Z7775 u94 94),(R u78 Z496 78)⟩,⟨(R Z1409 u92 92),Z4928,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2206 u110 110),Z6008,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2973,Z6870,Z2973,Z2973⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4031 u8 8) u72 72),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1599,Z5215,Z1599,Z1599⟩,⟨(R (R u109 Z2328 109) u110 110),Z6372,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3184,Z7411,Z3184,Z3184⟩⟩,⟨⟨Z1082,Z4612,Z1082,Z1082⟩,⟨(R u43 Z1793 43),(R Z5487 u127 127),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2555 113),(R (R Z6536 u92 92) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3417,Z7541,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,Z7548,(R u1 Z5 1)⟩,⟨Z1094,Z4640,Z1094,Z1094⟩,⟨(R u107 Z1818 107),Z5497,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,(R Z6550 u92 92),Z2575,Z2575⟩⟩,⟨⟨(R u84 Z187 84),Z3653,(R Z7648 u92 92),(R u84 Z187 84)⟩,⟨Z1192,(R (R (R Z4825 u8 8) u72 72) u127 127),Z1192,Z1192⟩,⟨(R u70 Z1988 70),Z5712,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2784 u120 120),(R Z6739 u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3858,(R Z7782 u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1423,Z4935,Z1423,Z1423⟩,⟨(R u43 Z2222 43),Z6022,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2983,Z6878,Z2983,Z2983⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4042 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,(R Z5221 u127 127),Z1606,Z1606⟩,⟨(R u45 Z2335 45),Z6384,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3205 u110 110),Z7418,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3519,Z7575,(R u65 Z30 65)⟩,⟨(R u70 Z1124 70),(R (R Z4736 u8 8) u72 72),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1858,Z5536,Z1858,Z1858⟩,⟨Z2626,(R Z6590 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3710,Z7674,(R u78 (R u70 Z282 70) 78)⟩,⟨(R u84 Z1232 84),(R (R Z4854 u8 8) u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2044,Z5780,Z2044,Z2044⟩,⟨(R u56 Z2841 56),Z6798,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u107 Z558 107),Z3881,Z7799,(R u107 Z558 107)⟩,⟨Z1492,Z4974,Z1492,Z1492⟩,⟨(R u107 Z2239 107),Z6154,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3045 107),(R Z7098 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z936,Z4206,Z936,Z936⟩,⟨(R u16 Z1631 16),Z5262,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6424,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3270,(R Z7453 u94 94),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3559,(R Z7600 u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1154,(R (R Z4773 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1888,Z5566,Z1888,Z1888⟩,⟨(R u49 Z2688 49),Z6628,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z344,Z3760,(R (R Z7734 u92 92) u94 94),Z344⟩,⟨(R u90 Z1341 90),(R (R Z4873 u8 8) u72 72),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2077,Z5844,Z2077,Z2077⟩,⟨(R u56 Z2857 56),(R Z6819 u92 92),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z618,(R (R Z3992 u8 8) u72 72),Z7836,Z618⟩,⟨Z1528,(R Z5011 u127 127),Z1528,Z1528⟩,⟨(R u107 Z2271 107),Z6300,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3089,(R Z7140 u94 94),Z3089,Z3089⟩⟩,⟨⟨(R u84 Z1018 84),Z4398,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5297 u127 127),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2512 113),(R Z6456 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3303,Z7482,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3604,Z7622,(R u65 Z127 65)⟩,⟨Z1176,(R (R Z4806 u8 8) u72 72),Z1176,Z1176⟩,⟨Z1955,Z5660,Z1955,Z1955⟩,⟨(R u56 Z2737 56),Z6680,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z455,Z3811,(R Z7755 u92 92),Z455⟩,⟨Z1377,(R (R Z4892 u8 8) u72 72),Z1377,Z1377⟩,⟨Z2155,Z5978,Z2155,Z2155⟩,⟨(R u113 Z2937 113),(R Z6853 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z750,(R (R Z4016 u8 8) u72 72),Z750,Z750⟩,⟨Z1582,Z5048,Z1582,Z1582⟩,⟨(R u45 Z2311 45),Z6340,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3150 109),Z7235,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1044,(R Z4552 u127 127),Z1044,Z1044⟩,⟨Z1772,Z5451,Z1772,Z1772⟩,⟨(R u49 Z2528 49),Z6490,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3337,Z7518,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,Z7556,(R u1 Z18 1)⟩,⟨Z1099,Z4676,Z1099,Z1099⟩,⟨(R u107 Z1830 107),(R Z5507 u127 127),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2588 49),(R Z6565 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3671,(R Z7653 u94 94),(R u1 Z207 1)⟩,⟨Z1197,(R (R Z4841 u8 8) u72 72),Z1197,Z1197⟩,⟨Z2006,Z5718,Z2006,Z2006⟩,⟨(R u56 Z2789 56),Z6751,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z512,Z3862,(R Z7787 u94 94),Z512⟩,⟨(R (R Z1437 u20 20) u26 26),Z4957,(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨(R u107 Z2226 107),Z6116,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u90 Z2988 90),Z7040,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4046 u8 8) u72 72) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1615,Z5227,Z1615,Z1615⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6394,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3210 u94 94) u110 110),Z7422,(R (R Z3210 u94 94) u110 110),(R (R Z3210 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3527,(R (R Z7588 u92 92) u94 94),(R u1 Z37 1)⟩,⟨(R u70 Z1131 70),(R (R Z4741 u8 8) u72 72),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1866,Z5544,Z1866,Z1866⟩,⟨(R u56 Z2645 56),(R Z6597 u94 94),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3718,Z7681,(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1275 u26 26),(R (R Z4859 u8 8) u72 72),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2049,(R Z5787 u127 127),Z2049,Z2049⟩,⟨(R u56 Z2845 56),Z6802,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u16 Z576 16),Z3885,Z7806,(R u16 Z576 16)⟩,⟨Z1506,Z4993,Z1506,Z1506⟩,⟨(R u43 Z2243 43),Z6182,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3061,Z7103,Z3061,Z3061⟩⟩,⟨⟨(R Z960 u20 20),Z4234,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1638,Z5268,Z1638,Z1638⟩,⟨(R u49 Z2491 49),Z6432,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3274,(R Z7457 u94 94),Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z88,Z3575,(R Z7604 u94 94),Z88⟩,⟨Z1160,(R (R Z4777 u8 8) u72 72),Z1160,Z1160⟩,⟨(R u45 Z1898 45),Z5572,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2708 113),Z6640,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3765,(R (R Z7738 u92 92) u94 94),(R Z348 u72 72)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R Z4877 u8 8) u72 72),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R Z2097 u72 72),(R Z5856 u127 127),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u56 Z2861 56),Z6826,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4002 u8 8) u72 72),Z7843,(R u109 (R u78 Z653 78) 109)⟩,⟨(R (R Z1542 u14 14) u26 26),Z5021,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u107 Z2275 107),(R Z6310 u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3100 u92 92),(R Z7144 u94 94),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4420 u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5304,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2516 113),Z6466,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3312 u120 120) u127 127),Z7489,(R (R Z3312 u120 120) u127 127),(R (R Z3312 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨Z141,Z3616,Z7626,Z141⟩,⟨Z1180,(R (R Z4811 u8 8) u72 72),Z1180,Z1180⟩,⟨(R Z1966 u6 6),(R Z5679 u127 127),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u56 Z2749 56),Z6690,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3823,(R Z7765 u92 92),(R (R Z480 u14 14) u26 26)⟩,⟨Z1385,(R (R (R Z4897 u8 8) u72 72) u127 127),Z1385,Z1385⟩,⟨Z2178,(R Z5990 u92 92),Z2178,Z2178⟩,⟨Z2952,Z6857,Z2952,Z2952⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4022 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1586,(R Z5055 u127 127),Z1586,Z1586⟩,⟨(R u109 Z2321 109),Z6350,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3171,(R Z7260 u94 94),Z3171,Z3171⟩⟩,⟨⟨Z1065,Z4572,Z1065,Z1065⟩,⟨Z1779,(R Z5463 u127 127),Z1779,Z1779⟩,⟨(R u49 Z2532 49),Z6506,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3355,(R Z7527 u92 92),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,Z7565,(R u65 Z22 65)⟩,⟨Z1106,Z4700,Z1106,Z1106⟩,⟨Z1841,Z5523,Z1841,Z1841⟩,⟨(R u113 Z2603 113),(R Z6574 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3680,(R Z7657 u94 94),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1201,(R (R Z4846 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2021,Z5744,Z2021,Z2021⟩,⟨Z2807,Z6760,Z2807,Z2807⟩⟩,⟨⟨(R u107 Z542 107),Z3873,(R Z7791 u94 94),(R u107 Z542 107)⟩,⟨Z1468,Z4963,Z1468,Z1468⟩,⟨(R u107 Z2230 107),Z6124,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2999,(R Z7073 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),Z4064,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R Z1622 u127 127),(R Z5234 u127 127),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6408,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3236,Z7429,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,(R Z7592 u92 92),(R u1 Z44 1)⟩,⟨(R u70 Z1140 70),(R (R Z4745 u8 8) u72 72),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1876,Z5553,Z1876,Z1876⟩,⟨Z2668,Z6604,Z2668,Z2668⟩⟩,⟨⟨(R Z323 u8 8),Z3724,Z7686,(R Z323 u8 8)⟩,⟨(R u90 Z1281 90),(R (R Z4863 u8 8) u72 72),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2054,(R Z5810 u127 127),Z2054,Z2054⟩,⟨(R u56 Z2849 56),Z6810,(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z3975 u8 8) u72 72),Z7815,(R u16 Z584 16)⟩,⟨(R Z1513 u94 94),Z5000,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2247 43),(R Z6198 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3070,Z7111,Z3070,Z3070⟩⟩,⟨⟨(R u84 Z969 84),Z4248,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u16 Z1642 16),Z5272,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2499 49),Z6440,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u56 Z3278 56),Z7464,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3585,Z7608,(R u1 Z101 1)⟩,⟨Z1164,(R (R Z4782 u8 8) u72 72),Z1164,Z1164⟩,⟨(R u109 Z1924 109),Z5578,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2718 113),Z6658,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z352,Z3773,(R Z7744 u92 92),Z352⟩,⟨Z1360,(R (R (R Z4882 u8 8) u72 72) u127 127),Z1360,Z1360⟩,⟨(R (R Z2101 u72 72) u120 120),(R Z5868 u127 127),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R u56 Z2866 56),(R Z6841 u92 92),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4007 u8 8) u72 72),Z7847,(R u109 Z660 109)⟩,⟨Z1574,Z5031,Z1574,Z1574⟩,⟨Z2294,Z6320,Z2294,Z2294⟩,⟨(R Z3104 u92 92),(R Z7217 u92 92),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u84 Z1034 84),Z4504,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1731,Z5419,Z1731,Z1731⟩,⟨(R u113 Z2520 113),Z6474,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3316 u120 120),Z7495,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3632,Z7631,(R (R Z166 u8 8) u20 20)⟩,⟨Z1184,(R (R Z4816 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1972,(R Z5692 u127 127),Z1972,Z1972⟩,⟨Z2768,Z6698,Z2768,Z2768⟩⟩,⟨⟨(R u90 Z488 90),Z3829,(R Z7772 u94 94),(R u90 Z488 90)⟩,⟨Z1399,Z4922,Z1399,Z1399⟩,⟨(R Z2202 u110 110),Z6005,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z2968 u26 26),Z6863,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4028 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1590,Z5211,Z1590,Z1590⟩,⟨(R u109 Z2325 109),(R Z6364 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3180,Z7287,Z3180,Z3180⟩⟩,⟨⟨Z1072,Z4592,Z1072,Z1072⟩,⟨Z1784,Z5483,Z1784,Z1784⟩,⟨(R u113 Z2552 113),Z6520,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3385,(R Z7535 u94 94),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,Z7570,(R u65 Z26 65)⟩,⟨(R Z1118 u6 6),Z4724,(R Z1118 u6 6),(R Z1118 u6 6)⟩,⟨Z1851,Z5530,Z1851,Z1851⟩,⟨(R u113 Z2613 113),(R Z6582 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3686,Z7665,(R u65 Z232 65)⟩,⟨(R u56 Z1216 56),(R (R Z4850 u8 8) u72 72),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2029,(R Z5751 u127 127),Z2029,Z2029⟩,⟨(R Z2836 u120 120),Z6789,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u107 Z551 107),Z3877,(R Z7795 u94 94),(R u107 Z551 107)⟩,⟨Z1477,Z4969,Z1477,Z1477⟩,⟨(R u107 Z2235 107),Z6140,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3028 107),Z7079,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z908 u26 26),Z4100,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1626,Z5253,Z1626,Z1626⟩,⟨Z2456,(R Z6416 u94 94),Z2456,Z2456⟩,⟨(R u56 Z3266 56),(R (R Z7444 u92 92) u94 94),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,(R Z7596 u92 92),(R u65 Z64 65)⟩,⟨Z1150,(R (R (R Z4750 u8 8) u72 72) u127 127),Z1150,Z1150⟩,⟨Z1884,Z5560,Z1884,Z1884⟩,⟨(R Z2675 u120 120),Z6614,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z340,Z3739,(R Z7704 u94 94),Z340⟩,⟨(R u90 Z1287 90),(R (R Z4868 u8 8) u72 72),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u56 Z2061 56),(R Z5831 u127 127),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2853 56),Z6814,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z3984 u8 8) u72 72),Z7829,(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1517 u94 94),Z5006,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2251 43),Z6220,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3077,Z7116,Z3077,Z3077⟩⟩,⟨⟨Z979,Z4342,Z979,Z979⟩,⟨Z1660,Z5287,Z1660,Z1660⟩,⟨(R u113 Z2508 113),Z6448,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u56 Z3282 56),Z7477,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3596,Z7614,(R u65 Z117 65)⟩,⟨Z1168,(R (R Z4802 u8 8) u72 72),Z1168,Z1168⟩,⟨Z1939,(R Z5585 u127 127),Z1939,Z1939⟩,⟨(R u113 Z2726 113),Z6670,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3797,(R Z7750 u92 92),(R u65 Z434 65)⟩,⟨Z1368,(R (R Z4887 u8 8) u72 72),Z1368,Z1368⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5964,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2921 113),(R Z6849 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R Z4011 u8 8) u72 72),Z7852,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1578,(R Z5041 u127 127),Z1578,Z1578⟩,⟨(R u45 Z2306 45),Z6332,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3121 45),(R Z7229 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R u84 Z1039 84) u92 92),Z4520,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1756,(R Z5430 u127 127),Z1756,Z1756⟩,⟨(R u49 Z2524 49),Z6482,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,(R Z7503 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3641,Z7640,(R u84 Z177 84)⟩,⟨Z1188,(R (R Z4820 u8 8) u72 72),Z1188,Z1188⟩,⟨(R u70 Z1979 70),(R Z5701 u127 127),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2780,Z6705,Z2780,Z2780⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3843,(R Z7776 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨(R Z1410 u92 92),Z4929,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2212 43),Z6012,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u90 Z2976 90),Z6871,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u16 (R Z800 u14 14) 16),(R (R Z4032 u8 8) u72 72),(R u16 (R Z800 u14 14) 16),(R u16 (R Z800 u14 14) 16)⟩,⟨Z1600,Z5216,Z1600,Z1600⟩,⟨(R u45 Z2330 45),Z6374,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3185,(R Z7413 u92 92),Z3185,Z3185⟩⟩,⟨⟨Z1089,Z4616,Z1089,Z1089⟩,⟨(R u43 Z1801 43),Z5488,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2556 113),(R Z6538 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3434,Z7542,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3472,Z7552,(R u1 Z8 1)⟩,⟨Z1095,Z4644,Z1095,Z1095⟩,⟨(R u107 Z1819 107),(R Z5498 u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),(R Z6554 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3654,(R Z7649 u92 92),(R Z189 u72 72)⟩,⟨Z1193,(R (R Z4838 u8 8) u72 72),Z1193,Z1193⟩,⟨(R Z1990 u110 110),Z5714,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2785,Z6740,Z2785,Z2785⟩⟩,⟨⟨(R u78 Z503 78),Z3859,(R Z7783 u94 94),(R u78 Z503 78)⟩,⟨Z1432,(R Z4936 u127 127),Z1432,Z1432⟩,⟨(R u43 Z2223 43),Z6024,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2984,Z6879,Z2984,Z2984⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4043 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1609,Z5223,Z1609,Z1609⟩,⟨(R u45 Z2337 45),Z6386,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3207 u94 94) u110 110),Z7419,(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,Z7576,(R u65 Z32 65)⟩,⟨Z1125,(R (R Z4737 u8 8) u72 72),Z1125,Z1125⟩,⟨Z1862,Z5537,Z1862,Z1862⟩,⟨Z2628,(R Z6592 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3712,Z7675,(R u78 (R u70 Z290 70) 78)⟩,⟨(R u84 Z1238 84),(R (R Z4856 u8 8) u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2046,Z5781,Z2046,Z2046⟩,⟨(R u56 Z2842 56),Z6799,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z559,Z3882,Z7801,Z559⟩,⟨Z1503,Z4976,Z1503,Z1503⟩,⟨(R u107 Z2240 107),Z6156,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3047 u127 127),Z7100,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R Z957 u20 20),Z4208,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u16 Z1633 16),Z5263,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6426,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3271,(R Z7454 u94 94),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3560,(R Z7601 u94 94),(R u65 Z69 65)⟩,⟨Z1155,(R (R Z4774 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1889,Z5567,Z1889,Z1889⟩,⟨(R u49 Z2694 49),Z6630,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z345,Z3761,(R (R Z7735 u92 92) u94 94),Z345⟩,⟨(R u90 Z1342 90),(R (R Z4874 u8 8) u72 72),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2080,(R Z5846 u127 127),Z2080,Z2080⟩,⟨(R u56 Z2858 56),(R Z6820 u94 94),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z3994 u8 8) u72 72),Z7837,(R u45 Z634 45)⟩,⟨Z1534,Z5013,Z1534,Z1534⟩,⟨(R u107 Z2272 107),Z6302,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3090,(R Z7141 u94 94),Z3090,Z3090⟩⟩,⟨⟨(R u84 Z1019 84),Z4400,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),Z5298,(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2513 113),(R Z6458 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3306,Z7483,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,Z7623,(R u65 Z128 65)⟩,⟨Z1177,(R (R Z4807 u8 8) u72 72),Z1177,Z1177⟩,⟨Z1960,Z5661,Z1960,Z1960⟩,⟨(R u56 Z2745 56),Z6682,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z459,Z3813,(R Z7759 u92 92),Z459⟩,⟨Z1381,(R (R (R Z4893 u8 8) u72 72) u127 127),Z1381,Z1381⟩,⟨Z2175,Z5980,Z2175,Z2175⟩,⟨Z2942,(R Z6854 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z764,(R (R Z4018 u8 8) u72 72),Z764,Z764⟩,⟨Z1583,Z5049,Z1583,Z1583⟩,⟨(R u45 Z2312 45),Z6344,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3151 109),(R (R Z7248 u92 92) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1051,Z4556,Z1051,Z1051⟩,⟨Z1774,(R Z5453 u127 127),Z1774,Z1774⟩,⟨(R u49 Z2529 49),Z6492,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3341,(R (R Z7522 u92 92) u94 94),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,Z7557,(R u65 Z19 65)⟩,⟨Z1100,Z4684,Z1100,Z1100⟩,⟨Z1833,(R Z5508 u127 127),Z1833,Z1833⟩,⟨(R u49 Z2590 49),(R Z6566 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3672,(R Z7654 u94 94),(R u1 Z211 1)⟩,⟨Z1198,(R (R Z4842 u8 8) u72 72),Z1198,Z1198⟩,⟨Z2017,Z5720,Z2017,Z2017⟩,⟨(R u56 Z2795 56),Z6752,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u43 Z519 43),Z3863,(R Z7788 u94 94),(R u43 Z519 43)⟩,⟨(R (R Z1439 u20 20) u26 26),Z4958,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u107 Z2227 107),Z6118,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u90 Z2990 90),Z7041,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4047 u8 8) u72 72) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1619,Z5228,Z1619,Z1619⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6402,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3232,(R Z7424 u92 92),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3528,(R Z7589 u92 92),(R u1 Z38 1)⟩,⟨(R u70 Z1133 70),(R (R Z4742 u8 8) u72 72),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1869,Z5546,Z1869,Z1869⟩,⟨(R Z2652 u20 20),(R Z6598 u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z300,Z3719,Z7682,Z300⟩,⟨(R Z1276 u26 26),(R (R Z4860 u8 8) u72 72),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2050,(R Z5788 u127 127),Z2050,Z2050⟩,⟨(R u56 Z2846 56),Z6806,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u16 Z577 16),Z3886,Z7808,(R u16 Z577 16)⟩,⟨Z1507,Z4994,Z1507,Z1507⟩,⟨(R u43 Z2244 43),Z6184,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3063,Z7104,Z3063,Z3063⟩⟩,⟨⟨Z962,Z4236,Z962,Z962⟩,⟨(R u16 Z1639 16),Z5269,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2492 49),Z6434,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u56 Z3275 56),(R Z7458 u94 94),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3579,Z7605,(R u1 Z89 1)⟩,⟨Z1161,(R (R Z4778 u8 8) u72 72),Z1161,Z1161⟩,⟨(R u45 Z1899 45),Z5574,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2712 113),Z6646,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3767,(R (R Z7739 u92 92) u94 94),(R Z349 u72 72)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R Z4878 u8 8) u72 72),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R (R Z2098 u72 72) u120 120),(R Z5862 u127 127),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R u56 Z2862 56),Z6833,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4003 u8 8) u72 72),Z7844,(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5023,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u107 Z2276 107),(R Z6312 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3101 u92 92),Z7149,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u84 Z1027 84),Z4472,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5305,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2517 113),Z6468,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3313 u127 127),(R Z7491 u92 92),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3617,Z7627,(R (R Z162 u8 8) u20 20)⟩,⟨Z1181,(R (R (R Z4812 u8 8) u72 72) u127 127),Z1181,Z1181⟩,⟨(R Z1967 u6 6),Z5684,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u56 Z2750 56),Z6692,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z483 u26 26),Z3826,(R Z7769 u94 94),(R Z483 u26 26)⟩,⟨Z1386,(R (R Z4901 u8 8) u72 72),Z1386,Z1386⟩,⟨Z2195,(R Z5994 u94 94),Z2195,Z2195⟩,⟨Z2958,Z6858,Z2958,Z2958⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4023 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1587,(R Z5056 u127 127),Z1587,Z1587⟩,⟨(R u109 Z2322 109),Z6352,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3173,(R Z7261 u94 94),Z3173,Z3173⟩⟩,⟨⟨Z1067,Z4580,Z1067,Z1067⟩,⟨Z1780,(R Z5472 u127 127),Z1780,Z1780⟩,⟨(R u113 Z2549 113),Z6508,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3357,(R Z7532 u94 94),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,Z7567,(R u65 Z23 65)⟩,⟨Z1108,Z4704,Z1108,Z1108⟩,⟨Z1847,Z5526,Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R Z6576 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3682,(R Z7658 u94 94),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1203,(R (R Z4847 u8 8) u72 72),Z1203,Z1203⟩,⟨Z2022,Z5745,Z2022,Z2022⟩,⟨Z2813,Z6780,Z2813,Z2813⟩⟩,⟨⟨(R u107 Z545 107),Z3874,(R Z7792 u94 94),(R u107 Z545 107)⟩,⟨Z1471,Z4964,Z1471,Z1471⟩,⟨(R u107 Z2232 107),(R Z6132 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3005 43),Z7076,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),Z4068,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R Z1623 u127 127),Z5247,(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6410 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3237,Z7430,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3543,(R Z7593 u92 92),(R u1 Z45 1)⟩,⟨(R Z1143 u94 94),(R (R Z4746 u8 8) u72 72),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1877,Z5556,Z1877,Z1877⟩,⟨(R u84 Z2669 84),Z6606,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R Z324 u8 8),Z3733,Z7687,(R Z324 u8 8)⟩,⟨(R u90 Z1283 90),(R (R Z4865 u8 8) u72 72),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u56 Z2055 56),Z5814,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2850 56),Z6811,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z589,(R (R Z3976 u8 8) u72 72),Z7816,Z589⟩,⟨(R Z1514 u94 94),(R Z5001 u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2248 43),Z6208,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3073,Z7113,Z3073,Z3073⟩⟩,⟨⟨(R u84 Z970 84),(R Z4252 u127 127),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u16 Z1644 16),(R Z5276 u127 127),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2505 49),Z6442,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u56 Z3279 56),Z7465,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3586,Z7609,(R u1 Z104 1)⟩,⟨Z1165,(R (R (R Z4783 u8 8) u72 72) u127 127),Z1165,Z1165⟩,⟨(R u109 Z1925 109),Z5579,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2719 113),Z6660,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z406,Z3774,(R Z7745 u92 92),Z406⟩,⟨Z1361,(R (R Z4883 u8 8) u72 72),Z1361,Z1361⟩,⟨Z2102,(R Z5872 u127 127),Z2102,Z2102⟩,⟨Z2893,(R Z6842 u92 92),Z2893,Z2893⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4008 u8 8) u72 72),Z7848,(R u109 Z663 109)⟩,⟨Z1575,Z5034,Z1575,Z1575⟩,⟨(R u45 Z2299 45),Z6324,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3105,Z7219,Z3105,Z3105⟩⟩,⟨⟨(R (R u84 Z1036 84) u92 92),Z4508,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1742,Z5420,Z1742,Z1742⟩,⟨(R u113 Z2521 113),Z6476,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3318,Z7496,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3633,Z7632,(R (R Z167 u8 8) u20 20)⟩,⟨Z1185,(R (R Z4817 u8 8) u72 72),Z1185,Z1185⟩,⟨(R u70 Z1973 70),(R Z5697 u127 127),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2769,Z6700,Z2769,Z2769⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3830,(R Z7773 u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1407 u92 92),Z4923,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2203 u110 110),Z6006,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R Z2971 u26 26),Z6866,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4029 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1591,Z5213,Z1591,Z1591⟩,⟨(R u109 Z2326 109),(R Z6366 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3181,Z7289,Z3181,Z3181⟩⟩,⟨⟨Z1076,Z4600,Z1076,Z1076⟩,⟨(R u43 Z1789 43),Z5485,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),Z6524,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3388,(R Z7536 u94 94),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,Z7572,(R u65 Z27 65)⟩,⟨(R Z1119 u6 6),(R Z4728 u127 127),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1852,(R Z5531 u127 127),Z1852,Z1852⟩,⟨(R u113 Z2614 113),(R Z6584 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3688,Z7669,(R u65 Z237 65)⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4851 u8 8) u72 72),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2032,(R Z5752 u127 127),Z2032,Z2032⟩,⟨(R (R Z2837 u120 120) u127 127),Z6793,(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩⟩,⟨⟨(R u107 Z554 107),Z3878,(R Z7796 u94 94),(R u107 Z554 107)⟩,⟨Z1481,Z4970,Z1481,Z1481⟩,⟨(R u107 Z2236 107),Z6144,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3033 107),(R Z7086 u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z4104,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1627,(R Z5257 u127 127),Z1627,Z1627⟩,⟨Z2478,Z6418,Z2478,Z2478⟩,⟨Z3267,(R Z7449 u92 92),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3553,(R Z7597 u94 94),(R u65 Z65 65)⟩,⟨Z1151,(R (R Z4769 u8 8) u72 72),Z1151,Z1151⟩,⟨Z1885,Z5563,Z1885,Z1885⟩,⟨Z2681,Z6616,Z2681,Z2681⟩⟩,⟨⟨Z341,Z3756,Z7708,Z341⟩,⟨(R u90 Z1290 90),(R (R Z4869 u8 8) u72 72),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u56 Z2063 56),Z5835,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2854 56),Z6815,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z3989 u8 8) u72 72),Z7832,(R Z615 u92 92)⟩,⟨Z1518,Z5007,Z1518,Z1518⟩,⟨(R u43 Z2252 43),Z6294,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3078,(R Z7133 u92 92),Z3078,Z3078⟩⟩,⟨⟨Z982,Z4344,Z982,Z982⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),Z5289,(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2509 113),Z6450,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3283,Z7478,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3598,Z7617,(R u65 Z118 65)⟩,⟨Z1172,(R (R Z4803 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1943,(R Z5586 u127 127),Z1943,Z1943⟩,⟨Z2731,Z6674,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z437 65),Z3799,(R Z7752 u92 92),(R u65 Z437 65)⟩,⟨Z1369,(R (R (R Z4888 u8 8) u72 72) u127 127),Z1369,Z1369⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5972,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2924 113),(R Z6850 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z724,(R (R Z4012 u8 8) u72 72),Z724,Z724⟩,⟨Z1579,Z5042,Z1579,Z1579⟩,⟨(R u45 Z2307 45),Z6334,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 Z3137 109),Z7230,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R u84 Z1040 84) u92 92),Z4524,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1768,Z5444,Z1768,Z1768⟩,⟨(R u49 Z2525 49),Z6484,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3325,Z7507,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3649,(R (R Z7643 u92 92) u94 94),(R u84 Z181 84)⟩,⟨Z1189,(R (R Z4821 u8 8) u72 72),Z1189,Z1189⟩,⟨Z1981,Z5705,Z1981,Z1981⟩,⟨(R Z2781 u120 120),Z6708,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u78 Z498 78),Z3847,(R Z7777 u94 94),(R u78 Z498 78)⟩,⟨(R Z1411 u92 92),Z4931,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2213 43),Z6014,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2978,Z6872,Z2978,Z2978⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (R Z4038 u8 8) u72 72),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1601,Z5217,Z1601,Z1601⟩,⟨(R u45 Z2331 45),Z6376,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3186,(R Z7414 u94 94),Z3186,Z3186⟩⟩,⟨⟨Z1090,(R Z4620 u127 127),Z1090,Z1090⟩,⟨(R u43 Z1802 43),Z5491,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2557 113),(R Z6540 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3460,Z7544,Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40194 ok40194)
