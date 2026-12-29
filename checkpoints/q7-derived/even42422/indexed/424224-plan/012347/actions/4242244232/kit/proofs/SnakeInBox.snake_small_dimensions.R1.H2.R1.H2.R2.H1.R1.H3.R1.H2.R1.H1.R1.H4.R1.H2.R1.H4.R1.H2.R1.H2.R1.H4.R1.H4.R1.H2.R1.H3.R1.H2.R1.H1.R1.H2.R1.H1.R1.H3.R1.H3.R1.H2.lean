import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s29794 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 214345) (lf 3589) (lf 3589)) (node (lf 15414813339792) (lf 8736602387921944) (lf 15414813339792) (lf 15414813339792)) (node (lf 25416264365) (lf 14523736024072) (lf 25416264365) (lf 25416264365)) (node (lf 120551) (lf 21511589900) (lf 120551) (lf 120551))) (node (node (lf 4758337233298133510) (lf 213375) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 22726396040) (lf 26863505436) (lf 22726396040) (lf 22726396040)) (node (lf 5912387943877872708) (lf 28363014180) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 25166254492750) (lf 8316450161850382) (lf 25166254492750) (lf 25166254492750))) (node (node (lf 27824824975) (lf 44123688) (lf 27824824975) (lf 27824824975)) (node (lf 25546017934) (lf 13766463885352) (lf 25546017934) (lf 25546017934)) (node (lf 109267) (lf 16383600024618) (lf 109267) (lf 109267)) (node (lf 62069) (lf 14319999819844) (lf 62069) (lf 62069))) (node (node (lf 8139287) (lf 65095288) (lf 8139287) (lf 8139287)) (node (lf 93751) (lf 8951010915032116) (lf 93751) (lf 93751)) (node (lf 47691) (lf 11014210853896) (lf 47691) (lf 47691)) (node (lf 212253) (lf 32779587632) (lf 212253) (lf 212253)))) (node (node (node (lf 75403) (lf 213335) (lf 75403) (lf 75403)) (node (lf 24338846373) (lf 24199063576) (lf 24338846373) (lf 24338846373)) (node (lf 97951) (lf 14521858017292) (lf 97951) (lf 97951)) (node (lf 30726757) (lf 11701114131468) (lf 30726757) (lf 30726757))) (node (node (lf 7048439726935172) (lf 51191824) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 31590274699) (lf 7470652983365662) (lf 31590274699) (lf 31590274699)) (node (lf 10891859525) (lf 14522132745252) (lf 10891859525) (lf 10891859525)) (node (lf 62511312) (lf 6274520420209684) (lf 62511312) (lf 62511312))) (node (node (lf 10884489737) (lf 17068649934900) (lf 10884489737) (lf 10884489737)) (node (lf 5516420955310679586) (lf 8951421621282856) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 8599858840176788) (lf 14525357653042) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 17488499299514) (lf 16789594464292) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 6564361) (lf 5921851526102032) (lf 6564361) (lf 6564361)) (node (lf 8668436843023510) (lf 28501911606) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 128715) (lf 11288275077128) (lf 128715) (lf 128715)) (lf 208165))) (node (node (node (lf 18106885) (lf 200035) (lf 18106885) (lf 18106885)) (node (lf 5299825683971458054) (lf 8741137873420312) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 97440) (lf 16247763818508) (lf 97440) (lf 97440)) (node (lf 27037223) (lf 16374054805516) (lf 27037223) (lf 27037223))) (node (node (lf 44906123) (lf 26213891100) (lf 44906123) (lf 44906123)) (node (lf 8200149517) (lf 25005945886) (lf 8200149517) (lf 8200149517)) (node (lf 6020685853485730830) (lf 16246159497252) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 6705586425683814452) (lf 8601224480872468) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 14315164081292) (lf 13770116599866) (lf 14315164081292) (lf 14315164081292)) (node (lf 13919781) (lf 12804928074796) (lf 13919781) (lf 13919781)) (node (lf 111255) (lf 16383604743228) (lf 111255) (lf 111255)) (node (lf 197891) (lf 12941569062950) (lf 197891) (lf 197891))) (node (node (lf 41760395) (lf 6415394811697168) (lf 41760395) (lf 41760395)) (node (lf 8471737899) (lf 27701320776) (lf 8471737899) (lf 8471737899)) (node (lf 65119) (lf 12937542531080) (lf 65119) (lf 65119)) (lf 204081))) (node (node (node (lf 10235399) (lf 205711) (lf 10235399) (lf 10235399)) (node (lf 14105727527) (lf 12530044393500) (lf 14105727527) (lf 14105727527)) (node (lf 8036632260609156) (lf 16385203297294) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62773995) (lf 8316999649232908) (lf 62773995) (lf 62773995))) (node (node (lf 19364385924) (lf 12391424747550) (lf 19364385924) (lf 19364385924)) (node (lf 31859235469) (lf 7260372725164072) (lf 31859235469) (lf 31859235469)) (node (lf 10891858449) (lf 16383598976038) (lf 10891858449) (lf 10891858449)) (node (lf 126583) (lf 22859010090) (lf 126583) (lf 126583))) (node (node (lf 4973805503337735172) (lf 28505319500) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 15719492117) (lf 33331146796) (lf 15719492117) (lf 15719492117)) (node (lf 31769177) (lf 32002333800) (lf 31769177) (lf 31769177)) (node (lf 199949) (lf 8316453919946794) (lf 199949) (lf 199949))) (node (node (lf 10069198377856014) (lf 17474107512848) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 6697975103968410) (lf 30120394836) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 52837) (lf 5991532539160588) (lf 52837) (lf 52837)) (lf 198973)))) (node (node (node (node (lf 34315) (lf 216397) (lf 34315) (lf 34315)) (node (lf 26147) (lf 7048439709847576) (lf 26147) (lf 26147)) (node (lf 8471211551) (lf 15349980363784) (lf 8471211551) (lf 8471211551)) (node (lf 124651) (lf 5992632050796556) (lf 124651) (lf 124651))) (node (node (lf 22722974343) (lf 203137) (lf 22722974343) (lf 22722974343)) (node (lf 10488934528992266) (lf 38940) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 14871377054916) (lf 29975199786) (lf 14871377054916) (lf 14871377054916)) (node (lf 62772943) (lf 21513658388) (lf 62772943) (lf 62772943))) (node (node (lf 54345359) (lf 17065547171372) (lf 54345359) (lf 54345359)) (node (lf 31993711758) (lf 26887622696) (lf 31993711758) (lf 31993711758)) (node (lf 109141) (lf 28369254448) (lf 109141) (lf 109141)) (node (lf 65400052) (lf 11429472128036) (lf 65400052) (lf 65400052))) (node (node (lf 14433815) (lf 66684542) (lf 14433815) (lf 14433815)) (node (lf 31223335) (lf 30112006196) (lf 31223335) (lf 31223335)) (node (lf 38427) (lf 5991532002289672) (lf 38427) (lf 38427)) (node (lf 220445) (lf 8601228507404338) (lf 220445) (lf 220445)))) (node (node (node (lf 99987) (lf 212315) (lf 99987) (lf 99987)) (node (lf 30783394469) (lf 8738526533284888) (lf 30783394469) (lf 30783394469)) (node (lf 25684700831) (lf 15347297047564) (lf 25684700831) (lf 25684700831)) (node (lf 30722597) (lf 6907838048785420) (lf 30722597) (lf 30722597))) (node (node (lf 3938827) (lf 13424497027096) (lf 3938827) (lf 3938827)) (node (lf 8200149547) (lf 6556134180149278) (lf 8200149547) (lf 8200149547)) (node (lf 14649952781) (lf 28362956836) (lf 14649952781) (lf 14649952781)) (node (lf 122064) (lf 12939141603348) (lf 122064) (lf 122064))) (node (node (lf 19499129481) (lf 17480966798388) (lf 19499129481) (lf 19499129481)) (node (lf 24609384083) (lf 34135407656) (lf 24609384083) (lf 24609384083)) (node (lf 61017) (lf 29977268274) (lf 61017) (lf 61017)) (node (lf 33349183) (lf 8316453114640420) (lf 33349183) (lf 33349183))) (node (node (lf 11015690987656) (lf 21244165136) (lf 11015690987656) (lf 11015690987656)) (node (lf 14438937) (lf 33333768246) (lf 14438937) (lf 14438937)) (node (lf 113245) (lf 11425714031624) (lf 113245) (lf 113245)) (lf 204071))) (node (node (node (lf 51712645) (lf 201065) (lf 51712645) (lf 51712645)) (node (lf 60641959) (lf 8953893374980120) (lf 60641959) (lf 60641959)) (node (lf 102083) (lf 14522126978062) (lf 102083) (lf 102083)) (node (lf 16936995753126) (lf 8597237677450252) (lf 16936995753126) (lf 16936995753126))) (node (node (lf 3896777221) (lf 26220194844) (lf 3896777221) (lf 3896777221)) (node (lf 14645746213) (lf 41457694) (lf 14645746213) (lf 14645746213)) (node (lf 7825252091006094) (lf 16795915315236) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 33484564149) (lf 12941315307556) (lf 33484564149) (lf 33484564149))) (node (node (lf 4938833749578622995) (lf 48842298) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 8201201173) (lf 7261747651579948) (lf 8201201173) (lf 8201201173)) (node (lf 114375) (lf 16246166313022) (lf 114375) (lf 114375)) (node (lf 201987) (lf 12942094393386) (lf 201987) (lf 201987))) (node (node (lf 12803069781130) (lf 12388853114896) (lf 12803069781130) (lf 12803069781130)) (node (lf 5660817894048293914) (lf 33338486856) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 130783) (lf 7331424369671176) (lf 130783) (lf 130783)) (lf 199987))) (node (node (node (lf 43848327) (lf 200053) (lf 43848327) (lf 43848327)) (node (lf 12866085) (lf 14591636559900) (lf 12866085) (lf 12866085)) (node (lf 19172871) (lf 15347299144724) (lf 19172871) (lf 19172871)) (node (lf 65920747) (lf 11703823127566) (lf 65920747) (lf 65920747))) (node (node (lf 23123270276) (lf 13770109259806) (lf 23123270276) (lf 23123270276)) (node (lf 16243074880652) (lf 6556822717099048) (lf 16243074880652) (lf 16243074880652)) (node (lf 54894281) (lf 14523744937002) (lf 54894281) (lf 54894281)) (node (lf 65400563) (lf 23932724272) (lf 65400563) (lf 65400563))) (node (node (lf 28635900563) (lf 54101582) (lf 28635900563) (lf 28635900563)) (node (lf 24340417173) (lf 7893830477048884) (lf 24340417173) (lf 24340417173)) (node (lf 31765017) (lf 16799283079276) (lf 31765017) (lf 31765017)) (node (lf 211217) (lf 8601227433662506) (lf 211217) (lf 211217))) (node (node (lf 7824008820896910) (lf 8952243033784336) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 8809037429298330) (lf 8953903038656608) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 51747) (lf 6695219986180108) (lf 51747) (lf 51747)) (lf 208189)))) (node (node (node (node (lf 71301) (lf 216399) (lf 71301) (lf 71301)) (node (lf 91811) (lf 7259820821862424) (lf 91811) (lf 91811)) (node (lf 21869721580598) (lf 28355645448) (lf 21869721580598) (lf 21869721580598)) (node (lf 124579) (lf 6696319497816076) (lf 124579) (lf 124579))) (node (node (lf 27017941637) (lf 13421542128656) (lf 27017941637) (lf 27017941637)) (node (lf 10492234942923786) (lf 58769436) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 104011) (lf 29977296946) (lf 104011) (lf 104011)) (node (lf 122599) (lf 14315164835860) (lf 122599) (lf 122599))) (node (node (lf 6581132813) (lf 13425309676596) (lf 6581132813) (lf 6581132813)) (node (lf 20897309151248) (lf 44079144) (lf 20897309151248) (lf 20897309151248)) (node (lf 6128983214411523092) (lf 29981968432) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 65399000) (lf 6696735035905060) (lf 65399000) (lf 65399000))) (node (node (lf 48050839) (lf 7047339124469776) (lf 48050839) (lf 48050839)) (node (lf 25683650199) (lf 8738530559816758) (lf 25683650199) (lf 25683650199)) (node (lf 128733) (lf 21510512648) (lf 128733) (lf 128733)) (node (lf 217375) (lf 16243057807420) (lf 217375) (lf 217375)))) (node (node (node (lf 5509637) (lf 207763) (lf 5509637) (lf 5509637)) (node (lf 8034429471640226) (lf 26883428376) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 50163359) (lf 14525079255052) (lf 50163359) (lf 50163359)) (node (lf 62245541) (lf 8596687921632268) (lf 62245541) (lf 62245541))) (node (node (lf 19682827) (lf 26212341784) (lf 19682827) (lf 19682827)) (node (lf 6051088909) (lf 7260371382986782) (lf 6051088909) (lf 6051088909)) (node (lf 106063) (lf 15349719267364) (lf 106063) (lf 106063)) (node (lf 65923827) (lf 8315763772384276) (lf 65923827) (lf 65923827))) (node (node (lf 28089589385) (lf 14594749278262) (lf 28089589385) (lf 28089589385)) (node (lf 32664022707) (lf 7260373262034988) (lf 32664022707) (lf 32664022707)) (node (lf 48711) (lf 16795918985266) (lf 48711) (lf 48711)) (node (lf 17557085609182) (lf 16789594492964) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 14864921996424) (lf 11564219387920) (lf 14864921996424) (lf 14864921996424)) (node (lf 31746601) (lf 17479744657466) (lf 31746601) (lf 31746601)) (node (lf 24422989) (lf 7330049980126216) (lf 24422989) (lf 24422989)) (lf 199979))) (node (node (node (lf 43330181) (lf 209257) (lf 43330181) (lf 43330181)) (node (lf 60649127) (lf 21226339356) (lf 60649127) (lf 60649127)) (node (lf 11427678725) (lf 14523737596942) (lf 11427678725) (lf 11427678725)) (node (lf 6489412817325690920) (lf 8316449893414924) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 10346576397) (lf 28496930844) (lf 10346576397) (lf 10346576397)) (node (lf 23264578189) (lf 30106239006) (lf 23264578189) (lf 23264578189)) (node (lf 107089) (lf 14523743888422) (lf 107089) (lf 107089)) (node (lf 33484548789) (lf 11704633152550) (lf 33484548789) (lf 33484548789))) (node (node (lf 3898878483) (lf 14595415386184) (lf 3898878483) (lf 3898878483)) (node (lf 16017957) (lf 45127724) (lf 16017957) (lf 16017957)) (node (lf 102039) (lf 28371374148) (lf 102039) (lf 102039)) (node (lf 207763) (lf 16240641859626) (lf 207763) (lf 207763))) (node (node (lf 9998691925767188) (lf 24465402896) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 25685227179) (lf 58769484) (lf 25685227179) (lf 25685227179)) (node (lf 30257033889) (lf 8388192490790920) (lf 30257033889) (lf 30257033889)) (lf 214327))) (node (node (node (lf 70153) (lf 209269) (lf 70153) (lf 70153)) (node (lf 14103628297) (lf 47212572) (lf 14103628297) (lf 14103628297)) (node (lf 8106588688450694) (lf 14525349788692) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 8812479994762410) (lf 6626088460504078) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 10607664647) (lf 17064349200414) (lf 10607664647) (lf 10607664647)) (node (lf 62740135) (lf 7893828866436136) (lf 62740135) (lf 62740135)) (node (lf 54894225) (lf 14526160865322) (lf 54894225) (lf 54894225)) (node (lf 66973427) (lf 27959271472) (lf 66973427) (lf 66973427))) (node (node (lf 28635900549) (lf 55674452) (lf 28635900549) (lf 28635900549)) (node (lf 32932981413) (lf 7260786652640308) (lf 32932981413) (lf 32932981413)) (node (lf 56994457) (lf 11013942417416) (lf 56994457) (lf 56994457)) (node (lf 214291) (lf 13494268229680) (lf 214291) (lf 214291))) (node (node (lf 30241275545) (lf 11840162641944) (lf 30241275545) (lf 30241275545)) (node (lf 8202775069) (lf 14519709476872) (lf 8202775069) (lf 8202775069)) (node (lf 54851) (lf 8595176093132812) (lf 54851) (lf 54851)) (lf 198981)))) (node (node (node (node (lf 71303) (lf 214357) (lf 71303) (lf 71303)) (node (lf 5263726381306497570) (lf 7049264343574552) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 66944699) (lf 16795907975176) (lf 66944699) (lf 66944699)) (node (lf 28627557) (lf 8596275604768780) (lf 28627557) (lf 28627557))) (node (node (lf 27022144137) (lf 13770105589776) (lf 27022144137) (lf 27022144137)) (node (lf 25144153739) (lf 6415121812836382) (lf 25144153739) (lf 25144153739)) (node (lf 5948486421909898250) (lf 28374548560) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 34288293583) (lf 6625951826855956) (lf 34288293583) (lf 34288293583))) (node (node (lf 10884489743) (lf 14594748753972) (lf 10884489743) (lf 10884489743)) (node (lf 7933291059) (lf 27692932136) (lf 7933291059) (lf 7933291059)) (node (lf 32939281045) (lf 32002333744) (lf 32939281045) (lf 32939281045)) (node (lf 66975467) (lf 12941289087012) (lf 66975467) (lf 66975467))) (node (node (lf 48053911) (lf 12526286288912) (lf 48053911) (lf 48053911)) (node (lf 16930540709030) (lf 26891292726) (lf 16930540709030) (lf 16930540709030)) (node (lf 114331) (lf 5992631513925640) (lf 114331) (lf 114331)) (lf 199973))) (node (node (node (lf 9705989) (lf 217441) (lf 9705989) (lf 9705989)) (node (lf 85543) (lf 8951007156935704) (lf 85543) (lf 85543)) (node (lf 49903776) (lf 14525347691532) (lf 49903776) (lf 49903776)) (node (lf 118375) (lf 13487825772556) (lf 118375) (lf 118375))) (node (node (lf 53287563) (lf 42807320) (lf 53287563) (lf 53287563)) (node (lf 14641550861) (lf 24469072926) (lf 14641550861) (lf 14641550861)) (node (lf 14918915655) (lf 14527769911332) (lf 14918915655) (lf 14918915655)) (node (lf 16271074901) (lf 7331838297147412) (lf 16271074901) (lf 16271074901))) (node (node (lf 28093784717) (lf 17066889348662) (lf 28093784717) (lf 28093784717)) (node (lf 8527424074368146) (lf 7471616935095340) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 111315) (lf 28369276988) (lf 111315) (lf 111315)) (node (lf 8989227831901374) (lf 12941557522470) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 15481371) (lf 8737288508952592) (lf 15481371) (lf 15481371)) (node (lf 21456597051432) (lf 30113579066) (lf 21456597051432) (lf 21456597051432)) (node (lf 58833620) (lf 18280898568) (lf 58833620) (lf 58833620)) (lf 208171))) (node (node (node (lf 69127) (lf 207213) (lf 69127) (lf 69127)) (node (lf 6587436581) (lf 12529507520540) (lf 6587436581) (lf 6587436581)) (node (lf 28641168005) (lf 15352397864974) (lf 28641168005) (lf 28641168005)) (node (lf 29153899) (lf 7331424906542092) (lf 29153899) (lf 29153899))) (node (node (lf 4830535840239196676) (lf 83484) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 31855040141) (lf 7470929203451944) (lf 31855040141) (lf 31855040141)) (node (lf 13040393801) (lf 28363509798) (lf 13040393801) (lf 13040393801)) (node (lf 17075377121460) (lf 12254925841450) (lf 17075377121460) (lf 17075377121460))) (node (node (lf 11416121877) (lf 52528712) (lf 11416121877) (lf 11416121877)) (node (lf 30698021) (lf 7895890987624492) (lf 30698021) (lf 30698021)) (node (lf 23374409) (lf 16795926849616) (lf 23374409) (lf 23374409)) (node (lf 201993) (lf 8597241703982122) (lf 201993) (lf 201993))) (node (node (lf 81439) (lf 26881331216) (lf 81439) (lf 81439)) (node (lf 33738290859) (lf 30118821966) (lf 33738290859) (lf 33738290859)) (node (lf 7931769028452512) (lf 6624438924614668) (lf 7931769028452512) (lf 7931769028452512)) (lf 210235))) (node (node (node (lf 9808654857) (lf 201607) (lf 9808654857) (lf 9808654857)) (node (lf 27546121) (lf 47737884) (lf 27546121) (lf 27546121)) (node (lf 14114132549) (lf 29969403924) (lf 14114132549) (lf 14114132549)) (node (lf 62248621) (lf 14312731074574) (lf 62248621) (lf 62248621))) (node (node (lf 38084235) (lf 13424769657896) (lf 38084235) (lf 38084235)) (node (lf 50155151) (lf 7260785042027560) (lf 50155151) (lf 50155151)) (node (lf 59089553) (lf 28364558378) (lf 59089553) (lf 59089553)) (node (lf 64868023) (lf 32791128112) (lf 64868023) (lf 64868023))) (node (node (lf 7471476828873860) (lf 58769475) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 16792832795812) (lf 14592710318132) (lf 16792832795812) (lf 16792832795812)) (node (lf 65385161) (lf 6272457225279496) (lf 65385161) (lf 65385161)) (node (lf 211225) (lf 16380497262640) (lf 211225) (lf 211225))) (node (node (lf 42283665) (lf 17475181230104) (lf 42283665) (lf 42283665)) (node (lf 21723557161004) (lf 14522125405192) (lf 21723557161004) (lf 21723557161004)) (node (lf 120549) (lf 12253578421260) (lf 120549) (lf 120549)) (lf 206149))))) (node (node (node (node (node (lf 5637) (lf 209227) (lf 5637) (lf 5637)) (node (lf 18979) (lf 21246262296) (lf 18979) (lf 18979)) (node (lf 49638061) (lf 15348369744904) (lf 49638061) (lf 49638061)) (node (lf 124647) (lf 16239308101644) (lf 124647) (lf 124647))) (node (node (lf 4758337233298133508) (lf 219519) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 44387464) (lf 52465692) (lf 44387464) (lf 44387464)) (node (lf 5911824443228325896) (lf 29973626916) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 25168269071438) (lf 8386818906552334) (lf 25168269071438) (lf 25168269071438))) (node (node (lf 54338191) (lf 51204136) (lf 54338191) (lf 54338191)) (node (lf 31993713830) (lf 7261747114709032) (lf 31993713830) (lf 31993713830)) (node (lf 108227) (lf 16795916888106) (lf 108227) (lf 108227)) (node (lf 31779433) (lf 5992772710976548) (lf 31779433) (lf 31779433))) (node (node (lf 14430743) (lf 65073219) (lf 14430743) (lf 14430743)) (node (lf 16543283) (lf 8740316997789748) (lf 16543283) (lf 16543283)) (node (lf 47643) (lf 9776431897608) (lf 47643) (lf 47643)) (node (lf 215325) (lf 16799258171440) (lf 215325) (lf 215325)))) (node (node (node (lf 83595) (lf 214359) (lf 83595) (lf 83595)) (node (lf 23264053893) (lf 7049401782529048) (lf 23264053893) (lf 23264053893)) (node (lf 130751) (lf 15346491738124) (lf 130751) (lf 130751)) (node (lf 28625477) (lf 6274519346467852) (lf 28625477) (lf 28625477))) (node (node (lf 7048439728771718) (lf 17480957361168) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 8245948021818506) (lf 7892865451577374) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 10354461197) (lf 15346766466084) (lf 10354461197) (lf 10354461197)) (node (lf 122092) (lf 8315214016566292) (lf 122092) (lf 122092))) (node (node (lf 9575649051678728) (lf 47212579) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 5516420680164066322) (lf 30108860456) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 8600133718083732) (lf 14526162962482) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 130687) (lf 8315765919867940) (lf 130687) (lf 130687))) (node (node (lf 9857674860046344) (lf 6062589015505936) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 14445097) (lf 8741141899952182) (lf 14445097) (lf 14445097)) (node (lf 104091) (lf 11425699351560) (lf 104091) (lf 104091)) (lf 197927))) (node (node (node (lf 37032581) (lf 202083) (lf 37032581) (lf 37032581)) (node (lf 10351222038742022) (lf 30104666136) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 96416) (lf 16385202773004) (lf 96416) (lf 96416)) (node (lf 62770855) (lf 16786373238796) (lf 62770855) (lf 62770855))) (node (node (lf 53302923) (lf 24201947164) (lf 53302923) (lf 53302923)) (node (lf 14645748269) (lf 8739489411272734) (lf 14645748269) (lf 14645748269)) (node (lf 32132931275) (lf 16247770109988) (lf 32132931275) (lf 32132931275)) (node (lf 13096641922902068) (lf 11704364717092) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 14315164081288) (lf 26221254714) (lf 14315164081288) (lf 14315164081288)) (node (lf 13919765) (lf 7260785578898476) (lf 13919765) (lf 13919765)) (node (lf 108231) (lf 16795921606716) (lf 108231) (lf 108231)) (node (lf 199555) (lf 8316453383075878) (lf 199555) (lf 199555))) (node (node (lf 49102491) (lf 6556132301101072) (lf 49102491) (lf 49102491)) (node (lf 8202774059) (lf 8951013599386696) (lf 8202774059) (lf 8202774059)) (node (lf 48671) (lf 8316449356544008) (lf 48671) (lf 48671)) (lf 207153))) (node (node (node (lf 18632199) (lf 209263) (lf 18632199) (lf 18632199)) (node (lf 10767881) (lf 13766999693340) (lf 10767881) (lf 10767881)) (node (lf 15696546595972) (lf 14521860114452) (lf 15696546595972) (lf 15696546595972)) (node (lf 65919723) (lf 16786373267468) (lf 65919723) (lf 65919723))) (node (node (lf 11839114384516) (lf 13424498599966) (lf 11839114384516) (lf 11839114384516)) (node (lf 12942525941900) (lf 7893691427481640) (lf 12942525941900) (lf 12942525941900)) (node (lf 13040392721) (lf 16795915839526) (lf 13040392721) (lf 13040392721)) (node (lf 33354359) (lf 16240655521834) (lf 33354359) (lf 33354359))) (node (node (lf 4974933052512019460) (lf 83532) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 25414690469) (lf 34136456236) (lf 25414690469) (lf 25414690469)) (node (lf 25473561) (lf 32804497512) (lf 25473561) (lf 25473561)) (node (lf 203021) (lf 8386822664648746) (lf 203021) (lf 203021))) (node (node (lf 5155429569463331854) (lf 27686640656) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8809175004832938) (lf 33341632596) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 54885) (lf 10189285632012) (lf 54885) (lf 54885)) (lf 199997)))) (node (node (node (node (lf 34323) (lf 210255) (lf 34323) (lf 34323)) (node (lf 84643) (lf 7892864646271000) (lf 84643) (lf 84643)) (node (lf 17062196791) (lf 14526151952392) (lf 17062196791) (lf 17062196791)) (node (lf 120515) (lf 11288797267980) (lf 120515) (lf 120515))) (node (node (lf 20573393541) (lf 205185) (lf 20573393541) (lf 20573393541)) (node (lf 10492234943190562) (lf 54041628) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 7614145052117128) (lf 41985584) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 122603) (lf 12253580518420) (lf 122603) (lf 122603))) (node (node (lf 7258857692533894) (lf 45172268) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 6588486161) (lf 14178781272104) (lf 6588486161) (lf 6588486161)) (node (lf 15725791765) (lf 29979867184) (lf 15725791765) (lf 15725791765)) (node (lf 33484826840) (lf 11704335356964) (lf 33484826840) (lf 33484826840))) (node (node (lf 40185491) (lf 5569595485728784) (lf 40185491) (lf 40185491)) (node (lf 8470160935) (lf 33333243956) (lf 8470160935) (lf 8470160935)) (node (lf 6237280849675981850) (lf 7328538151626760) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 210207) (lf 13494277670972) (lf 210207) (lf 210207)))) (node (node (node (lf 6836920372497540) (lf 215387) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 24338844293) (lf 25004373016) (lf 24338844293) (lf 24338844293)) (node (lf 34275686071) (lf 29967278092) (lf 34275686071) (lf 34275686071)) (node (lf 26511909) (lf 11701128811532) (lf 26511909) (lf 26511909))) (node (node (lf 11278859) (lf 13424765463576) (lf 11278859) (lf 11278859)) (node (lf 6588487181) (lf 7048715393062942) (lf 6588487181) (lf 6588487181)) (node (lf 5984586550283113540) (lf 29973569572) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 121040) (lf 19891511316) (lf 121040) (lf 121040))) (node (node (lf 21647138445) (lf 13425310200886) (lf 21647138445) (lf 21647138445)) (node (lf 32662973107) (lf 6415948325611564) (lf 32662973107) (lf 32662973107)) (node (lf 45591) (lf 16246163167282) (lf 45591) (lf 45591)) (node (lf 6885977045520137278) (lf 8386821859342372) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 7610840062175368) (lf 6344751189086224) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 31747625) (lf 34139077686) (lf 31747625) (lf 31747625)) (node (lf 25475669) (lf 11700577260552) (lf 25475669) (lf 25475669)) (lf 207143))) (node (node (node (lf 39131781) (lf 202089) (lf 39131781) (lf 39131781)) (node (lf 24606232199) (lf 34131213336) (lf 24606232199) (lf 24606232199)) (node (lf 104131) (lf 14522663851022) (lf 104131) (lf 104131)) (node (lf 12674634408839240) (lf 6909074999375884) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 6047408653) (lf 26221245468) (lf 6047408653) (lf 6047408653)) (node (lf 14641547789) (lf 17475986561054) (lf 14641547789) (lf 14641547789)) (node (lf 8389164252632206) (lf 14522670142502) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32947153589) (lf 13078754262052) (lf 32947153589) (lf 32947153589))) (node (node (lf 40708755) (lf 51213370) (lf 40708755) (lf 40708755)) (node (lf 7126927893) (lf 26888671276) (lf 7126927893) (lf 7126927893)) (node (lf 126687) (lf 16247776925758) (lf 126687) (lf 126687)) (node (lf 203659) (lf 13079533871146) (lf 203659) (lf 203659))) (node (node (lf 8194894349) (lf 24196966416) (lf 8194894349) (lf 8194894349)) (node (lf 5660817894048289818) (lf 34143796296) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 114335) (lf 7331836686534664) (lf 114335) (lf 114335)) (lf 202035))) (node (node (node (lf 43851399) (lf 202101) (lf 43851399) (lf 43851399)) (node (lf 14105727525) (lf 17065547159580) (lf 14105727525) (lf 14105727525)) (node (lf 27041351) (lf 29969375252) (lf 27041351) (lf 27041351)) (node (lf 62772939) (lf 21512085518) (lf 62772939) (lf 62772939))) (node (node (lf 73231) (lf 26213914654) (lf 73231) (lf 73231)) (node (lf 16243074877580) (lf 12529513294888) (lf 16243074877580) (lf 16243074877580)) (node (lf 28105872017) (lf 15348378657834) (lf 28105872017) (lf 28105872017)) (node (lf 66974455) (lf 25274906672) (lf 66974455) (lf 66974455))) (node (node (lf 24333593221) (lf 55617571) (lf 24333593221) (lf 24333593221)) (node (lf 32930883237) (lf 24474840116) (lf 32930883237) (lf 32930883237)) (node (lf 59093717) (lf 16799551514734) (lf 59093717) (lf 59093717)) (node (lf 213265) (lf 12943168136240) (lf 213265) (lf 213265))) (node (node (lf 7824008820894862) (lf 33323806736) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 8809174868251802) (lf 34150087776) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 54887) (lf 7328538688497676) (lf 54887) (lf 54887)) (lf 197951)))) (node (node (node (node (lf 75397) (lf 221519) (lf 75397) (lf 75397)) (node (lf 84517) (lf 7470927055968280) (lf 84517) (lf 84517)) (node (lf 50165431) (lf 29966258184) (lf 50165431) (lf 50165431)) (node (lf 100003) (lf 11288811948044) (lf 100003) (lf 100003))) (node (node (lf 22722978441) (lf 11564209948176) (lf 22722978441) (lf 22722978441)) (node (lf 49109675) (lf 65073180) (lf 49109675) (lf 49109675)) (node (lf 20748875) (lf 29979918396) (lf 20748875) (lf 20748875)) (node (lf 66969295) (lf 5992633124538388) (lf 66969295) (lf 66969295))) (node (node (lf 10876100109) (lf 13770115026996) (lf 10876100109) (lf 10876100109)) (node (lf 40815054864) (lf 17477328738344) (lf 40815054864) (lf 40815054864)) (node (lf 32940337861) (lf 29985120304) (lf 32940337861) (lf 32940337861)) (node (lf 128635) (lf 8315216164049956) (lf 128635) (lf 128635))) (node (node (lf 41758355) (lf 20438855696) (lf 41758355) (lf 41758355)) (node (lf 33201942195) (lf 25012237366) (lf 33201942195) (lf 33201942195)) (node (lf 113307) (lf 12940772145160) (lf 113307) (lf 113307)) (node (lf 218399) (lf 16380497285180) (lf 218399) (lf 218399)))) (node (node (node (lf 9703941) (lf 211297) (lf 9703941) (lf 9703941)) (node (lf 8033879178167428) (lf 39884824) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 66944695) (lf 12938077042700) (lf 66944695) (lf 66944695)) (node (lf 64342725) (lf 12250870472716) (lf 64342725) (lf 64342725))) (node (node (lf 37558923) (lf 14594741413912) (lf 37558923) (lf 37558923)) (node (lf 14641550885) (lf 24200636446) (lf 14641550885) (lf 14641550885)) (node (lf 10892383815) (lf 14525353983012) (lf 10892383815) (lf 10892383815)) (node (lf 64349875) (lf 8597238751192084) (lf 64349875) (lf 64349875))) (node (node (lf 28093784719) (lf 15417633194038) (lf 28093784719) (lf 28093784719)) (node (lf 6556824359486610) (lf 7471479496140844) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 36375) (lf 14525360274492) (lf 36375) (lf 36375)) (node (lf 17557085600958) (lf 8601226628356132) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 14864921995400) (lf 7259544870211600) (lf 14864921995400) (lf 14864921995400)) (node (lf 31746585) (lf 27697650746) (lf 31746585) (lf 31746585)) (node (lf 24422941) (lf 12250333601800) (lf 24422941) (lf 24422941)) (lf 203051))) (node (node (node (lf 51718789) (lf 199021) (lf 51718789) (lf 51718789)) (node (lf 31052353159) (lf 17063668104220) (lf 31052353159) (lf 31052353159)) (node (lf 5840188786643076100) (lf 14525079779342) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 12674634408824872) (lf 8386818638116876) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 4829408839209325572) (lf 28505319452) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 31855040165) (lf 33327476766) (lf 31855040165) (lf 31855040165)) (node (lf 10892384841) (lf 14525086070822) (lf 10892384841) (lf 10892384841)) (node (lf 32943483573) (lf 22322110502) (lf 32943483573) (lf 32943483573))) (node (node (lf 11416119827) (lf 14595423774792) (lf 11416119827) (lf 11416119827)) (node (lf 16017941) (lf 17477865609260) (lf 16017941) (lf 16017941)) (node (lf 126615) (lf 16383606840388) (lf 126615) (lf 126615)) (node (lf 208131) (lf 16790399770666) (lf 208131) (lf 208131))) (node (node (lf 9998691925767180) (lf 8949356815739920) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 25416263339) (lf 65073228) (lf 25416263339) (lf 25416263339)) (node (lf 30257029793) (lf 8599298724896776) (lf 30257029793) (lf 30257029793)) (lf 198969))) (node (node (node (lf 5509489161) (lf 203659) (lf 5509489161) (lf 5509489161)) (node (lf 12866057) (lf 24447577116) (lf 12866057) (lf 12866057)) (node (lf 102985) (lf 14526155098132) (lf 102985) (lf 102985)) (node (lf 121453) (lf 6696457205206030) (lf 121453) (lf 121453))) (node (node (lf 10611335695) (lf 42810398) (lf 10611335695) (lf 10611335695)) (node (lf 50157199) (lf 24471694376) (lf 50157199) (lf 50157199)) (node (lf 59089609) (lf 15350794586154) (lf 59089609) (lf 59089609)) (node (lf 64874167) (lf 41996336) (lf 64874167) (lf 64874167))) (node (node (lf 12389946041476) (lf 17072537792608) (lf 12389946041476) (lf 12389946041476)) (node (lf 32932981397) (lf 25011713076) (lf 32932981397) (lf 32932981397)) (node (lf 59093705) (lf 5779876012365832) (lf 59093705) (lf 59093705)) (node (lf 198933) (lf 14318905096240) (lf 198933) (lf 198933))) (node (node (lf 42286737) (lf 12389920552984) (lf 42286737) (lf 42286737)) (node (lf 8202770973) (lf 15344343197704) (lf 8202770973) (lf 8202770973)) (node (lf 58947) (lf 11291505739788) (lf 58947) (lf 58947)) (lf 200005)))) (node (node (node (node (lf 75399) (lf 217429) (lf 75399) (lf 75399)) (node (lf 5263725831013024772) (lf 12389926856728) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 97975) (lf 15343538936844) (lf 97975) (lf 97975)) (node (lf 30724709) (lf 5992769489751052) (lf 30724709) (lf 30724709))) (node (node (lf 5921439234722948) (lf 26210244624) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 31590275755) (lf 6555859302240286) (lf 31590275755) (lf 31590275755)) (node (lf 61710027) (lf 55394408) (lf 61710027) (lf 61710027)) (node (lf 66969323) (lf 8314801699702804) (lf 66969323) (lf 66969323))) (node (node (lf 6581131785) (lf 15417364758580) (lf 6581131785) (lf 6581131785)) (node (lf 7932765715) (lf 8951009304419368) (lf 7932765715) (lf 7932765715)) (node (lf 8600134121530564) (lf 32807643184) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 66975419) (lf 13078728564772) (lf 66975419) (lf 66975419))) (node (node (lf 48049799) (lf 17061789054992) (lf 48049799) (lf 48049799)) (node (lf 16930540709014) (lf 47749174) (lf 16930540709014) (lf 16930540709014)) (node (lf 108235) (lf 11288260397064) (lf 108235) (lf 108235)) (lf 202021))) (node (node (node (lf 18094597) (lf 220075) (lf 18094597) (lf 18094597)) (node (lf 10347921624810502) (lf 7895888303269912) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 97468) (lf 15349981412364) (lf 97468) (lf 97468)) (node (lf 29151847) (lf 14312462639116) (lf 29151847) (lf 29151847))) (node (node (lf 40705675) (lf 39880216) (lf 40705675) (lf 40705675)) (node (lf 8200149541) (lf 8949358694788126) (lf 8200149541) (lf 8200149541)) (node (lf 6020685853485732934) (lf 15352403632164) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 16271067733) (lf 8317000722974740) (lf 16271067733) (lf 16271067733))) (node (node (lf 28093784713) (lf 47793718) (lf 28093784713) (lf 28093784713)) (node (lf 8527424342803602) (lf 8738254339730476) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 114393) (lf 29979889724) (lf 114393) (lf 114393)) (node (lf 33354337) (lf 22307430438) (lf 33354337) (lf 33354337))) (node (node (lf 15482395) (lf 22586347536) (lf 15482395) (lf 15482395)) (node (lf 21456596520984) (lf 33334816826) (lf 21456596520984) (lf 21456596520984)) (node (lf 114271) (lf 7330599735944200) (lf 114271) (lf 114271)) (lf 198961))) (node (node (node (lf 3936775) (lf 209261) (lf 3936775) (lf 3936775)) (node (lf 10767909) (lf 17065010286620) (lf 10767909) (lf 10767909)) (node (lf 15696547384002) (lf 29967831054) (lf 15696547384002) (lf 15696547384002)) (node (lf 28628523) (lf 8316587332369420) (lf 28628523) (lf 28628523))) (node (node (lf 23257750155) (lf 99868) (lf 23257750155) (lf 23257750155)) (node (lf 25412586125) (lf 8737566608087080) (lf 25412586125) (lf 25412586125)) (node (lf 10892382737) (lf 29974122534) (lf 10892382737) (lf 10892382737)) (node (lf 8742593090398388) (lf 12942120613930) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 11422413333) (lf 17481633430600) (lf 11422413333) (lf 11422413333)) (node (lf 30698005) (lf 8740315924047916) (lf 30698005) (lf 30698005)) (node (lf 31765077) (lf 31730751592) (lf 31765077) (lf 31765077)) (node (lf 206089) (lf 6909079025907754) (lf 206089) (lf 206089))) (node (node (lf 10069194215795726) (lf 8950593766330384) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 25684698795) (lf 33340059726) (lf 25684698795) (lf 25684698795)) (node (lf 15491736383648) (lf 7328126371634188) (lf 15491736383648) (lf 15491736383648)) (lf 212283))) (node (node (node (lf 4757210232804084740) (lf 213919) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 22726658697) (lf 17479207775260) (lf 22726658697) (lf 22726658697)) (node (lf 10890807817) (lf 16246155302932) (lf 10890807817) (lf 10890807817)) (node (lf 62245549) (lf 6909075267811342) (lf 62245549) (lf 62245549))) (node (node (lf 27821153931) (lf 13425306530856) (lf 27821153931) (lf 27821153931)) (node (lf 62750375) (lf 7894103744345128) (lf 62750375) (lf 62750375)) (node (lf 15421268398224) (lf 29975171114) (lf 15421268398224) (lf 15421268398224)) (node (lf 127609) (lf 12943194355762) (lf 127609) (lf 127609))) (node (node (lf 14592727393412) (lf 58820192) (lf 14592727393412) (lf 14592727393412)) (node (lf 16792832795796) (lf 17066620917812) (lf 16792832795796) (lf 16792832795796)) (node (lf 56988313) (lf 6624300948789256) (lf 56988313) (lf 56988313)) (node (lf 213273) (lf 16792815695920) (lf 213273) (lf 213273))) (node (node (lf 30241272465) (lf 6062590089247768) (lf 30241272465) (lf 30241272465)) (node (lf 21723555584028) (lf 14522662278152) (lf 21723555584028) (lf 21723555584028)) (node (lf 124645) (lf 12940773193740) (lf 124645) (lf 124645)) (lf 209221))))) (node (node (node (node (node (lf 5639) (lf 211277) (lf 5639) (lf 5639)) (node (lf 20003) (lf 8947708622027800) (lf 20003) (lf 20003)) (node (lf 25416001708) (lf 14525078206472) (lf 25416001708) (lf 25416001708)) (node (lf 118467) (lf 16376747056140) (lf 118467) (lf 118467))) (node (node (lf 20573393543) (lf 221567) (lf 20573393543) (lf 20573393543)) (node (lf 44386440) (lf 27669338140) (lf 44386440) (lf 44386440)) (node (lf 5912387943877872648) (lf 28363538470) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 25168269069390) (lf 11291507836948) (lf 25168269069390) (lf 25168269069390))) (node (node (lf 41754251) (lf 17480963652648) (lf 41754251) (lf 41754251)) (node (lf 31988468878) (lf 7472853348814888) (lf 31988468878) (lf 31988468878)) (node (lf 124627) (lf 16797527500842) (lf 124627) (lf 124627)) (node (lf 62057) (lf 11429457447972) (lf 62057) (lf 62057))) (node (node (lf 14429715) (lf 65111672) (lf 14429715) (lf 14429715)) (node (lf 14444071) (lf 28501387316) (lf 14444071) (lf 14444071)) (node (lf 42571) (lf 6624438387743752) (lf 42571) (lf 42571)) (node (lf 217373) (lf 8317004749506610) (lf 217373) (lf 217373)))) (node (node (node (lf 99979) (lf 217431) (lf 99979) (lf 99979)) (node (lf 30781297317) (lf 7260508016634904) (lf 30781297317) (lf 30781297317)) (node (lf 66944671) (lf 15346760174604) (lf 66944671) (lf 66944671)) (node (lf 28625445) (lf 6626363069977612) (lf 28625445) (lf 28625445))) (node (node (lf 7048439728771716) (lf 26212317208) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 88621) (lf 22590017566) (lf 88621) (lf 88621)) (node (lf 10891856397) (lf 14522669618212) (lf 10891856397) (lf 10891856397)) (node (lf 62511312) (lf 8596688995374100) (lf 62511312) (lf 62511312))) (node (node (lf 9575653213215752) (lf 47269428) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 5516420955041973266) (lf 8952246255009832) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 45651) (lf 14527773581362) (lf 45651) (lf 45651)) (node (lf 33355375) (lf 8597240898675748) (lf 33355375) (lf 33355375))) (node (node (lf 21649239689) (lf 6344063994313744) (lf 21649239689) (lf 21649239689)) (node (lf 14445081) (lf 30112530486) (lf 14445081) (lf 14445081)) (node (lf 128667) (lf 6626087655197704) (lf 128667) (lf 128667)) (lf 200999))) (node (node (node (lf 39129733) (lf 207203) (lf 39129733) (lf 39129733)) (node (lf 48059047) (lf 8952244107526168) (lf 48059047) (lf 48059047)) (node (lf 35395) (lf 14521858541582) (lf 35395) (lf 35395)) (node (lf 64868007) (lf 6626912825795596) (lf 64868007) (lf 64868007))) (node (node (lf 7118946179815563) (lf 26219669532) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14642600461) (lf 26885001246) (lf 14642600461) (lf 14642600461)) (node (lf 32132404879) (lf 16383598451748) (lf 32132404879) (lf 32132404879)) (node (lf 13096848483985460) (lf 22053675044) (lf 13096848483985460) (lf 13096848483985460))) (node (node (lf 14315164080264) (lf 14594750326842) (lf 14315164080264) (lf 14315164080264)) (node (lf 30698035) (lf 7471891813004332) (lf 30698035) (lf 30698035)) (node (lf 126675) (lf 28369801278) (lf 126675) (lf 126675)) (node (lf 199939) (lf 8386822127777830) (lf 199939) (lf 199939))) (node (node (lf 49100435) (lf 11839097296912) (lf 49100435) (lf 49100435)) (node (lf 8471209515) (lf 28506630216) (lf 8471209515) (lf 8471209515)) (node (lf 115423) (lf 8386818101245960) (lf 115423) (lf 115423)) (lf 208177))) (node (node (node (lf 37556871) (lf 218023) (lf 37556871) (lf 37556871)) (node (lf 27546151) (lf 23105394716) (lf 27546151) (lf 27546151)) (node (lf 101959) (lf 14522128550932) (lf 101959) (lf 101959)) (node (lf 62248651) (lf 8601223407130636) (lf 62248651) (lf 62248651))) (node (node (lf 23123270282) (lf 12528863702046) (lf 23123270282) (lf 23123270282)) (node (lf 16243074880676) (lf 8738116363905064) (lf 16243074880676) (lf 16243074880676)) (node (lf 13040390673) (lf 28364529706) (lf 13040390673) (lf 13040390673)) (node (lf 31780407) (lf 16378094476330) (lf 31780407) (lf 31780407))) (node (node (lf 4974933053048890372) (lf 99916) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 25414690453) (lf 12531123907636) (lf 25414690453) (lf 25414690453)) (node (lf 31765065) (lf 16386966215788) (lf 31765065) (lf 31765065)) (node (lf 206093) (lf 8597928898754602) (lf 206093) (lf 206093))) (node (node (lf 7821947101064334) (lf 28491950096) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8809175004832922) (lf 34146942036) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 58981) (lf 6273007517968396) (lf 58981) (lf 58981)) (lf 203069)))) (node (node (node (node (lf 4650039322884967428) (lf 213327) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 85667) (lf 22588444696) (lf 85667) (lf 85667)) (node (lf 17062196767) (lf 14527762571272) (lf 17062196767) (lf 17062196767)) (node (lf 120483) (lf 6274107029604364) (lf 120483) (lf 120483))) (node (node (lf 22720877189) (lf 13420736819216) (lf 22720877189) (lf 22720877189)) (node (lf 10492233063875594) (lf 17070915889180) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 14870436743304) (lf 58540080) (lf 14870436743304) (lf 14870436743304)) (node (lf 66969319) (lf 12940775290900) (lf 66969319) (lf 66969319))) (node (node (lf 74257) (lf 51206188) (lf 74257) (lf 74257)) (node (lf 20897309151248) (lf 15415736571944) (lf 20897309151248) (lf 20897309151248)) (node (lf 6128983214411523140) (lf 29980392496) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 33484826840) (lf 6274522567693348) (lf 33484826840) (lf 33484826840))) (node (node (lf 41759383) (lf 6062176698642448) (lf 41759383) (lf 41759383)) (node (lf 5588619561848556566) (lf 34138553396) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 114397) (lf 8313700577454088) (lf 114397) (lf 114397)) (node (lf 213279) (lf 8317006091683900) (lf 213279) (lf 213279)))) (node (node (node (lf 68101) (lf 218459) (lf 68101) (lf 68101)) (node (lf 30783396517) (lf 7261744967225368) (lf 30783396517) (lf 30783396517)) (node (lf 50165407) (lf 15348370793484) (lf 50165407) (lf 50165407)) (node (lf 64346853) (lf 8315212942824460) (lf 64346853) (lf 64346853))) (node (node (lf 19667467) (lf 13425302336536) (lf 19667467) (lf 19667467)) (node (lf 14642600491) (lf 11840976345118) (lf 14642600491) (lf 14642600491)) (node (lf 5984022775292528652) (lf 14523743364132) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 124531) (lf 16237689069588) (lf 124531) (lf 124531))) (node (node (lf 28089589389) (lf 13770115551286) (lf 28089589389) (lf 28089589389)) (node (lf 32662447763) (lf 6556685815015468) (lf 32662447763) (lf 32662447763)) (node (lf 42567) (lf 16247773780018) (lf 42567) (lf 42567)) (node (lf 34291445487) (lf 8597928093448228) (lf 34291445487) (lf 34291445487))) (node (node (lf 14864921996436) (lf 6415119933788176) (lf 14864921996436) (lf 14864921996436)) (node (lf 31747609) (lf 26892341306) (lf 31747609) (lf 31747609)) (node (lf 25475661) (lf 6274518809596936) (lf 25475661) (lf 25475661)) (lf 208167))) (node (node (node (lf 43326085) (lf 204137) (lf 43326085) (lf 43326085)) (node (lf 31052354215) (lf 11566088993820) (lf 31052354215) (lf 31052354215)) (node (lf 100933) (lf 15347297571854) (lf 100933) (lf 100933)) (node (lf 12674634408839208) (lf 7331287467587596) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 10342375949) (lf 26894700572) (lf 10342375949) (lf 10342375949)) (node (lf 14645746189) (lf 27690310686) (lf 14645746189) (lf 14645746189)) (node (lf 8389164252630158) (lf 15347303863334) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 33484557013) (lf 22053703716) (lf 33484557013) (lf 33484557013))) (node (node (lf 47000211) (lf 26894702664) (lf 47000211) (lf 47000211)) (node (lf 15717393957) (lf 14591636576300) (lf 15717393957) (lf 15717393957)) (node (lf 114327) (lf 16383605267518) (lf 114327) (lf 114327)) (node (lf 205711) (lf 13491852304426) (lf 205711) (lf 205711))) (node (node (lf 9996488740972556) (lf 6556819495873552) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 5660817893911712794) (lf 54041676) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 115297) (lf 14311932076040) (lf 115297) (lf 115297)) (lf 205107))) (node (node (node (lf 52252295) (lf 205173) (lf 52252295) (lf 52252295)) (node (lf 10766857) (lf 45111324) (lf 10766857) (lf 10766857)) (node (lf 54366919) (lf 14523739169812) (lf 54366919) (lf 54366919)) (node (lf 62772907) (lf 11289065703438) (lf 62772907) (lf 62772907))) (node (node (lf 4165213707) (lf 14594742986782) (lf 4165213707) (lf 4165213707)) (node (lf 50157223) (lf 7260510164118568) (lf 50157223) (lf 50157223)) (node (lf 59089615) (lf 14525087119402) (lf 59089615) (lf 59089615)) (node (lf 65400551) (lf 25543343152) (lf 65400551) (lf 65400551))) (node (node (lf 28628560517) (lf 55658068) (lf 28628560517) (lf 28628560517)) (node (lf 32930883221) (lf 8949361647578164) (lf 32930883221) (lf 32930883221)) (node (lf 56994505) (lf 5005819820644360) (lf 56994505) (lf 56994505)) (node (lf 216337) (lf 16241715602480) (lf 216337) (lf 216337))) (node (node (lf 7824008685366414) (lf 34129116176) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 96829) (lf 34156379256) (lf 96829) (lf 96829)) (node (lf 58983) (lf 8313701114325004) (lf 58983) (lf 58983)) (lf 209815)))) (node (node (node (node (lf 83589) (lf 211285) (lf 83589) (lf 83589)) (node (lf 7125357093) (lf 7893139524179992) (lf 7125357093) (lf 7125357093)) (node (lf 97979) (lf 16246152157192) (lf 97979) (lf 97979)) (node (lf 8530729332999330) (lf 8314800625960972) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 27017945737) (lf 13424763366416) (lf 27017945737) (lf 27017945737)) (node (lf 45438603) (lf 66649116) (lf 45438603) (lf 45438603)) (node (lf 20223499) (lf 25543353918) (lf 20223499) (lf 20223499)) (node (lf 130799) (lf 11289871009812) (lf 130799) (lf 130799))) (node (node (lf 6581132809) (lf 26219681844) (lf 6581132809) (lf 6581132809)) (node (lf 20897309151248) (lf 7895478133890088) (lf 20897309151248) (lf 20897309151248)) (node (lf 32941386437) (lf 58511408) (lf 32941386437) (lf 32941386437)) (node (lf 33355323) (lf 8596691142857764) (lf 33355323) (lf 33355323))) (node (node (lf 48049811) (lf 8947295231422480) (lf 48049811) (lf 48049811)) (node (lf 24608853655) (lf 8949636793922614) (lf 24608853655) (lf 24608853655)) (node (lf 114379) (lf 13490527963144) (lf 114379) (lf 114379)) (node (lf 220447) (lf 8601229849581628) (lf 220447) (lf 220447)))) (node (node (node (lf 18092549) (lf 213345) (lf 18092549) (lf 18092549)) (node (lf 8034428933981316) (lf 17475181254680) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 66944671) (lf 15349712975884) (lf 66944671) (lf 66944671)) (node (lf 64342693) (lf 12938067861516) (lf 64342693) (lf 64342693))) (node (node (lf 40704651) (lf 15419375140888) (lf 40704651) (lf 40704651)) (node (lf 8199099917) (lf 8949221255833630) (lf 8199099917) (lf 8199099917)) (node (lf 10892383759) (lf 15349987703844) (lf 10892383759) (lf 10892383759)) (node (lf 8813030826419378) (lf 8316450967156756) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 21647137417) (lf 15419383005238) (lf 21647137417) (lf 21647137417)) (node (lf 8527424343074466) (lf 24204306476) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 60951) (lf 14526165583932) (lf 60951) (lf 60951)) (node (lf 17557083503806) (lf 11704603792422) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 79387) (lf 7470651104317456) (lf 79387) (lf 79387)) (node (lf 31740441) (lf 28502960186) (lf 31740441) (lf 31740441)) (node (lf 24418845) (lf 12937530990600) (lf 24418845) (lf 24418845)) (lf 204075))) (node (node (node (lf 51726981) (lf 200045) (lf 51726981) (lf 51726981)) (node (lf 8104935117636742) (lf 41434140) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 5840189336398889988) (lf 14525348215822) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 12674634408300584) (lf 8597924872222732) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 4830535838627795972) (lf 30115938332) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 25412589197) (lf 34132786206) (lf 25412589197) (lf 25412589197)) (node (lf 13040393805) (lf 14525354507302) (lf 13040393805) (lf 13040393805)) (node (lf 17075377129684) (lf 12941583743014) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 3898878469) (lf 15420057501768) (lf 3898878469) (lf 3898878469)) (node (lf 30702133) (lf 7473266202549292) (lf 30702133) (lf 30702133)) (node (lf 8670640303869078) (lf 16795923703876) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 209815) (lf 6626916852327466) (lf 209815) (lf 209815))) (node (node (lf 5119330265992800268) (lf 25002275856) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 25416263323) (lf 66649164) (lf 25416263323) (lf 25416263323)) (node (lf 30255981217) (lf 11014211902476) (lf 30255981217) (lf 30255981217)) (lf 205113))) (node (node (node (lf 9804456457) (lf 215971) (lf 9804456457) (lf 9804456457)) (node (lf 27550249) (lf 15417615608860) (lf 27550249) (lf 27550249)) (node (lf 10890808901) (lf 14527765717012) (lf 10890808901) (lf 10890808901)) (node (lf 25028547102764) (lf 6626363338413070) (lf 25028547102764) (lf 25028547102764))) (node (node (lf 10611334663) (lf 51199006) (lf 10611334663) (lf 10611334663)) (node (lf 62750379) (lf 8949360036965416) (lf 62750379) (lf 62750379)) (node (lf 30253879953) (lf 14527771484202) (lf 30253879953) (lf 30253879953)) (node (lf 66973415) (lf 31717382192) (lf 66973415) (lf 66973415))) (node (node (lf 14588969297028) (lf 58769443) (lf 14588969297028) (lf 14588969297028)) (node (lf 32930876053) (lf 26890768436) (lf 32930876053) (lf 32930876053)) (node (lf 65389273) (lf 5990982246471688) (lf 65389273) (lf 65389273)) (node (lf 202005) (lf 25260226608) (lf 202005) (lf 202005))) (node (node (lf 30241275537) (lf 20421031960) (lf 30241275537) (lf 30241275537)) (node (lf 8201198109) (lf 14521856968712) (lf 8201198109) (lf 8201198109)) (node (lf 6381115388755739682) (lf 11703822603276) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 202053)))) (node (node (node (node (lf 83591) (lf 221525) (lf 83591) (lf 83591)) (node (lf 5263726380768838660) (lf 7260370577680408) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 50163359) (lf 15344344246284) (lf 50163359) (lf 50163359)) (node (lf 27576901) (lf 11426236222476) (lf 27576901) (lf 27576901))) (node (node (lf 7047339141565572) (lf 15419373043728) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 49108619) (lf 11566098436126) (lf 49108619) (lf 49108619)) (node (lf 54367883) (lf 31733923948) (lf 54367883) (lf 54367883)) (node (lf 66969295) (lf 8596276678510612) (lf 66969295) (lf 66969295))) (node (node (lf 10876099081) (lf 15419382480948) (lf 10876099081) (lf 10876099081)) (node (lf 7933290003) (lf 8740315387177000) (lf 7933290003) (lf 7933290003)) (node (lf 7755433910044820) (lf 14525089216562) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 65922747) (lf 22038994980) (lf 65922747) (lf 65922747))) (node (node (lf 6414433838244998) (lf 37763088) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 16929599868054) (lf 17479207786550) (lf 16929599868054) (lf 16929599868054)) (node (lf 128723) (lf 6625950216243208) (lf 128723) (lf 128723)) (lf 204069))) (node (node (node (lf 9710085) (lf 221537) (lf 9710085) (lf 9710085)) (node (lf 10351222039006754) (lf 8740313239693336) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 49903776) (lf 15352397340684) (lf 49903776) (lf 49903776)) (node (lf 27577895) (lf 18817769484) (lf 27577895) (lf 27577895))) (node (node (lf 44899979) (lf 51195928) (lf 44899979) (lf 44899979)) (node (lf 6588484109) (lf 7471889933956126) (lf 6588484109) (lf 6588484109)) (node (lf 6020121941324106766) (lf 28362985508) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 16271059509) (lf 8598475701782548) (lf 16271059509) (lf 16271059509))) (node (node (lf 11014615144584) (lf 51211318) (lf 11014615144584) (lf 11014615144584)) (node (lf 92725) (lf 24472742956) (lf 92725) (lf 92725)) (node (lf 111303) (lf 16246165788732) (lf 111303) (lf 111303)) (node (lf 100727928) (lf 6909078489036838) (lf 100727928) (lf 100727928))) (node (node (lf 15480339) (lf 8948394743058448) (lf 15480339) (lf 15480339)) (node (lf 95803) (lf 34140126266) (lf 95803) (lf 95803)) (node (lf 49759) (lf 8315762161771528) (lf 49759) (lf 49759)) (lf 201009))) (node (node (node (lf 10228231) (lf 197999) (lf 10228231) (lf 10228231)) (node (lf 12866087) (lf 44060700) (lf 12866087) (lf 12866087)) (node (lf 14595424355460) (lf 16246153730062) (lf 14595424355460) (lf 14595424355460)) (node (lf 29152811) (lf 8598062311177228) (lf 29152811) (lf 29152811))) (node (node (lf 23257750149) (lf 34142485532) (lf 23257750149) (lf 23257750149)) (node (lf 31859235493) (lf 23129511976) (lf 31859235493) (lf 31859235493)) (node (lf 13040393745) (lf 16246160021542) (lf 13040393745) (lf 13040393745)) (node (lf 16868812368052) (lf 13491876431914) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 11416119813) (lf 17481641819208) (lf 11416119813) (lf 11416119813)) (node (lf 8201194005) (lf 28499290156) (lf 8201194005) (lf 8201194005)) (node (lf 23374361) (lf 31733897320) (lf 23374361) (lf 23374361)) (node (lf 208137) (lf 7331291494119466) (lf 208137) (lf 208137))) (node (node (lf 10069198377858070) (lf 17061789079568) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 25145726619) (lf 34145369166) (lf 25145726619) (lf 25145726619)) (node (lf 15491736379552) (lf 11015017211916) (lf 15491736379552) (lf 15491736379552)) (lf 215355))) (node (node (node (lf 4758337232222555140) (lf 210303) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 22726396040) (lf 17067426214940) (lf 22726396040) (lf 22726396040)) (node (lf 14112033289) (lf 16383594257428) (lf 14112033289) (lf 14112033289)) (node (lf 31871060140) (lf 7331287736023054) (lf 31871060140) (lf 31871060140))) (node (node (lf 38084231) (lf 13770111881256) (lf 38084231) (lf 38084231)) (node (lf 62738063) (lf 25008567336) (lf 62738063) (lf 62738063)) (node (lf 43603) (lf 16246161070122) (lf 43603) (lf 43603)) (node (lf 31780457) (lf 25274929212) (lf 31780457) (lf 31780457))) (node (node (lf 14592728181380) (lf 17484863044704) (lf 14592728181380) (lf 14592728181380)) (node (lf 16791892478100) (lf 47224884) (lf 16791892478100) (lf 16791892478100)) (node (lf 65385113) (lf 6694669693491208) (lf 65385113) (lf 65385113)) (node (lf 214297) (lf 16243326221360) (lf 214297) (lf 214297))) (node (node (lf 59064985) (lf 6344065068055576) (lf 59064985) (lf 59064985)) (node (lf 49641141) (lf 15347295998984) (lf 49641141) (lf 49641141)) (node (lf 117443) (lf 13490529011724) (lf 117443) (lf 117443)) (lf 211273))))) (node (node (node (node (node (lf 9735) (lf 212301) (lf 9735) (lf 9735)) (node (lf 22051) (lf 6344752262828056) (lf 22051) (lf 22051)) (node (lf 97855) (lf 14525346642952) (lf 97855) (lf 97855)) (node (lf 118435) (lf 16789063919628) (lf 118435) (lf 118435))) (node (node (lf 22720877191) (lf 199041) (lf 22720877191) (lf 22720877191)) (node (lf 87595) (lf 33317492764) (lf 87595) (lf 87595)) (node (lf 28104297097) (lf 28364587050) (lf 28104297097) (lf 28104297097)) (node (lf 66969323) (lf 11703824700436) (lf 66969323) (lf 66969323))) (node (node (lf 41754247) (lf 15419380383788) (lf 41754247) (lf 41754247)) (node (lf 31993713806) (lf 7895065817026600) (lf 31993713806) (lf 31993713806)) (node (lf 108179) (lf 29977240624) (lf 108179) (lf 108179)) (node (lf 33484826840) (lf 6626091413294116) (lf 33484826840) (lf 33484826840))) (node (node (lf 8138247) (lf 66668158) (lf 8138247) (lf 8138247)) (node (lf 16543271) (lf 8741141631516724) (lf 16543271) (lf 16543271)) (node (lf 42523) (lf 7328125834763272) (lf 42523) (lf 42523)) (node (lf 218397) (lf 16241715630130) (lf 218397) (lf 218397)))) (node (node (node (lf 83603) (lf 210267) (lf 83603) (lf 83603)) (node (lf 24337795717) (lf 24467500056) (lf 24337795717) (lf 24337795717)) (node (lf 50165431) (lf 14522663326732) (lf 50165431) (lf 50165431)) (node (lf 30722629) (lf 6696731814679564) (lf 30722629) (lf 30722629))) (node (node (lf 71179) (lf 13421544225816) (lf 71179) (lf 71179)) (node (lf 6588487205) (lf 6415396690745374) (lf 6588487205) (lf 6588487205)) (node (lf 14651005453) (lf 15347303339044) (lf 14651005453) (lf 14651005453)) (node (lf 62511312) (lf 12251944214548) (lf 62511312) (lf 62511312))) (node (node (lf 9575653213214728) (lf 51210292) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 25146780339) (lf 33330098216) (lf 25146780339) (lf 25146780339)) (node (lf 45639) (lf 28366655538) (lf 45639) (lf 45639)) (node (lf 33353279) (lf 12941300627492) (lf 33353279) (lf 33353279))) (node (node (lf 21649238665) (lf 7047751441333264) (lf 21649238665) (lf 21649238665)) (node (lf 31747637) (lf 8952248134058038) (lf 31747637) (lf 31747637)) (node (lf 8811378329097370) (lf 7329775102217224) (lf 8811378329097370) (lf 8811378329097370)) (lf 202023))) (node (node (node (lf 43324037) (lf 199017) (lf 43324037) (lf 43324037)) (node (lf 44387975) (lf 33325903896) (lf 44387975) (lf 44387975)) (node (lf 101059) (lf 15346492262414) (lf 101059) (lf 101059)) (node (lf 60657319) (lf 8315762698642444) (lf 60657319) (lf 60657319))) (node (node (lf 72205) (lf 24470383644) (lf 72205) (lf 72205)) (node (lf 8199096845) (lf 8950595645378590) (lf 8199096845) (lf 8199096845)) (node (lf 8389164252632262) (lf 16385209064484) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 33484564181) (lf 12254120535076) (lf 33484564181) (lf 33484564181))) (node (node (lf 13380115) (lf 15419384053818) (lf 13380115) (lf 13380115)) (node (lf 8201201189) (lf 25009615916) (lf 8201201189) (lf 8201201189)) (node (lf 108183) (lf 29980414014) (lf 108183) (lf 108183)) (node (lf 201607) (lf 12254897004586) (lf 201607) (lf 201607))) (node (node (lf 49100427) (lf 23123220496) (lf 49100427) (lf 49100427)) (node (lf 7932237339) (lf 30117249096) (lf 7932237339) (lf 7932237339)) (node (lf 114383) (lf 6909211901459464) (lf 114383) (lf 114383)) (lf 197939))) (node (node (node (lf 39654023) (lf 199029) (lf 39654023) (lf 39654023)) (node (lf 14103629321) (lf 14179318126620) (lf 14103629321) (lf 14103629321)) (node (lf 20746823) (lf 14522665423892) (lf 20746823) (lf 20746823)) (node (lf 62248619) (lf 8313701382760462) (lf 62248619) (lf 62248619))) (node (node (lf 23122482308) (lf 13424767036446) (lf 23122482308) (lf 23122482308)) (node (lf 16241060825228) (lf 24203257896) (lf 16241060825228) (lf 16241060825228)) (node (lf 30253883081) (lf 29975142442) (lf 30253883081) (lf 30253883081)) (node (lf 33353271) (lf 16790411339818) (lf 33353271) (lf 33353271))) (node (node (lf 28628560531) (lf 34142485580) (lf 28628560531) (lf 28628560531)) (node (lf 32932981427) (lf 7260511774731316) (lf 32932981427) (lf 32932981427)) (node (lf 23368217) (lf 16386969361516) (lf 23368217) (lf 23368217)) (node (lf 206095) (lf 16240641888298) (lf 206095) (lf 206095))) (node (node (lf 7824008820896918) (lf 30102568976) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8809175004828826) (lf 33344778336) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 51779) (lf 6624851241478156) (lf 51779) (lf 51779)) (lf 205117)))) (node (node (node (node (lf 69253) (lf 215375) (lf 69253) (lf 69253)) (node (lf 87715) (lf 6415395885439000) (lf 87715) (lf 87715)) (node (lf 17062194719) (lf 15352396292104) (lf 17062194719) (lf 17062194719)) (node (lf 124611) (lf 6625950753114124) (lf 124611) (lf 124611))) (node (node (lf 27015844485) (lf 26210220048) (lf 27015844485) (lf 27015844485)) (node (lf 5372024290913567754) (lf 55617564) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 14871377054856) (lf 28366684210) (lf 14871377054856) (lf 14871377054856)) (node (lf 62770895) (lf 13490531108884) (lf 62770895) (lf 62770895))) (node (node (lf 2285640201) (lf 13424772803636) (lf 2285640201) (lf 2285640201)) (node (lf 40815056936) (lf 17065010305064) (lf 40815056936) (lf 40815056936)) (node (lf 6128138514200037396) (lf 28371355696) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 65400024) (lf 6626366291203108) (lf 65400024) (lf 65400024))) (node (node (lf 40185479) (lf 6554757911556112) (lf 40185479) (lf 40185479)) (node (lf 25683650215) (lf 7894105623393334) (lf 25683650215) (lf 25683650215)) (node (lf 113355) (lf 11703821554696) (lf 113355) (lf 113355)) (node (lf 215327) (lf 8387374836385852) (lf 215327) (lf 215327)))) (node (node (node (lf 3412485) (lf 221531) (lf 3412485) (lf 3412485)) (node (lf 6345029317903492) (lf 7472851201331224) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 34275686047) (lf 12938073896972) (lf 34275686047) (lf 34275686047)) (node (lf 62245573) (lf 8385581687526412) (lf 62245573) (lf 62245573))) (node (node (lf 11279883) (lf 13770107686936) (lf 11279883) (lf 11279883)) (node (lf 8199099941) (lf 23126890526) (lf 8199099941) (lf 8199099941)) (node (lf 5984586550283113484) (lf 14525085546532) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 30729779) (lf 16787446980628) (lf 30729779) (lf 30729779))) (node (node (lf 21647138441) (lf 26220206134) (lf 21647138441) (lf 21647138441)) (node (lf 25146779283) (lf 12392611211308) (lf 25146779283) (lf 25146779283)) (node (lf 42519) (lf 16383602121778) (lf 42519) (lf 42519)) (node (lf 34291445439) (lf 8316590553594916) (lf 34291445439) (lf 34291445439))) (node (node (lf 14863981684872) (lf 6555857423192080) (lf 14863981684872) (lf 14863981684872)) (node (lf 13914649) (lf 48797754) (lf 13914649) (lf 13914649)) (node (lf 25475613) (lf 6626362533106696) (lf 25475613) (lf 25475613)) (lf 197931))) (node (node (node (lf 51714693) (lf 207209) (lf 51714693) (lf 51714693)) (node (lf 48057991) (lf 11840967949340) (lf 48057991) (lf 48057991)) (node (lf 11428729413) (lf 29967802382) (lf 11428729413) (lf 11428729413)) (node (lf 12673603213496360) (lf 12938079401996) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 10346570253) (lf 51157020) (lf 10346570253) (lf 10346570253)) (node (lf 25412589221) (lf 28495620126) (lf 25412589221) (lf 25412589221)) (node (lf 8389164117101710) (lf 29974093862) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 33484556981) (lf 16239850215460) (lf 33484556981) (lf 33484556981))) (node (node (lf 76309) (lf 14183106911304) (lf 76309) (lf 76309)) (node (lf 15717393941) (lf 17065547175980) (lf 15717393941) (lf 15717393941)) (node (lf 126663) (lf 14527778299972) (lf 126663) (lf 126663)) (node (lf 206083) (lf 22844301354) (lf 206083) (lf 206083))) (node (node (lf 9998687764228108) (lf 7049400708787216) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 25685227187) (lf 55617612) (lf 25685227187) (lf 25685227187)) (node (lf 12391577405141072) (lf 8317823746088968) (lf 12391577405141072) (lf 12391577405141072)) (lf 210231))) (node (node (node (lf 6977933276680327) (lf 207221) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 27546149) (lf 12531118139420) (lf 27546149) (lf 27546149)) (node (lf 60658375) (lf 14525081352212) (lf 60658375) (lf 60658375)) (node (lf 61707947) (lf 6625951021549582) (lf 61707947) (lf 61707947))) (node (node (lf 4165213703) (lf 15419376713758) (lf 4165213703) (lf 4165213703)) (node (lf 44912271) (lf 7471616398224424) (lf 44912271) (lf 44912271)) (node (lf 30253883025) (lf 14525355555882) (lf 30253883025) (lf 30253883025)) (node (lf 65400503) (lf 26348652592) (lf 65400503) (lf 65400503))) (node (node (lf 28635902613) (lf 55617603) (lf 28635902613) (lf 28635902613)) (node (lf 25414683285) (lf 12806001816628) (lf 25414683285) (lf 25414683285)) (node (lf 65385173) (lf 5216926054750216) (lf 65385173) (lf 65385173)) (node (lf 220433) (lf 16791473513520) (lf 220433) (lf 220433))) (node (node (lf 42286745) (lf 11565283686424) (lf 42286745) (lf 42286745)) (node (lf 8202775085) (lf 15343269451784) (lf 8202775085) (lf 8202775085)) (node (lf 58987) (lf 8384069859026956) (lf 58987) (lf 58987)) (lf 222127)))) (node (node (node (node (lf 99973) (lf 212309) (lf 99973) (lf 99973)) (node (lf 5262036981152760836) (lf 23125317656) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 50165407) (lf 16247762769928) (lf 50165407) (lf 50165407)) (node (lf 117349) (lf 8385169370662924) (lf 117349) (lf 117349))) (node (node (lf 27022140041) (lf 13425300239376) (lf 27022140041) (lf 27022140041)) (node (lf 61692587) (lf 6344753068134430) (lf 61692587) (lf 61692587)) (node (lf 28089931) (lf 27959273040) (lf 28089931) (lf 28089931)) (node (lf 122575) (lf 6274108103346196) (lf 122575) (lf 122575))) (node (node (lf 10876100105) (lf 14180414168116) (lf 10876100105) (lf 10876100105)) (node (lf 91699) (lf 8739903070313512) (lf 91699) (lf 91699)) (node (lf 32941386389) (lf 31733897264) (lf 32941386389) (lf 32941386389)) (node (lf 66975475) (lf 12254091698212) (lf 66975475) (lf 66975475))) (node (node (lf 41758343) (lf 11564209944592) (lf 41758343) (lf 41758343)) (node (lf 13081309170838) (lf 7261748993757238) (lf 13081309170838) (lf 13081309170838)) (node (lf 128735) (lf 14315161690120) (lf 128735) (lf 128735)) (lf 198949))) (node (node (node (lf 5511685) (lf 215393) (lf 5511685) (lf 5511685)) (node (lf 8034429470852228) (lf 27688737816) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 50166433) (lf 13075512851468) (lf 50166433) (lf 50166433)) (node (lf 60132005) (lf 13075507339276) (lf 60132005) (lf 60132005))) (node (node (lf 44898955) (lf 39863832) (lf 44898955) (lf 44898955)) (node (lf 14645746219) (lf 7260508821941278) (lf 14645746219) (lf 14645746219)) (node (lf 14919441991) (lf 14526159292452) (lf 14919441991) (lf 14919441991)) (node (lf 125557) (lf 8597925945964564) (lf 125557) (lf 125557))) (node (node (lf 28089588361) (lf 17066900647990) (lf 28089588361) (lf 28089588361)) (node (lf 8527149196461202) (lf 6556823253969964) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 6165082517612825622) (lf 14527776202812) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 17556546632894) (lf 6626366559638566) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 8141339) (lf 7892863572529168) (lf 8141339) (lf 8141339)) (node (lf 21447738150936) (lf 8741142436823098) (lf 21447738150936) (lf 21447738150936)) (node (lf 59095765) (lf 14311925768200) (lf 59095765) (lf 59095765)) (lf 207147))) (node (node (node (lf 6907426824589445) (lf 203117) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 86569) (lf 12392068042780) (lf 86569) (lf 86569)) (node (lf 5840189336935760900) (lf 15349981936654) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 120427) (lf 6909212438330380) (lf 120427) (lf 120427))) (node (node (lf 4830535840238408708) (lf 33328787484) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 31859235499) (lf 6556135522326568) (lf 31859235499) (lf 31859235499)) (node (lf 10892384785) (lf 14526159816742) (lf 10892384785) (lf 10892384785)) (node (lf 17075377129652) (lf 22858981418) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 7121154581) (lf 52512328) (lf 7121154581) (lf 7121154581)) (node (lf 13912597) (lf 27693980716) (lf 13912597) (lf 13912597)) (node (lf 25473621) (lf 28374519888) (lf 25473621) (lf 25473621)) (node (lf 198921) (lf 8315766725174314) (lf 198921) (lf 198921))) (node (node (lf 9998691925764108) (lf 8949631693648912) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 25416259227) (lf 28508203086) (lf 25416259227) (lf 25416259227)) (node (lf 15491736383696) (lf 9776968768524) (lf 15491736383696) (lf 15491736383696)) (lf 208185))) (node (node (node (lf 9808650761) (lf 199555) (lf 9808650761) (lf 9808650761)) (node (lf 14105727497) (lf 17066889341980) (lf 14105727497) (lf 14105727497)) (node (lf 9816541705) (lf 28358791188) (lf 9816541705) (lf 9816541705)) (node (lf 12814616116631596) (lf 12938336296974) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 9505142734590982) (lf 17480961031198) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 62740111) (lf 12804391203880) (lf 62740111) (lf 62740111)) (node (lf 54891153) (lf 15352405205034) (lf 54891153) (lf 54891153)) (node (lf 66973367) (lf 31985818672) (lf 66973367) (lf 66973367))) (node (node (lf 14592728181394) (lf 58803808) (lf 14592728181394) (lf 14592728181394)) (node (lf 12943601780884) (lf 8950598598168628) (lf 12943601780884) (lf 12943601780884)) (node (lf 59093657) (lf 9638992943112) (lf 59093657) (lf 59093657)) (node (lf 205077) (lf 16243057784880) (lf 205077) (lf 205077))) (node (node (lf 59064991) (lf 39860248) (lf 59064991) (lf 59064991)) (node (lf 11122461266434076) (lf 15346490689544) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 118501) (lf 21511561228) (lf 118501) (lf 118501)) (lf 204101)))) (node (node (node (node (lf 99975) (lf 210263) (lf 99975) (lf 99975)) (node (lf 5263726381305709572) (lf 7893689279997976) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 66944695) (lf 29972568076) (lf 66944695) (lf 66944695)) (node (lf 27576869) (lf 6626088192068620) (lf 27576869) (lf 27576869))) (node (node (lf 7048438653193348) (lf 42803216) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 61699755) (lf 7259546749259806) (lf 61699755) (lf 61699755)) (node (lf 16108059722890) (lf 32807665780) (lf 16108059722890) (lf 16108059722890)) (node (lf 62773969) (lf 11702187873300) (lf 62773969) (lf 62773969))) (node (node (lf 10884489741) (lf 17066632212532) (lf 10884489741) (lf 10884489741)) (node (lf 5514450355327091730) (lf 28498241576) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 8600134121530516) (lf 13080613125170) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 65918651) (lf 16239836553252) (lf 65918651) (lf 65918651))) (node (node (lf 78361) (lf 17474107488272) (lf 78361) (lf 78361)) (node (lf 16930540702870) (lf 27696602166) (lf 16930540702870) (lf 16930540702870)) (node (lf 108187) (lf 7329637663262728) (lf 108187) (lf 108187)) (lf 207141))) (node (node (node (lf 18098693) (lf 197987) (lf 18098693) (lf 18098693)) (node (lf 10351220159693830) (lf 28494047256) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 49903776) (lf 29967306764) (lf 49903776) (lf 49903776)) (node (lf 29150759) (lf 16236615327756) (lf 29150759) (lf 29150759))) (node (node (lf 53288587) (lf 17480959458328) (lf 53288587) (lf 53288587)) (node (lf 14642600485) (lf 8738527338591262) (lf 14642600485) (lf 14642600485)) (node (lf 6020685853485732878) (lf 29973598244) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 13096848487663668) (lf 16237689098260) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 14313150027912) (lf 17480967322678) (lf 14313150027912) (lf 14313150027912)) (node (lf 16017971) (lf 8949360573836332) (lf 16017971) (lf 16017971)) (node (lf 126681) (lf 16247776401468) (lf 126681) (lf 126681)) (node (lf 100724832) (lf 7331290957248550) (lf 100724832) (lf 100724832))) (node (node (lf 41760403) (lf 6345026066995216) (lf 41760403) (lf 41760403)) (node (lf 8471737907) (lf 52467784) (lf 8471737907) (lf 8471737907)) (node (lf 48719) (lf 7331286930716680) (lf 48719) (lf 48719)) (lf 203057))) (node (node (node (lf 10231303) (lf 204143) (lf 10231303) (lf 10231303)) (node (lf 6587436553) (lf 17477328719900) (lf 6587436553) (lf 6587436553)) (node (lf 15694935983236) (lf 16383592684558) (lf 15694935983236) (lf 15694935983236)) (node (lf 28087851) (lf 7331837223405580) (lf 28087851) (lf 28087851))) (node (node (lf 11839114384516) (lf 11566088996382) (lf 11839114384516) (lf 11839114384516)) (node (lf 31855037069) (lf 12392074340392) (lf 31855037069) (lf 31855037069)) (node (lf 13040392777) (lf 16247770634278) (lf 13040392777) (lf 13040392777)) (node (lf 17075373451444) (lf 14316510158890) (lf 17075373451444) (lf 17075373451444))) (node (node (lf 11422415381) (lf 27700010060) (lf 11422415381) (lf 11422415381)) (node (lf 15719492133) (lf 30109909036) (lf 15719492133) (lf 15719492133)) (node (lf 25473609) (lf 31999188072) (lf 25473609) (lf 25473609)) (node (lf 198925) (lf 12942105933866) (lf 198925) (lf 198925))) (node (node (lf 10069198377858062) (lf 37787664) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 33737762475) (lf 8741145926484052) (lf 33737762475) (lf 33737762475)) (node (lf 15491735330976) (lf 5780426305054732) (lf 15491735330976) (lf 15491735330976)) (lf 219451))) (node (node (node (lf 4758337233296296964) (lf 211867) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 44387492) (lf 48788508) (lf 44387492) (lf 44387492)) (node (lf 14114132489) (lf 16795911120916) (lf 14114132489) (lf 14114132489)) (node (lf 122479) (lf 12938347837454) (lf 122479) (lf 122479))) (node (node (lf 41755279) (lf 15419379335208) (lf 41755279) (lf 41755279)) (node (lf 62750351) (lf 8949634914874408) (lf 62750351) (lf 62750351)) (node (lf 42515) (lf 16247771682858) (lf 42515) (lf 42515)) (node (lf 31779433) (lf 16243071440956) (lf 31779433) (lf 31779433))) (node (node (lf 77335) (lf 65073187) (lf 77335) (lf 77335)) (node (lf 16792832788628) (lf 27696077876) (lf 16792832788628) (lf 16792832788628)) (node (lf 47699) (lf 7327988395808776) (lf 47699) (lf 47699)) (node (lf 211229) (lf 16244131530800) (lf 211229) (lf 211229))) (node (node (lf 59064977) (lf 7047752515075096) (lf 59064977) (lf 59064977)) (node (lf 49641133) (lf 29966229512) (lf 49641133) (lf 49641133)) (node (lf 117411) (lf 14315162738700) (lf 117411) (lf 117411)) (lf 213321))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31190b514ddb6231a84161f687861749b7602686d611a44a76d88c6a10585ba6df84a61de87866dd86d67ef802611a44a716f9afe16e9b7e6d8840e06b85361ba84a514dc5be6bf85ba6df9b621038c6a06b841611a80a2129dfee6c541af105867a1299f4a1de85361ef854a3a8846a00986c26e981ae7ef85a616e9b766d887866df46c319e85361058ea211a80a26c5809a6bf805a1ef854a8079b9622284a631386c26df859e16e9b626e78fea05589521469fd27ea4ea31ef8c6a6e98ea26bf85b680c4ea31ef854a14d8c623a89b626e78fea30b867a8079b96129938b055895242dccee4298e863d785191efc53619e9b6e10584621178c620269b9e811938914dc4a67d2877a19e841614da00a6dd90b66e986b61ef50b71059fad1efdb16028829a11b8bf619c4667105866514dd81e6dd84a67d2877a19e841614d9b9e16e9b7e1a986aa6c59ba60a69fbd14dc7be6d8854a6079b7614d9b7e16d9afe0558cb612990b5607c4a615287be7d29b621e19b7e16d9afe05585ba6e79b6232d90b780385191efc59e6df853680e9b751eeceaa42d453714d829a81045371299f4a1de867a105981d14cd0ee3d144a719e841610384126d89b768009fb2112859e6df86a61aa9b166e9829a7ef8d6614c85361ed87be1ee84a57ecc4126dd840e6d8867a1059fb26c580a20a6846e2fd8c6a19ca0366e960031039b6219e84168008ea231885a611860031049b761039b62105854a806845d3a8c1ae4e28ea26e95f4b19e9b6e105a0027d2854a118845e318809a6e7a0471629afd7d2c67a80084167d28c62118846a16e80a26dfa0431a99b157d2e00206b9ba64e28ea26d89b9e3109f4a4298e863d7a015807c41602a8c6e11a538b06b9ba619e841611780a21ad9b153fac1ae6e99b9e19e9b6e1058cb232d9ba26d88ea27ee845e6e5809a6bf85ee3b2c9524e24ea3167a03106bdb9e19e841631a846211a805a02680aa0289afe6e59b1606b8cb680741af6e78c46254888a33b90ae42c8e963a88fea3b288ae0af81ae055a01f8079b61800e0026dd867e1a1868a80ea00a6df9b166e99b62152844616d85ba8059afe6e78f5e32d8e86429a04233b8c326e64f4f3a58f4d802c67a10586861a29b168029ba5810c95280fccd66e5603b19e841619f86861a29b7e6c59ba6167a00b0288c6a11b600319e9b6e105a0026c580a20a6a00a11b8bf63188c6a19c9b9e6e9a03a7edc55a1619fb66d8603b12b861e3dd8e863d7a02e6d8a0371e9a0331aa9b7d80bccb614560233318cca2d3600b8089b628058f5e3a18f76152a009805c54a8059b6d808e0026c5829a19e84161679b7e808981f7ef981d808c59e6df844a1ed87be1ee853214da022359981d80ac61e809cf4643b8f75808db7e19e84a6607c6aa6e944a71059f320a680a2606981e12988962d38a2e0bd44a730a80561298c2a0158df20cd873d800e0026d89fb2807c59e1a99b7d7ecc41619e9fb1806c09a6bf80226db8416160858a6df9b9e7f6c7a67f660131058c6a359846e009866d800e012800601780185166bf8cb616f9b9d804c54a1a99b7e16d85ba6bf9b9e0558cb6147a00f3d78e863dda00b12b861e6db60031ada0026e960070558556144600312b867a6db841631a846e0269afe05585561449fff3d78e863dd861d7fecf4a7fdd0f23d85ff31e0878a6dd86c66df463f0a3863d3e6ce9a3e65fef0e5815615a87ee1449feb7f48fc17f9c7723e390ee3e94ebf7f48ebd7e8c4161b19fa17f8c88e02a8c6e22f5fdf2848a166e588c322380aa31b88c17f6ccce1515fd72b78a417f4d0ee3d74f9343c8f917f3c41200380b2191870212a448310484ca1c284817f2df923d18e864238c99120c48200386457f1d0623b25fc34398fe97efcd6619c5fbb10580aa31b8465337d0e63cd418733781861515fb71e99b7d7ecc6a61a186b66df9b766e987a67ebcc6a3598672009846d7eacebe3f881ae0af88ad421ce964218be97e9cc623525fa31e78667199866a0098bf611b5f9f1b89b9a6e98c367e6cc76326538b6bf9b0e09f82224e25f972db8ad62ec5f9310380be11f5f8f43f8f157e2ca6e3c790ea4115f8702e8c7a11f4bab2e28baa3988b422635a232e28aea2ed5a1f2e39f5961cda226878aa938fd87261d8aa938ece3e38e8c297e0df460f69f7f0e08055120cc7a1204cd72238a3231988c5334ccd63348b4d7decaf60d75f772bd83617dcd06a32ad0f640b4ca732a8bc23295f6f2d98a1e0e79f6b40c90ea3c15f672d7839e2e79f633c090f641a5f5f2498959397cb922aa8e5e2d35f5b23689997d5ce3639a5b476d184ca6dc5f533c590fe3bc5f4f2be8361441cf2641d91051f1c3721f887910d9ccde2d343530d98a820d441831eb818215147c31f18b4a1f05f4b32d8ce97d1c3260df83d97d0c3860f35f3f2a78a7e490c132246523f490923e30a5f3b0c483b905cc16a05c8b4d7cdc40e1e085157ccc29a19b5f2f1018435) (ReplayFast.packedGroup 6 0x6e487827ffa015388db6e12980126e69fb26d88fc212b8e226bf85be6e78cb630c8fe1388db6e1299fb26d88fc212b81567ffa0027ec9b621038fc21468cba17d9ba10e3c4a60049fb26d8840e3f084ae6db85ba16d9b9e6bf8cb6055838d384ceaa43840130048bd62f184a66e68fc212b9b6e199c61e3df8e9638290963264013129a0026e6801231d9ba27ec9b621038fc212b9b6e17e9b0e057838f7ff851906bce1229f8e21004d65a6df81ae1b180126dd41af129a0026db8e866e49fb26d8840e3f084ae06b848a59587066dd86661de838d3a1e0025969b7e7e89b76105801217c85f64df809a7e9846d004db9a7ec9b621038fc21b786e26c59ba63578c367f78e863d7907e14680122fa5fdf1299b9a3818c3612b81ae42390ce3288d822399fdd7e8c71e7e8565b1299b9a3f084ae6db965a7f986d66e98c36381861e3268f7e807d0e64255fe77ec9b626dd87861299b6e7ec9b621038fc212b838f7ff85150e2c38e0e28055596c7da7ec9b623f081ae7f99b761e1965a20a87c17f9dfb26d8840e3f081ae7f99b921e095b6145601b2588215803c40e1e09fed802c0b2015600314184a57fcc40e3d18f5e11f9feb00285197f9c83620a86653b0d0f23b05fd73d98f4e7e44e833a080197edc222186537f6bf8fc206b9b6e6c3827e088937d7ecc4a614185e23545faf102870a19055af7e780be6e495ae11f5393102847a11f871602f9b921799b0d3f0db6e3f08c626e785866df855a6d88bf215284161629afe05b85461e89b927ed9b761de8c6a6e99b9a12984ae06b8e064e487067f955af31f85ea6e84fc31528fc26df9b6e1619b9e15495ad7e7c40a1c3847a11d8c7e02f9ba217b9b0d4e4c412357939219055b302681cd4e4c7061c29b921769b4d3f0c54a6db8fc215295b26bf965e6c5809a105846e1b89ba64e486e26e986c66dd8d5e12984ae06b8cfa3309ba26e68c363818d827e79fab43490f24245f4b809862522bc88a3138a1622b565f10580a21b7846d56cc54a6db855656bcfea6d84fc71528cf9129db6e10584a61528fc6119809a6bf85561629b623fa9b9d3f1c4a61529b6e3188fc36e7858a1569afe6d8809a2f4c16e07347f743b8f8d14dd5b23e344a714d84a66e995ae6bf8d563f18bc62f48c4e6e59fba80785a66d881561468f5e3a18fc21fd9b161b4965d1fddafe6df81ae0e587f53f1cd5631895ae6bf85366df84a66e981ae105965e7d28fc611a85a61b49b626c5840e05583961fd8fc23f28e863a58f5e435851a2f793923615f4b56b9afe14d9b7e1299ba606b80aa0289b966c5839628587f63f28e964358e02362565f3558c6214d84a61059b765978fc611880a21bd565f1048d5614d9b7e06b85a65979b61607c0da2aa56df3808d7d436cfee43090d9597c78680595b77fa87f156cd0ee3f055af0268fc616f8d554e4ca122859b964e2c88e2314fe333a861e1b090a93f1c4161198c6235545371299ba66db981a14d86de6c58fc616d9fba6e59b9a28584ea38195b27f595b53f1c5361b19b761b79b161299ba606b9afe01b8fc67ee9b962228c4e2858e9a22b8fe22549b9e42dcc623faccce33e4fe36bf8fc67ee9b961299ba631385361b79b1601b888a28581ae1b19b763a688ae0a38d5e6db9b623f88e863b98f7643382c60b28d82066876a1864fe305585361b79b161b19b760a384a66e98d5e10481ae6db8f5e3e3a00614686467fc8cba1c29b926e885f66d34e9b0a38d5e1048fe23fb8e863a68f8e3bb90da3fa86453f1c5361b79b1601b86c66dd828e1299ba6357841206b859e16e84561169b626e78cb60558c421468f5e3d98e863a58ee642990ce3e586463f189526e5888e2318a123facd821d682c53f1ccee6e745371299ba606ba01e6e58c4e14d8c626e78eca6bf8952597859e3a39b613b2c41602685b61174e8f32d840e4e245371299ba68079b96313888a105846211a859e16d85ba01680a26d89afe6e79b16103815632d8952285851a22b8f5e43b8fe1129c41631a84a614d9b7e1b8859e1184537129853616985a26bf8eca3a385263fa4e8f06b9b6e1ba86d66c59b760e5806e104828e1fb8fc23f18fca3a18e8e3a58f8e3de8eea18f861e1d482c13fadafe6e781ae8079b9625496dd3b2c4a614d85a26bf85a66e78c6a06b9b6e105877a3b2a01e11a9b9600989527ef9b761df9b921799b0e09f82224e44ecb6bf9b6e1b59b761df9b9217985da6c3827e6d3822212e870a20d93593a8cec21b0d0f23de45371298c6a06b84167ee846211986ea1b58022016809a6c59b766bf839614d9afe6e59b6e105877a1df85466e48cce1798eca6e74537104828e1fb8fc23f28e863a58f8e3ba863e0b087061d49b9220a95ad129cc6a06b84166d8840e129846211986ea1b586e20269b166dd9b7e6bf87867fb44a76d8840e6db84a61b09b7e14da0163d78e863dd87bf18784ea6e646c36d884a66e78cb610386e216da01e6bf9b960558952)) (q (ReplayFast.packedGroup 6 0x2e59f4181acabe2728b9d7d0c82e7d0606733f860d7f6ca027f64f2b3f78f293e8d0ea3e84efb43a8ef9818cdda3748c29435d0e6435605f349898d7e5cb9221283ce2d28e653c5df963c5605b38c8e2e30a605702582e601081cd814cb7a26f8b9d28fca0228f4a372808a35811c3a280fcf023bd603b0db83023d183b9052cb9221a8d2a39b4147051801e05260373648d9e30a60070ac937f27e937d7fac84a21e4d0f3439fdf3468c297e7cafa0d65f9743f90656e9cb9620e9ba30cc83cd3e3cafa3e348c72e288c56e7cdde6e5caf238750fb43f90f96e4c21e0e75b7f37783326ddc64e1cd5b6f1a983456d8c53e30a48c72b78b6e2ed485721588c56d3c19a03a9ae140bd02e6cfd0f63ff4fc32be8fc140cd0ea40c5b171b38735440d0f64405b0f40b90f63bd55af38d8dd62e48832399539340b90f63c6537f2888fcb40c90ea3c183a13f0c3de0c683593e3c3220d64f2741d8f253d7df620e84f0343d8f013d1c3a23cdcf1643f8efd3a5cb8a7e54e8b3758cd73688c8f2b78e150e0c3820f344370208435322c0fa3d190ee3ab4bcf3238c8a2aa48c738d8dee399469b30d84a737f8c99036c41a32380d9074c1d26dd80126cf84066db869a129854a153857e15e9b626e79afe333816e1ef9b1601e86960a38e96231843a3cb90ee3e3864a357a0426e948c76db80126cf84a615f9b9e1539b621528cce30b8cf91efc09607344a71299b6e0049b3e134965a23144a707484a66dd471705b81bd1a6db6e0049b3e1349b6e0749b761a69afe0049b3e15e8cd66db8f366e481d26dd878a6d887161779b0e1a69afe08880126cf857a438469b3cd9b920749b761e29b62107877a6db80126cfa02e6e7857e1a68f3243c8f7a1ef469b6db80126cf84d26db80126cf8f366e481d26dd878a6d8841e1de86991c5cf366e481d26dd878a6d8841e1de9b6e0049b3e1019b4e1c584b22f39b0e17b9ba231f847a3d190ee3cb8e8a6bf869b80b9b9e312857e1a64e8b0049b3e15e8f5d2f3db6e0049b3e6d384b20749b763cd9b921c5877e6df878a6d8877a10181d602f861211d8cda3d18f4a43b90f23cb8e8a3f088c618d8fca6bf807205484362f380193f2c41e05b85aa1514fc310780126cf857a3f0816e6bf4f5f0749b760049b3e1a084b62314f373cd8e970048e966cf4f370749b760049b3e1018f5e6d385da17d85f26db9b626e89b0e153a0023d990e63cd8cd51a6c1d26dd80126cf88c61a69ba61a59b161018436016808280f4f5f0749b760049b3e3f286823d79b620049b3e2318f623cb9b0e43b85fe7f79ba13f2cf5e6d880126cf854e6db4f5f0749b760049b3e10785ea6db9ba231f93923d190ee3cb8f5e15e857615f9afe6df9b9e1e8a02d3d7c1d26dd80126cf8cd71a088c70049b3e101842e10c805a020807a3149b966c58cd66e941d30049b3e1019b6e13481d280d937e2318f2e43b8f468019b4e3d79b923f29b6217995ae6c34f5f8019b4e074a0364df88c63cb90ee3d78f460049b3e6db84d2101870e7e7847a11d9b622f59fe94dfdb6e0049b3e15d937e6df60076db81d280d80126cf84d210884063f29b621779b0e8019afe80b9b9e312857e18786c210c6007074a0360049b3e6db84d2801602f333816e16c85453f2db6e074a0360049b3e134854e3f2600715e822223190e31b086193f2d65a23146c31b08f31074c0126cf9b6e1de90e26d887a66df86a215d81d23cd90e63f287f1438db6e0049b3e134854e4389b7e59681d1438db6e0049b3e153877a134840643888c63cb8f3243b90f23d78f7a801a02e1869afe6e7821a17081c9438db6e0049b3e15384d2101867a1ab86b26c59ba6438a03a10d8f2e43b8f5e801a02e1459afe6e78cae170a0433168cf980ec0128119b3d231c1d26df80126cf9b6e134a03a81041d30049b3e6db84d21a888c5072c1ca00881d1813c2ea0cf8775812cafa0d76047315838e6e560430049b3e101843210b8c524389ba580ec0126cf84061b386ca6e99b16314807a10e60370049b3e1ab86b26c59ff26e960332548ced7fcc4227fc60173198dad7f7ccba7f7600332e9fe5231c0126cf84062314f6302f84063d8847e2f08bd610c9fa67f94f631018f463d290ee43c8f2e3d884322f19fe5231c4321af842e3129ba62319b9d2eaca7a29f8ba93f3d0c23f35ff30a686da7ef5fe705785197f7cc7e7fc5fdb2db8a3d7eccaf23865fa77f48f2d3fcd0623fc5fa314c8f2d7cdc88a28588a96e6ccba7cd565b3cc86c218756570e58fe14dfc4220049b3e152857a153857e6bf9b626e7816e7f650e30049b3e016808201e9b966c58a320a682f5231cc5a0049b3e016808201e9b966c5888e28c88c51afc40631486be10c509732c8ce93f8c15208881a53f0c0126cf854a15385466d84eab2b68aa93a5c4d26db4e870298a320bd4e2333c8c29129c0121a09b3d036c0da12a438f0298cd5004db6e12984ae3f09fb26d8840e004838e6df8e22) (ReplayFast.packedGroup 6 0x2a7899d867c19a86761d32069001873cd6e28861cb02788bd871c30207983463bea181870c16607161bf2a983cd242c8ce079890a8605b0f6c38a21242cfde24261bb2b98bb586dc9063f7a181855e1563eb61b33a78f8543dc30207990f586ac85e86a61af04e80360b961ab38d8e65869d0223c860d335ba0d1868dfee246619f2da8f02403839e2c48959866c09606f611f218a11d344cc2a24dc936344898d865ccb230c8c9e33b904242461930e183d9863c0420b9618b3018da9861cee2860cf1e40790f585fc086071803204e498b334898a24f617b2338979413cc9a413909185dc09222e50ff0cd90fd85cc3020db83b585bd0667e383b585acf360ed61671b88509858c89e2878956857d01240d49032d8889e2408a1d856cf42855d05e326615331988bd36fccaa8408a2136ccdbe2fd8db1853caea2ef50e34389f2d852cb1225e502f40b8905851ca467f886fd850cdee399613f2b98bad6c3db0e0d1611f122873d81dcb6e2b58bad81ace02288605f02a8c6e11b4977249897580ecb5e84d6007193872d7fbca9e3875fe702988bd7f3cda206b4fa73a08fa57e1c48a1cb5f833398d457dbc8da2445f672db8bb54dfc08a0248a39445c0a229050ff0ca805543dcb7e84750f32bea0f943bcb664df50eb2e1a039439cb668014e9b1a28e99434c41a7f350cb1039fed431cb967e050c327e9f6d42ecb7a7d94e8f15c8e8d42ac9d281750a32e3a075422cb7a81a44373158435420c40a7f9463f104863d41dc4ce7e143bf2e183bd11dc40a11d46471048645190c412190464b104864911fc40a11f4487102848511ec40a11e451b1038519144c40e144451f103851d145c40e14545231038521229c88a22948ab22288a910cc40610c443f101843d25ecb7e25e4a2327e8a21286c9fa28643c72e183c50edcb860ed43c32e183c1395cb8239549832df898125dcb7e25d497f2df897d10ec40610e442f101842d411d0764114f0f41d8f0d3a4d0e63a44eeb4398ee93acd0e63ac504f43c904d41fd0f24344fe743c8fe53ccd0f23cc504343c90a9404d0ca4044edb4328ed93b8d0ea3b8429343a8291401d0f6401500f43d900d3f6d0fe4104fb343f8fb124ccfda24c50633f690c5417cfda4284ff73f68ff53b3d0623b34eb74188eb5416d0c24454fab4308fa93bbd0c23bb4beb43b8be93a0d0ee3a0505743b90b93f5d0ee3f54beb41f8be9414d08a2fa504f4208be92c5d05e2c5504b4158b15411d05a2c550434138b15401d0522c54a6f4128a6d3b8d04629b4ea74108a6d24cd00624c42933b88291006cea60064e933a4801984ec3120eecb860ee61372b18b9f2de8b9d84cc04219c612f0c683cd84acafa83d510327491010e0cb960e060930ffa09122bc07e22b6003103a0017efc4227ef60131b5a0117d5cb927d5446f105846d11ac41611a48b722388b535aca0a35a41831078181118c41611844671058465117c41611744ab10684a92eecb8a2ee4bb72e28bb52eccb8a2ec4baf2e28bad291ca022914a3b2808a39290ca02290493f225893d22ec88e22e48bf22388bd264cb8e2644bbf2e28bbd238c89223845471078545265cb8e265498f2e3898d266cb8e266499f2e3899d39ccb9239c4e632e48e6139acb9239a4673108867119dc42219d466f108866d19ac42219a5f331089f317d3c3227d343d72e583d50f2cb960f243cf2e583cd0f4cb960f44e672e48e6539bcb9239b60b3214a0b180bc41e80b418710781857d1cb967d143570c58355346ce32346a12780d81ad0f6cb960f661232039001847c3b62c489790bcc0360bc611b0218135845cb6e82061132e388da2aa610f6bd9c3e1339c9d842e08e3c661073758149840cd6e06b5b3f2339f5e2419b3e40360ff0c8835d83ecdd6387490340b89017d6c3e20d650032e183020ee4fdf43a90013c4cfde3c4510334b9f593e5d0e63e54fb74408fb583dcdde38760f338a881681e60ef0669bfd81fcb8a0faa07d83ad0163fe5f5b2e582127d64a1f27e8a1d839c19a0e95d577559c7a0e59ee9838c8ce24260ab2daa0a94dfc2be4df60df3758e15836c2be0e84e9f00690623a760d704a89ee0a15f3b2e1881e7ce48572e48855834c9fa0a78a21833c12a0d4605f236a05d832caf604a828a0a18166073809e02589162a883553b5cf023b54edf3f78edd405d0fe40560872e283e282160c32e4a0c1831c9fa2ad82be35e8b6628860c334a8e6982fcc0a0155b4779d84f26d160bb0ac83a182dc2e20b4805582ccb960cc83860f660af0dc87e20ab83a182ac19a0e760a73bf83a51ccc2be2d98d7a4df472f1cb8aa61cc60a30c88ae20d6609f2c88b261f2609b2e2a0856e8cb262c69ba1825c12a7dd60932e2a07d823d0f63ed608b27e889e2864f9f43f8f9d821caee2ed4d3734d8de140fd0fe40f8a6d378cde237a8c29820cb8a2798ae62eb5023432902181fc9f22ee607b18c87c581dc9e226660733778e1581bc0ea0d15f43))) (q (q (ReplayFast.packedGroup 6 0x1cc639b158855678b63977119e8e15e9e198e4cc6211843af2da81a20ea439b0e68b060eb638f25f8b032c08b9d37acdea816638b05981c18e1c0a2291638302880aa28e4b0b3c890223c78b8607988ce3b88b0a25e61db8768f198dfcf1a0668b6a876637b3168dad8ddc3861005f7f1248c91378cd2a39b8e6a29f8dea2c88a3a28f8c66816499b06689c209143d326689962a88b460f6432f025809e28e41fb0c983d60f4832e7df41f33788e6d046c1f207e8055043c11a04380558c3c09a8c34d373998d3639a5df72748d2635446bb32786974178f411a4ca822a889191a3c6ba1a386961a49d911aedd1677d86ba763437f84287910c9c37e0c983cd8dcc80e21f626f89b88a58dbc9ee0a2636b20b83d142ec1a242e63672ab8b5e3c69f8e3c08caa419839e287894a2e7636332780fa8d7ceb6427635b14987c188fcae688f63572d08e6907fc1fe0f4545f2ad8aca517635321081fe0f5634f8d38bb629f8a827e5634f2c98b22212a1be2128e658d2c7e25c963472b989ea2ef5d1b0db90011a3dd1a1a39d09871c8ce871634372185627a9633f3378ec58ced77a39d97718cdc816207957d8cae32a8cea3367a4858e710633b153857a15d9c498cdc55e1589c698cae32a78c9c1615a9e158cae32a70485827876333153857e15d9ec18cbc55e1599eed8cac5561549c1d8c9c54e15e9c618c8def6721856a7a942f300782f18c7c0a25cacc6a11b54772b094755c7d71e39d97298c6c0a64e263170818285871c0ea87154772ad8ad251d63138c489915efd47a2b197bd8c4c5fe263630f31885be11b630b5f6881e56963072278a1d8c0cd7a4e55b030799b018bfd3da39d93cd2eec9da2ee62fb20a85261f362bb35e947d873dff63de5b036ea9b0208d9cd523ac8ea5ae61076e581ae2a78d9e247a2ca24448eb23a942d827c8261fe864e82753473c083a523ac8ea0fb83fe4d194d9811ce56555ccfe351538781183454d1d3864d193825578aba873836e0ac8b664e396c235e966a55590023c68f028ae839d555c81a8b4968d4e0caea83d53472e08aba0ac8b6627ea1062ba81ae35b8a2240a938255393460c18dce6c3903e03880ea232a23e55553830ac8b662ae8a2240a9f8e6e4a2624e062bb06696a14e1d3865b196b337b883e554cd2a39b538755496c22ba93865b142fb3c5a2a10bbc2fa00982ed50ac9c606690b936fdf8e89848eb53696b250b942a5af88ea59ea2ba5af82b22d98dde6e5969636f938e0f9a2f936fcdbe42262fb557a10287348eb5af8b82373a2ba0c182b22d988ea0d180e21d2875259a95ba06b850a35b86e2288a1ce21d903a32a955e3c4906a0f9882e2e7938e5a3823a0dc839d23ac9fa3bc8ef63be903e32a906e2328a1e2e7889a26888ea5a5a2f72bc89118bcc82e21d56b35ac942d346cdd63998d1a39b56b350a94da2d996b25af96c62de8dee215883e3998e6e5a38e2634983725aba2f22e789aa5a862f32d989fa4198fda24996a15acd6b2841d5525b056b35af94da50a96b2100a1065b162ef1fe88755acc21a0f996b255782b22d996c659e95ae375968e87a8f1a3c79f8e32a8efa4199b9628783462e788f65a561cf0db82b22d98a22439902a1f69f8e848e12221d4663198864e36e61632baa0716e4c3020db8aba0ac8b666c38a2240a903a7e38f126e483b55a1cab285853930ee939228853872ae82b22d995ae37593868738e15554c75a59e538740a9f8e4e1955e87a96794e1d55259b93860db83020ed81e65a162eb05e80558b9c82621d62e3084899d8b7c7da21d62db20490e98b5c9da34b8d518b4c7fa8aa62cf20d88756dbc3466db86861e44dbf36f90698b2c0924e262c72258b4d8afe2be5af62c331a8da98afd6c68aece765b062b720c8d2a7d562b327196a18abc80e21d62ab20a88758a9cdd66e562a32d58b9d8a7cd26263568787a96868a6c84634e8e6d8a5df8e87a62932a983d96ddca8229f88266dd628f026846d8a2c48a13f628711484fd8a0df8e874627f3168cc230a627b1228505414d0523fc88a5879c1e6879897d89dc1e6091627307983b5874c37687456b30c183024e083e6553542b50a94262b196b150acaba2ab942989bcff63d0626b31788bd899c89e0af90c1892ce623998cfe203a24a26062630db9f39897c36e0ee48e32388aa9896c1e685e62572d89f5e8578a19894c19a2279bf9893cfda402624b4098f2a0ef62473bf9f8e405a1f387c83b5890cc6622d623f279891d88ec8da26362370db83a188cc9263f6622f02788b988acaa60d6622707983bd888c8ce25d420f2be8e1d082c20a0838055887cf162e7621b0498351885cdd639849330498361006c932006621331b9389883c1327de620b2718b9d881caa60d850734089071880c31a0d861fb87e8a2187fca1e87eccaa87dd06a2e761f3299897987bc44e01561eb204837684e61e72c483b57d9cad67d961e303484fd877cae62798bbd876cf020e761d7) (ReplayFast.packedGroup 6 0x2815e11f989e17e999d1afc4062a48a962a68a7610d842e1af987201e9a360e398d538fe02a11e4ceb31f847d053ccea0538e3e6114ceb053833e65f854a19e8cea6554e3f6418b8a2e58e3e100826a1424ceb3828cea1dd4e3f65f8b8e2a48b8a2e58a76641840209c826a65d891e5fb88fe583960626a960133ac61e3ea8f811d0cc7e02fa02a11f417b1768875053c44247d854a110814e1689912169988205e936a2a48a962a68a762068e3e17985da17a9836612988602f8c7e11f8cb23d6a02641881e6340417b05384422e2817a14995f505ec14e64485a233a8442152852605e465739d9542593417b46f817a195817a5f78742086826660d80b644985da17a984a6218c7e80951272e495fe2e595362a58a9a61d881e1cd95d11d0cb9257f8b9654d8a962a6935e08a983617785e61d0987620795d105ecb8e2e582764d7912660d817a64e51bf2e395f24d89879078c36e2d7839d053c14e201986a078985233a854a2a48a962e28a9a2e58a7646f8402086825e6159836057a3f61868bd632e8f7e3dd98863d39fd27e48512612878217d8e3d46fc44233a814e0fc91be61e8b8e2a58b8a27d9b9661f8e0a59351bf2e3992646f89ba271961546fcb8e2e2962a26b9619078c80605398521108b322cb986a07886d21f4985a1e195f9078d7de2a68a7607846575f78a9a29d86d2078d32e60e414f33a84422cc8b2e2e285b605381e2685865646f935a1f49a0e1e195f546fcb962e295462e3962a09a936e079989e0599939195c1e216d814e33a84422e38b9619593664d6826a55291be4dd53676858b8e2cc8b2e1f49a0e1e1912657c935e09c9a264d8c9aa57b535b5ff8a9a29d93594cbc35e4cb4657078865633a535b1b4835e635932f0d09419195d89e059825611581c107ad0663c541e316d8cea11081e207a86564cba2ce4d6534320d873d4cbd32e4d08b8e2a48a760c4881e0f08f227e3902241993624d9961609a827209598b226f891e58153634de93626498b5a2498b9e29389794deca9229d826a09c825662c89b226a891e580532f2e38b9258d937a09c82564cb96254d0cb8e2e5953e4d08272095932e54e535b2e3935a576827209595d64cbc9aa62c4657110949907ac1e216d85be11081ea195932e47d55432a58a76387549b2e296454cbc37620683be3ca910a38aa2ce5798dce81151f72e496513c5caae8a8465716d84422e38b322cb8b922e28b1a29d8656592963657f89ba1f487ce19386d21b5880e57a8a3e0c48f1659046571108b8a59185b616f844211684162cc8b2e2ca8a962a6932e203881e1f391f657487361cf86561288c2a338cd16338532f57e8b8e2cc8b2e2c68a761f4864e1b486d628f9632579963e26e83123c5caae8a88f160f041eb1109369078c14e33a844207a826a078932e4dacb96552532f2e391bf0799631449cb8e2e5953607995f1078c5b616f81e107ac14e05785b616f854a07a821a8fd861a2f58cb632e8f7e3dd9a7e6b38f4e7f49f9214499be1e085f66a541eb053815e16d85be110854a078822a60b8cb67ff8519078c15e1528b322cba3f6186a2fa2f58cb632e8f7e4d79a7e3d387827e4983e6a5414f33a8442646992205397fa078989a08a83f24dd41e32e38a962a68b9629d82560598216035999a0d786d2675873a1c295e5053d9221108456152834e09a81c28f58032053989a04f81e267b823264941e32e598d22a58b1a29da3fe6e599e628e99f6222807e46f81e24d0932e449862a4da81ea86c51bf2e38e0a58b41e307981e246f949a550861e86cc2a686c6417327993f4178f5964ec0ca08559272e38b8a4db936626a9361648c4422e38b8a2e5840209c99ee591963226a9621646d9ce644c5a2615583f6b385f666f4ceb152983e16885be16d991264e99266468cb61878f763de9fd241085161e199221b5993e3108ce9904c07210b640f1a986ae7965a2b9039a2a1379955903c4d213a997d050caf22be81418fec1568fe640b01c9f2d901dfe222fa40302485098ffc90e7f863fb32ea3f7188a1ce14663f302f8c7a809c622809847d2f0cbc22f58ced8fbcff63ae63eb055851907fc84207f63e723389b225e63e32bb83fa0d641ff0f981fd8f7c21282c63db359866d8f5c086094a3898f4c6ae1a19e2d8f3c6ae1a19e4589dcafa81c429726ba27505dc29605d80558f2ca4e2998b9e3c583b98f1dc6a78c85967bb5faf3579fad56cc5a256c63c3790858e7215c277099e4e727857a7ba5c278f09c7a15d9c258f0c58e1609e398efc6fe0a686758eecdfe28596398edc02201082e98ecc04a00b81cd8ebc34e04d63ab318846587ecaae87e63a70f783cd0becaae0be63a31f890ed093c19a093446331a84614d1d3463c661f77d883a5799cf0287d5e4b70c9e661629e41759dd667929eda1539e45792c55a1599e2d786c0420bd5d677ab9e8e15f9e1974bdd6679286b674b5d671ac86ae759639b8e69c1a1539c658e7cab6)) (q (ReplayFast.packedGroup 6 0x51758370f9a35160bcaea83750ab2e490a910dc40610d58270ad8ac62d58a2240a9f8e40058132ab8b5687f4eab0c68ea953acad653a57ff0fba34d5fec6ea8c757ef0c8a3e10e2c64e114844e0e257df0fe9f653aac3de7d0498b2808ea905fcb4e05f89895c8c6fe1bb8d6636a571f249a3e559fca062248afa3758aa9595ca7e1ce56434938d7a4b856372b58b6e28d5633201888558bc1a244d562b2238c1e2fe8ae228e8a360b78dad589ce422d3561b74b868274e560f27b960d1a4c6927dd56178a09029490caf6223889249053932d993914afc81a889529f4af89aa26f929d4afd2be26c9299583c88e224812a2bd8915581c9e257fc896224a29d57dc88e224a2f557ccb5687d8f15576c3760be55d70dc90e556dcade28e55b32be8a062248dde0c88aa9553c7e20dc83a1550e03a7d8a0ad0bec2fa0ee53930af836e4e4553b110850954dcafa837493b20a887d0e2c72e125849a0e28e3a1f241f707d893a26454fb2749f6d53acb6e28e54a7122884e1cf50e72ae90e5524caea83e53af59f93ae553545320793af206966d027c09e4e9cc5e4e2536b3488d1630a536705b95b14d7d3ae20493a54d6d35a594532f17d850541dc40a41d512703481353f4c41e1518c160154ebf00a81cd35ac09a8ea4d4b35298521599881352c56216599fd338d84665385726614b777e9a4112cccd5e1924b2f0dd90012c6c08e1194a7725394c91fcc5568fe478332184a9121c06e59540072a58a7638780061219a29145e2ce12a4487145848616f85a60018806575854a13a878267da2ae54e987e6a398f217c85f60e5806e62d936a3f88ebe8004783001851613a8486169880655095d61b487821d58b2e2cc88068be8b922e299f669487865c747831b4800614584ea12185a620195425758b2e2cca2fa1e0972267d878669447831b4800614584e613a848616988065758b2e2cca2fa2e48b961d4878220387068cd8872601834e52447832cb8b32201a2fa67d9a521e180061d494520b78b75145c48616f85a60018806575854a19e99ce615815614586d2449451712185be61585a6673800620195425758b2e2cca2fa19e98d643283961e08786683932e1b59a363808b7653b4487001880655095d62cb8b328be854a19e8b922e284861b586ea1fc9a2e68398d614599ce64683962c6875653a8e7653d4b1b2e594a653b94fa204870a68685da667451732d878656d85151fcc48600187f22c68d6a3388fd2321935e8ff8d493f4c88e11684561058c2a365938935ac7f220181792c6c006116954212186ea1fc8a762c68a3a12b8d6a034a18a12a4d6b4d780051fcd53a00144870018806550845a1058b1a29d93664cb8a3e0b782d2121887654e84ae17685d254d935d121ca762c68a362238a962cb8d6a28f8a1220180065758b328be854a19e9a3668b9a0e3108d5e5768d8668690ce38485323f487f21e199ce14b852a1768c2a82d999e31c80b21c284854d9c806550887620393660018b2e2cc88068be8b7557be33a5dd55eb39d95a52ddcb8e2dd8b922e28b961d597765f695a65f397b65f1a1ea38a8dce0dd83122d58aae27e8f1a3c790063b889668f255db2e48b9657697265de881e56055db2e48b96576975620495a9576c81a2059571575da1613a9a75550c8068b3553f4c48e764bd4ce32cb8b2a338553b12e84ea66d553702180d204d84aa06da0bd3a3cc463a3549b32d85194ded52654a8e76548536f8bf93d54dac4ea6b053672e48b8a4d8d7525d28e765d5535f13984ea609535b5938e7659151f702d80f91b0c27635440f708780b603d46574418e55001c806001818e1b085c61108655449da0e1e195b61444c530e594b91b0c006152867a14a91f6195844244985e617685ea1b09956627999e3149a31449da1a2e38b9665aa4123cc8f7a7ed861a62b821a08d821603298111b0c5e617685ea1b0912618799463df8cde90446c366398c290486c27ed51271878f7e3378f4e904912662346572e48b8a5918656594532f2c68a761b486d628f51f720391bf20188753d8c21a1004c539049fa244947bb17685c51afc0ba33a46431e28706190414f1c38479001c806152814e1af87ba19e80061874c2f32e85191aecc3e31d86ba10c4a3331d8c9d001c4061528f7e3dd8cde7f4843610b8432001807a30b8bc630f8c523129aba16c851a67998d26828a328c647bb1af814e15287ba30f987d1eec67a59684311afc7ba053854a19e9a1668691be67386be3cb85327f491f668c85f617f999e3d8989d47dccba800851a627800a17c8cea66751bf1ee9a1a615814e152867a16c9a2e31284323cb853217985da17a989e6679a32449c0be33a509703480552a4c0be11d47bb2a4814e152867a61585b268b8c4a10c8f2e14c87ba667870e11e847631f80be68c85ee62747bb152867a16c9a2e31284323d087ba1789a3215290952a4c14e152867a68599ce1e086be3cb85327f49b9a68c85161448bd6) (ReplayFast.packedGroup 6 0x926cdba56d8dad634c6c616787a691d867201098d1925c06e0e581a5924c15206a648f02f847d766dd8a13a9d998f1e48e8f1857615e9ca18f1e48e71f858e8f1648f164859615f9c69707e48e7079c16166a3c5707c586707648f78f9c2a1609e512f3c4d21379de5238cbce238648b4da8d45921c2ae43a64830c683de7dd647f2df8b5a88c4b472808a0a36e4973296897240142030808b460fa8b1e2c989922a883c991ecb0e0f143c341983c191dc02600887a61678546304867191cc2be1fa9bcd8e8c3728e8643b27ca14d620c3f262062c38b086f52c1c2b243a43c30f083be2958b058e3d0167e3a439293cf228e390222938981879c1e67e39016299880e39b8cfe8794b470fa8b45830c846830587b2ac98790e2c4160e261072bca1052c2c9b62c262672aca2656c3caba6c35b3f2699b3d875cdd680152bf8758e6d0cac48a0ca4b03206837607989ba4afa3ca2c064632af89ca079a46191bcd1680d646b1b5a4673598db97fbca7a7fb41eb26ea45e07a636f079a36e25f64632338b01917c9ba29942b70ad9851916cd2a885645731a8db9707c58a70764533768e1d913c0a211b644b1e7873d73ccc5a36e5bb76ed823673c614b2838a0a19b591b377991a3864a674059f8e07989d70f083be299a14907dc9d607d45a302685a13e2cf8a18862c7281a2c5911c34e14162c38b086ed648c42264840df12380dd910ce76525461312484fd128c4a2184643f3f9909190ec1e6879e1e629989812c0cf227e390224198b0225e643726e8b5a2e790667e3901687c620b2d6a2092c1cb062e764335c9a42f37b883e39b61f324981e687c642b03a82458e3cf227e39022419a38d909c966401629f278a29d908c272355641f23690a1906c7ea0eb640f0dba139441d1060f164031f689fd8fec62e1c6620729fa205288c2b2288427b06382798fcc7e68c64a4728f8a462b69fe18facbf619c63e702882f58f8c59677a50634188f598efc0a2117427b09e828a07589a225e4803193880112fc4be1af50a30818d2e42863af23389a624163ab181860e035c0d612a63a73178c5a28d636f4098f2a0ed635b20f8881286c94228641833338181842e10a1e563530328055245c9ee245634f0c08312513633754795062279511851d75a851975d8cbd3ca4ec889e4ef631f2fa90cd8c6cb6a06883a58c5c10a06d82818c1cc3e10f62ff0dd92bd4f7d3e211093dd8becf028bdc1960e9480321388028d660e7227a0e688862a30cb81c12eacbaa34989da2c78b222638a9e3986223269a2213a5c9ea3a5601728ea01628f61b3226a1b18a0c9ee3556247079892689183a5839e0e6286625b2278a1b2ad8b62286622b079892688a45a3168871522dcc5e22d499734b89da2656237276a07588ac3c2869a1fd889c9ae7d761e3038a1e187fc9ae25e61fb27089268965fdb2b59fd9878cae623689ce245424b3b48249641c48a64161b30a794e9862cad60cb9a7d854cc5e244614722797692eec48a13e4bab34989da2ee8baa2eb48671228865850cb8624981e626b99120ed8a5a4018f19322d07602e8c893d5ce9e3d560e7408903525dc9264058fda2968975837c09a67b60bf2f384a9589cc1e305889658956d31d596d1809c5da13f600721195517ebc12a8db5fa3243850a7dbc0aa8845f4322e9fe29005b9b3b890496b3c0a211a5ac304b85056aec0a267d5a978ef86f16a3c29a19c5a7f2b59fda85494e922fc90e4df88bd694ccce1515a37105841e1715a3311085c568bcc6211a5a2b29f8a821cd5a273588e414e6cbf23048dad4d7d35e206881e4e655c7032813550fc83e850453714d87ed505d5c650f8762505432b1cb873e0ca8671687c30289c5a1b8f39d361c9c68275847231c987222aa5a0b1228601651cd6665159ff3168c5e29159f7318846d67bcc6a11a55c71d9876a57159e734b820626559d72e388da26259cf27088ce64459bf20c9f55663d98e14259b78ae94412ecc9d22ec599f20f8875666d53a110998f878813965fc83221e597720f887965ac83221d41f723681f5653c0d204f594731a8dad649ca3e2b6a145648c4161bb591b29f8a82529591324981e60eda1a625e5907213a005219cd2a219861163cde3e60f9ea1635ce067b458d31518bf211b58c32248a062aa41b706d81ba01543572b882ce0d558b77218a166f158b329c8a8e0d658af29fa229037c31e037589f278a315626dbda6ef857e6f1588f2a28a0a19c8739595c3225958361621dee27bd8a1675451a327e8b62401410746891a60154103464918e0154003040800204158830c88931473c6fe1bb8d6619d51cb47291ce015587f47991ea0154bb334b9a1d2d1c9de2ec8a7a2a089922d183c961ecb628c146bb13586b961dc4c28fc58732daa0e5240cab2240586b155a3e9616c08a8eb58571a29fad614cb5687e584b1ada40d60fc54e8cb57bf51d97bd27fcb5e88d429327f829159fcb9259f583b0c6a3a5517cad2)))) (q (q (q (ReplayFast.packedGroup 6 0x2a805a93b8c621529bfa6b88a8270386e21188cfa12b8c124e68dba37d8a1290f9c012a0e4f614892e63bb82ca0239ae202a9bfa152a4ee318965e6ee8d6e2858fee8e484ae2a093ca0909bfe34f9c0a7008c7637f9f4d2a0e39235b8c6259780aa009a3862908b222c9880a29f8a8233e8c125bc9bf2529866d5bcc62e20a87d54b9d2e66fa854e6f952e715e85567614eef3bb85821559db53bbdbf61549be90b2c54a93b8c6211984ae67d867a93da4ea1b182ca7039bf23578fee7f8a2122398a127008c363818eee3294fef70386c66fc8d5e1048c62152965e33e9c0e6fe8c4e6ee8a162228cc27028cae19e9c023808c764b942cb93b854a67d8c62597a4ea11985221559dce7438ee63309dca0b28a12285a4e53b9c54a2facc6233e42cb14885561b19db293b8c62152965e7439dce19e828e357841201b8c621528cfa32b8fee7f89dba2228c4e3a688ae06882ca3b98bea31d9dc13fbc4ae2399dc230d8c763818eee327452393da4ee1529dae6fb856a1589dd67628c625979d1201b8cfa3309dee93f9df21489fe27ee80aa88488e612b99f62849de619e86c630d8c767748c9e3578e063bbd09241f8d81148c54a15a9dd61589d8a318965e744806e33ea4fe77c8cae7778a1614893ca065819e22b8fee3bba5021ad96f1940c67a1b182ca0a39dd1148ddf27778c4e1589d8a15a9dd61528c625979d12285806e0558a422b7852267d86c67748e9a22b819e0688e024cd45233138c625979d12285808e6c885221b19dd23a6a501148c08e6c88c4e318965e744880a1de85223d99fc2940df3623e9de593fcc121b8846293a939a36e84ae02a808e37d8a127779b22779a43f30e88fa22aa43e32964fb3048cf9289d65e1b8a4ea36ea49a289a38193dc54a07264f38078f6593bc54a93881ca93764eb1b89729939e21276e64e3938858a15c9dad938ddc61559de9937dbee701855a6fa50c708290c5936dfba290597f0fe997d935c3fa22049d74068f1a27561a32bca1a1932e4ca61e638702aa38509ec8ce249827a7d764d321188810f1c312373881e0f164cf0ac8a1d932d02a8d5d01688852bf0ff9a21288cb662884ed334ea3564af429706688de3b48295931c08604e803207064c32d982b20e764bf2ba83ee2ef62272da819a88964b70fd918d780c8e622789c26ffa22e78062470db819a26ba24592bc8de3bf597f1fe997d848c36e84864832bc891d365cc6a365647b108841a1cb4c0f31f8cba303508314c9fd27e48bd6420644326f8f1521cc82621c636b08783458c7c6827c461f387c95658c0cdca0c488122b281e60dd83c72c283c50dfc6320df5643590930987cd5a635e959d85adbee0879b216dfdb7e762613f15c9e156dfddae1589bed334d3d68c093c9261c41a107860924fccd2261893d214c8526df60db3778cd5794c19a6cf50738888abe2d6907160fde528cc983e7a45e5378c9e521569e1d835caba0c0a4867f5c6aa4e4534789881964d15faf0a69f3220986717ddcb668365f4f0188c3623e8a1622aa43e3284fdf0fba36937ecaca26d8fde37ea0e1595cdde1cd538b3e39f4e02282f50f5c84621d417721283de0c6983a05d83d54dfe4ae0f5507341c8b9d4b9e31e360526f2e1901e4098ee23caa479499c5fe354523f2a38a720d752372db937e69f50532229051478c82a15151c37f5908146bcdd639b50db31390d9463caee2ef50db2859f364368d890f2ca167cd90da360416b06f816a0f25187910948d0b1c28e0b14ecf357864507bc15e80081ee3b38f6d3dcc02214a84653d6c4b610e4e973d68f72303c47e00285192a8cb4a0f649eb27aa13d277cb5a271a135245c3fa82648df4059f8e0dba1f1080c9de08042c30a382c11a3c8de24643570fc888106dc3560fc960e1a383160c781b67eb468f0fca0950d5c3560fc8bfe00a938a04a8af67dd8aa224543570fc812a0d584221069fae835818e0758e967dd835292096560bf829e0b7868e30391e685a874e4634c0f470a16a461468f3088c1a1058c0e2ff842249b923e47891ae0db83122d783b685a8f1a0a78f021a387da0e94e970fc812a0d58e964b9841a108835259582de499874e48d43575838355464d196464881246043570fc812a0d5a4b606d831e82564bb2da97a185ac36e85a81e192dc3f27eb60cf1ff8885766c3f28334bcf2f39d998fbcc3a23e80028fb88a592cc5127fe84797e5da2e174845d05ddf9629f817592bcafa05dc3620d680ca022817592ac3de22064a72838a020bd64a339d97198f1ce026b162930f79acd707d8ae1cd466b35986696b3c83a220561734b860d365c6ea6b347c302d805e08780f9150e0c60af903a3c48399126e3c6707417f05fa291125caba2d98e025858a210e2c8260e2864e1f0872e1bb86f2126849682d8da6365854230a438b2098389053c4ba05355db0c495d9927c9a20be54fb20e887924dca7e2a78dd2376969653e89d206b888e24d8c664858c29) (ReplayFast.packedGroup 6 0x2d68dbe7e7888622086e620a880936fc3de42294da5578dbe419438f2a99f3e04c838e7de4ef3355a27e35440f32c196be50ba2be6ff96c659a80f255790566fa40f303c967a3bc8886415dfce23a4ef320787da5368ca27f396b903ccac63779b9e33596965ae88ea2d594fa03c955e4158ef103cc0e203c95ba06ba16622154fb3778cd623a883a0cc94fa6c596653bcc3026c3834635b8ef281c9f8e6dda1d25a35c0380f83456ffcb065afa2be50b8ac606b8d6e536874a59e8dde3878ade5ae88ea8e88882209968d6fac8422205667377883a32396656d8db621835b2320e88756c7c3e6220593f022a1ad5b7c81a921550f0fc88852c1d6be2c1950d415c2b25364b072849b1e23a8b06415955d2c1cb064e396b25b796792c1ca126c788ea50b8b5664f8886203884a1f6955e2c194d96c7d6b259e9216486817655796de4e39ae30fca4d15b7d6de0c488120dda2b20be593f220835623a566723a8881543d6b25ae9216486967a599955e05d993e543942d64fd66a59e921648681761d2942d599e4d253696be59e83122d796ba485921a599993e3a282de5b08ac20fc938e6b890667e3a25e2038de16b8e2b22e7593f5ae967a5998ae259aa0fa1d396c1599d6665b7e2b65a356675af942e5368b5e5aea1ea3c68f0282b966a543ce8a1d696c124cc3f224c541336882e5503c03e014833a63053bb2b78e1d47dc3b64198a562e750df0fca35922ec89e6cf40a702988b90fdc3f690e507f877a0822db88e9415c84a830814a2d2a1bd3f9cf2687a4ebb01280520e4a2c5360c9d288e4c6f0ab8c6d328cb662c14c972daa24531bc2b25994c4327696ad2a0c9a235448ff8548d5522acb5a2e740ab02d88fa03ea35e329406364f806215680aa76245233828ca503fcc7a1329fc902ac0fe018855a77788aa018855a1528c6e02a9fba597846e93a867a1b19df27449dd23108d5e1489de2779828e3578c4212b8e0623f9b2213d9da631e870a32686463e4909123fce0623f8342329909a3ea8775148c0aa1528c6e11b867a7ee84ae7f8a2128ff852277988e62849b220868e0636083420008eb6437472b41f96dd03fc0fe018855a77946934158d01094c26e07240ff03f88f223e806215c855a3399bee6c89ae277840ff22a806215c855a64f854a03f9d8a6fb809a3b2a4ea19e86de77c9d12381869103fc8aa018993e03f805a01a84ae3118572156854a7629b2293a84f60949df27698e0631e93ba7e440ff22a806215c855a64f854a2a08bda31e9d8a6fb9da602684f693a9b2277c80fe19e86b61a2a28e7449dd22fd829a7cc872a0bd82e62b883612a0c4ae22a8c460188572156993e1528a827629bee094809a6c8a4ea77c8e067d38ca274490921b794112a0c4ae32580627e48a824278eb612b8062156993e7629da614884f608691f66c84a8312b8a81325cc4690542531529d8a6fb9cd602382512a0cc4632748ab018855a15b9dd51a4c07e3118ff60f28ff22f6909e32540ff3818c4613c8d7e7ea8ca5018c06276e8c463ae88e664f9d86339854a22a8a827739bea03f845e028808e7439b1e1a49dc21ad84f20d0940d2a0c54a5438c6a03f84660268a8122adbea64f9d860189dba3118eba23980fe12b8ce6152a4e2937809a93a9dce7708e0632990923f98ff674388aa6c7812e93b4ff701f9f3503fcff61b7807e74340633ae88e664f9d861528c6e02a9fba11b84ae19e80626c784f67709dae7688c3231e85863279db6423a4ea1b185321fd9dce76c8d5e120406364f9d8602a854a0189dce93a9be9018d93e76180aa1528c6e7ee84ae3ae88e6339a4e276b9dc293785863819db6329965e4279d0e3ad80620d080fd6faddb61619dad433c53243354133f988a93fdc6de1b89d0e7739f361b89dce28586c63a69db13aedbea6c7993e7618ce6152a4e276ba4de161809a76d8eba7ee845e7709dba1b788fa13b9d0e0d483425044ebb152993e7618ce6938a4de0269dae1619db693a9dce3109bea6c784ae3ae965e1b78c6e7709dba23e88aa3fc909e3818ca522ac06a23e88aa28482f601087bd3aed93e7619bea6c79d0e3ae9fe276e4ebb01884ae152993e7618ce6938a4de0269c023fd8eba0d09bfe03f5c03018854a64f9d86339a4e2937809a76b858676da4ea7738c427cd9bff23e9dc16fad93e7618ce6152808e7708c329389dae937858676da4ea7739bea12b84f67688c7a3818c9a42385329239cd2094c2528705beb152808e93a9dce938a4de7709fba1179dba19e86c61b79db27438d5e01f8e060f288f276f9ae309ba4ed64fc57e1599dad5bcc70219d4b330a38b3103fc0fe00080b6086a1c2734550f1528c6a8a3a4e29374a832a09bf66fa856e70154a7024a2694eed93e3284fef4e68cf93bbcfee065819e5434a832a09dc615a9dfd2a0c59a15c9db50b2e4f61488eee4b982ca0238a821559b1e08d933a4cdc1a24ef4fef4ee81a24cd4a8393d85224b98eee0b2808e)) (q (ReplayFast.packedGroup 6 0x268a36e45056970ffa4395a4caea2e28dd650f940d5a2c302850568768883fe450566b0ff9135599ce2a4c455f74b489b226895f64ac5263498912a3a9925d598c9e657d561b4b288ab26a88a9557c9ee57d497b03a8979504c88e00b805253a941258d54cf37794cd53ecade37798c1290cda229048730fe802e01497ee21c82f5290cae229054db74b868658654cf2e28aea63054c70f99acd527c3fa22154533778b960cc98c150bc36e8dfa25d509d42615e85627a5542771b854e71353f71f9a2f5342c80603c4d073418bd634253e32d795414e3c1a206593c14c6c27207250f738090f63829e6215e9cc543dce0a7c04e2333d8e2141fcc5a30a4ed709581c9093ced6093502f02886de1174ff730d88fa3fd502731aa469408c5e621d501b32d986925ec8ce22789268eba0ea25e4ea70dc8ace227819a0ac90c109ecb7e26988ce27e8b622278ea640f8a6e4038ffa4088279290c2de2904fff2ba8e1d0a5c9ae0a54ef7402895d21cc7fa21c49032768bbd03cc90203c969641f890b0fea1dd240c0f2240890a3bd833e5aba23623a4ef724280f20fe942d242d4da24296a203c9f66239942e3bd901a029821a0668b0f0729bf9242d6a203c94da24096ae7d989da242938e0808882221880e1f6955e32896b9242c21a07289c283b490703a8aca0c08e0a24249032338b0e2b2902e240931a26d80ea2418ffa3ff9f8e405900e43d90266fa949e8899559409d02603c427b8eb80e209e531b24080f2536938e0ff9f665a896ba2698b6a24982b2932968633f9f81240c90250b901b03c83fa46389f24e34dff27ca4b5240d6a2240829e37f902e2c38aca03c89160fe8b520d494da0389e5137fc21a5a881ca249902e2338b0e2b280f24f88b6a066a2266cf900a038901687ea1fe409822a85a490303c901a2409f6637f83ee4fd4dff5f780f1240d6a240b8b0e2b2890203c89162d494da5ae8a1e857a225240c9b65a8902e2338b0e2b294264f889020668dfe895501b40b931a5a8a1fa406900e32aa22661e94d14c6c0f22db89b640b96a287e8916406a19e4f8502f03c889a3bd9f662dba07653a89a20a796a20ff8916409902e4f896664c6502f03c8ef67d98b0e40983fe22694ea0a7a0762688aca871938d409c3ee5574ef75ae889e5a84c6f0ac8b662b28c6e382a0e131bcffe32aa069319cb662b3902e9334c436bfa17672f4b0f2c396c203c83ea31b80f285389a27d994225a894da5a5938e5ae8c4206b819a3194c6f03c8c6e0f8942d0fac3ea90e4c6f31b833e23a9be931bc0f20fb9f65319cd6e2278ab28954bb70cc8dde8474b0f5b0955e2c396a10f1c1e60f14b0f2c380f22ed8c6631b83f64e34c6f23aa43a4c64c672ed80f20cf88ea90e938d2edc0f25b19f652c3d4fa2e080f240983022ed8c662dba0762688c6e079a0825318ace233a22a644a1823938b0e3b84c6f03ca07627694cd319cbb640983020cf80f223a94d28539b162ae89a253381e627994c603a88ce227a1b52edd0260cf80f22ed89a26dd4bb753e90260c08a5a066836e59a8f1a3bda1d289883b689794fa20383020cf80f22ed829e6078c6623a82ee21e87fa1b9a1625144c6703ca0762dba08227696912edc21a072833e03c8aea2ed9bba6f58ba623a94ea7f68c6622f9ade08a9bc52edc0f22ba82ae2eda0767f68da227696612edc2b20cf80f223a8c6e5a296728278bb559ac19a3c0987282aa4c21f6829e0ab80f25ae966a2db8da26494a5b2da836e2e0892626b991289ca36e2968f1a3929005409c0f25089025599c36e92ba0a9508caea82089e66e58b6e06b8a9e59950275a5821a40981ca536819a5084c4303c8c42853542303c94220fe97de85380a66fe89da22796a9508c0f250889da6dde07623aa14d6c5c0f26c3c9da853502787e90263ca901a3c0901e07988ce6c3836e61c83be1f6a2ad6c3c0f253e8b824f897de84a94d253089fa2ac9a7f37383123b8581f2b3a06d5b1c3fe4e356bf0fea4d1029c0a685d83515a3c19a6ea567b106841613f49872d9a0b900ec03a011821626154fb53e96c5599c9129208c668b254fb52480f1238d81e23853430db90e53edc05200b82e669f4dbf0db89fe3cd83b92f3df6261c41e30db819a8988f1a3c081e21a998712c1cdce38aa0f23ed8e550d9c3661f540f303c96bd24dc82a220438f20d888103ccb0603ca2be2be96c60e389365a5a4522f3820e84a8aa659e84aa03483620fc94da4e38b5e36f4bcf5a594fa4e38bce5368b5e36f967a0c88dde4d04bcf06b888656e92162f343c3079a46291783c153ed5ba0fc888606b92160fc8bcd485c6e211850573768dd23bc4937485921a2c1a2be6e58dda37481ae3bc8b068af81ae03c9b962a996c66e7967a23989365ab89a227b938e5a890567e797fa0e38bce56e50572d683de536955e0db8312207a3ca644438f2c1a2be03c820e06b838e5a580f22c1a2be2be820e2a989324e381ae377967a5b196a2) (ReplayFast.packedGroup 6 0x4729542390931247a924e03c839321291bd0ced1b60e4833a4b49ae21c88b5e2b0960e2e88e7647b92ba49fa1ea26ca21d2e8c3f20e347230ce831a60d439304092f50cec1024bd877a4b4914259f83921c8833a5ac91911c8c39226e8ac22d78b9e419872247a88128798dee49e472339d93110e4c9ba2b091b62d78b9e4198a6647a433b39d91b90a0c84a60e410300b804a04083fa46389f207092ca2458b260fe92d2012803e5ab82165a391e9040d2d200b805204083fe8d189f27d982ea45e92ca4b892b222389a62279d720ac91b5040c1024b48b7e0fd8282452914e458915e44683722da97fe0fb892645f9f6638a916627e889e3d742830fd802e01281c2040877a4b482820e483ee46091224748ea60ce91d90e4c02e00f813a22380520129f660ba83924668106447889e03a9b290e4c3924f29b4e4a9439322382b27479bba227819a44c428346791d64a691360fb80ea26d9f6631b92c1040cb8a092877a4b483b20a083fe0fd833a04083923ae8b5245e92ca0c083761c8918a46647238b7a246450439345e8e260e492ca0dd8b7e24987224688f1a5ac91290e4d1560e496a21c8d1a64f292a603a82950e4d19e4b384964b0410321b880e0ff83f61de83b20ce945e00b80520ba804a0e483762e28c1e281889200f810266796262d48ba21c8a2c25908e5e4008f1a3c08caa3ed919a467a25a0414fb7288a0ae48c4103307945e00b80520ba877a19da2c25908102397d14a459a3a2454410300b8052012803e1d6810249892590cec04a01483922e2888e2258a06224803e2b594ea58d8b6e3ed86e6589887620f833a397518b673911d0a0d18a00b80527d982ea87783b24b4888e012803e0a0821604e9b02447911a44d91324f2889e477c2b2747428346289f20a09266220518b00b80527d982ea092877a3078bfa8ec8daa22187da16d880619c88820f0880e46291523289231455d692458512b87a915639091293d8d4ea5fe96353d7e24e88943f722388922b989e6244437f03a80e647e424b0df824a0fd92d23d796c247780f2201888621d88423d851df26e917a46d91cb0dc8b5e80e81961f9a1f5471d17a03a92b13d7c3f64bd92d20fd824a0df89ba493917a5ae954246d4e430dd9a1d0dfc37e87593111e4c84a6c743c3536868a74b43a341988a90dfce421e483c20df83f64b496ba00b8052012803e3d783a2210883647243a300b8052012803e6c7940e46091ca3779b9e21d91d21f689b280e954241a91c63c08cd60e882b24764f5f44a912244788360cc9b9e2e5837221d94fa44c87da4f289b20ac8f5e3c54e430df87920f0914239086324604e430fd92d238a8ac637388165ae83062df837257da136419906a43e8e5625c903e5fb83e62a6c84264a47930f083f644e91de18cc3e66fa43c30df83f65aea1d27e390664bd95f684d437f45e824b59f824a0df83f648292d245096ba0f097ee0c4940e4bd89ba8f299124b2437f0f5a1d606b87da1de940e0fd96ba092920a4b483c259986321e496325fba1ea0df924d1e4cc1e3058e4201280520e4888e2028a421b99f9e2a68b728b14633307877a59983c21f68052503870219d8b7e21b91f2201924e18c879268f8fbe4118f26249a1ea47551f31de802e305804a15181be93a80f2302d42678d9e221559c210f0c81220591ed092c24a48283f64b4802e014804a00fa12a49a912a26e90f2490967e49f925a472881a0f0424b4828afa1de802e307805200f925e59f824a0c88dde6e7a0721cd813e19c86da0d7424b302803e47c84aa092567f0f79be9092d12a0fd926a4b4802e014804a00f8216472824a206a1d649f424b07989ba739a45e13184ba092525f48283f64b4802e014804a00f880e20d926a44a89ba4978aa60c69b9647283c2496525f482883644a83f649a880e4b4802e014804a00f967e49f8e2a49789d621091c9275cb5a24989ba2df837607989d690d8a4a401520b48283f20e392795b1e21e897520b0fc888222396c664989324828a424b8520b4828846494520b21187464825927649960e4ac59270fd96ba5b091b64b48abe26c88425fba21e89858c31b981ad5fbc02e014804a00f987d5b1ca120fc802e014820e06b888662b86e60bd56c30fd92f524ccafa0838aa624c56bb4bd8b5e46d540f0dd837246043f74b2940e0fd92d250383fa2458b265ab802e014804a00f81c2085987e5a3d1b645081e65a356af2109839503d4124b8940e00b8052012803e61f92d25038aea4b296ae00b8052223804a00f97fe51496ba04091ba20583ea598911e04e919a22780ea2109b8d5aed7fe5998b6227e89262df83720ac904a40c987a59892b15abd14e5aac3ee6fa540f4b4940e4b256a324983762df8b62468968a3c6a1d2451569324983762df9166446917e4688f1a8bf540f45e9696014804a0ec877a0e489260dd8b8a281940e59996262d4968a450540f0c083760ec8aea2e28dd65a4940e2c8a42e2eb8cfe))) (q (q (ReplayFast.packedGroup 6 0xba834e64351fb022a4a547cca0222b8a1625293ca09d99e9475ca02283808a475405b01684b628091f93d6c4b611c8a022a28a8e1cf91f647c8f4a3cc8f5a47ecc5631299e267e809e613a41215e99c93d6d1f23d28f322a28a8e11c873e47d805b3d6805a019807a5fd98ce476d1da64351f719e868285299d147cd9de1c391ef12d847a31e99f1477c0862818a0e059a351476ca0228391d70d382e9474d8e20d0980d471d06234051bb1549ca146ac54a161855a712965e6f051a746991aa710856e71a51ab16685727a451a771f9ea215a9eed467d19e15e858a1559e25467d19a70a854e716519b156857e704519715e858a6604a377f88d9628d51933668e39462c6b28c751833168b4545fd1661e783c145acab28225167459984a74c86b275b516761286a21aa9d392c1c9522c1516332e81561af9ffa146515f0a682e9456d8b671c51574b99b7d436c07e4364a632d9a0d525cca6225c4ebb01aa3ed2c1c0823ae40f701780f528ecace28e41132058b05037c11203751532aea4cd44bcad648d4b33283912d057c55a057469f1a78b31288caba288514f1b1a475452cb5e92e418316b818135ac5be35a514757f810144ed60604049772df897544dc9ae64451337e89f4144bca8e623512b2dba189448c6de02882e5447cf3661c4c072fb8c0637693ba36e511b2d796c541cc31236f5003021a1c13f7c1d6143a0653d7c49a17580f13aecc5689b8435057c15e5264daf15f858a6f94c673199b4613a84e66d44c6712e84ca1319b71293ca4e12d84ba1329e39293ca4e13484de79d4a4f78284ea78448c7333a04121cdd2a6ef9d3616280f1200dbe21a29bc90fdc7da221439f049a0490aecafa0f7a201064cb6606482ba0e741071fe802e3078bfa827864e58a8daa1bc99062008465040c106040953e8ad8eb90a8c2a23a441033078bfa0418df60408dae8b48eb9040c3f622396364b8888e58d91b63ae92d2041810223188722df89fa2ad92b2233927a372831240f8ee240a8f1e831a262493997e4c448c74ac92ca223963600b80520ba888e4b8889e231917a0ff91dd28ec9b68714657065962d040c65604092f5231d17a45091b64b892ca4ac91c626b88ce2278c65195d6aa47a43a328d86ea28e410304092960418e768ad9311041c1065fb86563ae83a24c292d256b91ba0db8a4e59892ce23192ba23399125a59145293c2fe0c494ce49f46573ae865629383a22e9a2aa3058bfa1ff8cfa3554a4f24d8eb925ec3fe8d148c72ba888e22489a285383fe24488c659a89b64a648c726b89a644c46574c283a24b492be245941219593ca45983024698a5a4b046574c283a22ba8bae26889164af92d2195914a4478aba079919e598897a46646570e8930a5a1836e0e8930a2458aea2eb89a24b492ca237819a3bfa4c245e43eb0db83bd0cec81e373865689841070fa930a0ce966204092d200b8052012803e0fba4be23189a23d7911e465919e46681062938eaa2ac81d625e91493d7c3ee231802e01281c25988102223837e4a1912e4a0a2524a2437f0fb89350cec37e040928e20b8fb60df91aa040928e20b8eaa0fa913a00b804a48381be0658f5e8648aa60df913a4c292d26e592aa26d83393d7c37e0fa913a46a920e065802e01281be040928e4c28eaa45a882e0148bfa3d7a2ee48e82e611b82ae6f19bde18585fa13f91fd3d7d1aa56b92fa45a802e014a2ee48e82e60ab8f5d0fad30a0fa83a34bd837f04092960df8b5a0e84f5f3949bd12d6c82e6c743a35fb92d2040930a0df955e4a783a25578f5e4a68b5a4a04f5f2af8f5e4a188aa419906a7e390163c0971e075900245691960c08c160128fde89792222038876183880615150030d58836203925690391953d7cabe3d788aa41990165c781d63058bfa20a860e1498cfa3514f5f2af91192d6cb5a40043a3557929e04092d233f83a23d791d641c91d13d7d55e3d7929a2af929e446cb9a20a83568bb96ba467916248a8b9e419906a7e38f023f74f5f557929e3d792d1400c82a0d5a2ee457922684d906641a9f8e3c0919a3f7c2ae900a1213d7ccfe41c955e4ac43a34a192822afa22240583a10dfc1024b4804a00f91420df82163f78cfe4b48f5e5fb4fdf47a92964b28b5a20a860e8bb8526493921a46d87ea891437f4c292ca3ae8eaa45e882e4b4914226e8b5a84d9066405837e49ea2ee1d2924d214caf2246437f2e592d245089ba2e6802e3078bfa00f9452214a0b256c8ade2bc8dba07589f604e991a074837e458971e4574fb71ff88753d7c24a46d4ebb0409295397c80e8974c6f2098881293c3863f7424b2d7836e26e81e6293a38e47d410309281024c247230ff9f650ced13a45a802e00f813a27d92aa03a9afd040c1024bd833a4b491b61c8917a2b0961a2d78372419906a7e38f0282b8e76493931231b87da20180f28c692c931bd99e49ea1ea47a83e67fa472345091b60ce92d239d8b5e2b089ba2e790667e3917a) (ReplayFast.packedGroup 6 0x1f984e01d99f230e86ba14886de1b198ce6748a163a691f264346bb016994a10e867268199f238199ca13a8a722a28e1a01f984e3b599e231899fa1628952587844a5a74523016994a10e80b619c9a0667c8e0629c8a8a386807e6138ed6678808e11b846a16e84f667e852225499d21a296f519cca0a2808a8a29c8c6a1b886b90f2c05a6528a0a2808a8a29c86720f29a0631a86bb3878db50f2ced667880b664391d66338a1635b867267c8a022a28a7238683c919cc0b610e99ca01f984e64391d66338ed6678807667c8c3a016994a2808a8a29c86e21b19a0638699d228584ea3818e9a58e88ae110819e5ad407f016994a10e85b619c807e08681c919cc05a65280b6023843a16da4ea6818ed667899f22808a8a29c8b066338e1a28583cb1ad8e065c1407f016994a02d808e10e85b693a9a0667c8ed66788c3a280867a1b786c663399d23818a1601f8d5e4f283ca09b88f267a40b75fd843a016994a2a38a7219c98ce0d7834267c86ea1f4984e02685b61ae80b693a94321ad9a051f4c05a6528a027db99ca5fd82361ba99f2016994a10e8672633834229c8a8e0d784e62a199e22468eba23e895250c99fa1ad918268146eb67c97f6016994a10e8672633834229c8a8e0d78a022a286e26818e1a381947a2859f6e67846732808a0e02886de0bd45232828a0e2a28a8e19ca44a19b443b016994a10e87d214884421ba8c4a67c46eb1f4805a65288c202691d9148c6ea016994a1f499da6728d6a67e858614846eb12b805a652843a23086ea68186d26748d5e1f4809a19e8a0228399f230d8e0635f8e123eba04d312d7f6672805a65284ee02d86ba58448c3633805a65287d210e8a022a38a7231286d668188c23b599e22858c4e3d68d6a362835e51f4d8b12b87d210e867a016994a10591de13d989667c999638184324338d893d6d8ce016994a10e8c4a1b59a062308ed66788a161f499da67284162cd8a0a2818a022a18a8e29c99fa161947e03c835e62c83de0fc845a477959e4f2989607997ae4da899d3b5c05a6528e3f2809f6d230da061f499ca016994a1058a022a28a720d097f664391de09a989638f99e2230890e67c8e1a67a8e0608c93d538fd90e1f483425fd826a0cf9a06016994a026843a67699ca2808a1638f99fa16180f2110813658f80d212e999538fc05a65287d20d097f6643826a0cf843a19e85be85f99f22398e0643645371c1877e14d863d312c43a2828a022a28a72387a2c11f4c05a65287d20238a0228391fe67299f213a8c4a61399da2a28a7263383963878e0a52d4523672852256e4c4b1f499ca676984e160843a016994a2a28a7211084f667c8c4a633839638f86d66818e1a38194d538fd9962a28a8e674873a1c294c1312d9f2665805a6528a8a2a38a721ba86d26818e1a674873a381870a59d47d367299da613858210e805a65287d22ccc44203c47d361397f66728236676858210e805a6528a022838a8a29c87d211584e62cc86ea68199f23868e0664393720fc82e92ccd7f667284e6676984e160843a016994a2a38a72633835e0e583424f747d367284e656e47cf09795c51a8c25e062452313a99f110eca0e2828b3a2cf843a1f4866e20987cd10eca0a283867214886a261399d2676805a6528a8a2a3867e1ce843a5fd808e13d9f951a8d9d267686a219f8b31148ca0a283867267499da19f8a0a2838672674852261386a22ccd7f6016994a67c80b65ba86bb2808a8629c9f6e24646a367299da016994a8c399fa161809a67c867e13a86a213d999631e870a38f46a367299f213a805a65299ee2cc45232828a0e19c99d2676805a652818e14897f60239f9613d99961c2867e67691fa633839653745232828a0e19c99d2676867e10ec0e2676805a6528a8e29c843a633835e0e583424f9443b2808a0e8f9443331ea48d03ec0924e940b72808439020ca162549699016c05a67699ca15d84d20208f323de861e672408367284d201699da15d86a210b84320208c4a67e4083280808201c99e2027984d01ec5c603c405b64399ca47d80b609aa4f647598ce01e84d21a8842e3d0905e01699f21348521016d1d6633807a1a884d210b8f3a3ea805a66580d2021826a239813a0cf8f5902dd1f667284d21a88a025fd80fa67c80b610ec8e623ea22e67840b701986a2134842e3cf8eb601699961ae80b668085fa62540fb0198a02152857e67e809e17099e267a8c5623d843a3cf8eb602d8ed662540b702d822a03e45c3170931947dd9ca61380721a884d215e91ef596842d3d6d9f23a1ce0a1dd4b3367c8a8a29c9a063868e0657245cf17380f11a8c67a1ab86b21a098ce68199d267c84de2c1984e2838e8648299e21a897f52c1c09692946a346099fa67c88fa1658b05016c4723d6805a19e86a21a091f62cc99da1e799d1016c4b60168f5a47b870a6748a0a1c08a0e19d879e6768f323de99ca15d861d47bc05a3cb853247b520b2808a0e02286da0bd51ff)) (q (ReplayFast.packedGroup 6 0x639a561748a75062c00e63680160488556143818e34f807d048c55601b8156048995a1138f3e7f18a022a18a72062843e692823e06a894e69580934e988b6024891d113c67a10b443f143855604882c706382c5062c50e0558556048995a01b818e19e9a46315843e3cf9fc606281aa08f9a4a0b1cd3e173418b25289526958d3e69241232808a8a29c86e26988e3e6918a163869a4e13a8e0658e84425ad401700385560558016048818a1b19a5e6688c2e31f8f663d3814e690886e647418b005800e15581560629a5e6688c2e7f48f7612e861d062c1220b1867a2828a0e11398fa8039a9a06290c9113c016155815630b9fd23dd867266c855604882c60558c2e7f48f7619c8f663d3867a2828a0e31f84ba11e870219d877a43298ed0b1c6d615581566a182c669c418b1de883619d4123005800e155850e063867a062812201e418b155815669799a26568c2e12c8b75048c556055867a2828a0e048998a6508c2e12e8c7e3d98f4e053847a65987021e78675048c5560488f2e10b412315581562828a0e14c9fd230b99c2134986a1448bd61de96f211e401700380160488556055867a062840e11d86ce6b5844e664447715581566a0995e113cc2e7e9842d103c6d61b19a85062c00e0058122062840e1b19a71103c00e005818a15581566af8c2e3d98cde155867a10b9979062c122155815619e82c61b1818a66284ea10b8f2e3d09fd2417869a2f58519062cc3606242c730d9a82062cc2e93c80dd048c556055867a6979a3a30b8f66337a01e10b995a1b89a626938c7630d86e9037cc761ba4017003867a00580de1de90c9037c39619ea00e01b855605580de6979a4230b8f6e7f18fe217c98a1037c67a80385560558a0a28386761c79a9a30b9fd23dd86726a240170558556048400f1558156003878600580de048d8fa30b9fd23dd867263b40df003878606387da143862e00599221bd855605580de31c8c8663b98ca13a870a92c40df02c807f17480f1005c67a432400f0038426005878a18b8556055867a2828a022a28a72134842e1be8f2e3cc85327f48f7a30b807e52680de17d9aca3168e1e36a40df1069a9a6a48c8602cca0a281a27d01fc1561558c2e1468bd61a799c266a807e08885fe624407f1558621003c67a00398c60a3807e650870a1138f9a1918bde2f6986a7fe869d01fc00e631806e18b86fa005878a6598556055867a28085f66628c2e3d98f6e3ac8eea7f1807e5fa8236139834200081aa0b188e6227a24265b407f01b85560558c2e3db9fc6640841a35b878a659878e143818e2cf8b362818a0228380d217c818a62280560888fe202481aa65b894a65c82764f2a32e43981224c9400f005878a192800e01f9a6617d9a8101fc64a00380161e2862e19e8a8a2a386e2037847601f8556055850e103818e14780b203485f6638980e474806e0a384e603d8eae7f486423a04477155815628098fa6b58d5e11d851a3d990d67db9aa63138a16361447732d88c26b240df192800e005878a03785fa17c9a99037c78a62f85f662a400f18b8a8a2a3873a192867a24684ba1c28b06037844e3e68ece003828e11d98f63d29ff6406444f3d48f6a1a78bd661a40df2c1870a12e8416005878a1e38556143818e19e8b3e2cd8a062808a0e2a18bca2f886e269985d253095ba59c90e611385fe507818a03780552f8c70a63f9ad20a3901a3d98f963d386462f6869d2c1c70a105862e155867a2828a063188b062f28cc230a8c721a78f4a3e49ff661a8bde191828e63786e263f4bcb6a086e26b54b0735b86f616e8d6e2a28a723869676381a3c5246c556669891a2808b05192c5560558a0230b8f663d3864a1f499a623099ba2c1ce8e7db99ad1f4c4ba1c287cf31f84791a7c4ba1c28479192c69e1f381561558c2e3db8f6632e8a027db86491f3c1561558c2e7f48f7619c464b055840e19e98ee69c9aa201b828e1b8864a6b1469f11084f648f85560558c2e7f48f7628088ea19c9935192cd5e3e5888a3138e9e4218c7243446432f8851918fc45a03c451f1068b3e2cd8a062838c8617e84aa062a1ed005c556055850e103818e19e8b3e2cd8a0628380161f48f2e10b864201b828e1f3869e192863e2f98bde1c0870a1c1851e3d98e9202c86ba1068c8617e84aa06285f6015844e659491b66e88c316e80f1190c67a155815600587d23cb842e63798c61b887ce63f8d5e19e985619098ca17d98e11f4dfd214440170058556055867a63e9a820a387d2662842e3cb9fd21fd851e2f786491f4c55605586e26b5869e1f3cf9a3da85111bac4ea129442f01c84d210b46bb66999c61b89941005c5560558c2e7f48f7619c8f663e58cde32e840e19e801663b9a726b1806e0a386e2192997a2f284d27cb467313a861d005cd5e1a7864a63b801613a8c7630d8e064134523280982a02097e110ec55603c43cb1c295d102dc33e1f3407f17d8735016c05a652843a02d867268183ca3b599e2) (ReplayFast.packedGroup 6 0x1a385da23e87ca5828a1610340b701580de56e845a37d80822828a0236a80b663b8e0663f40b737d8a022828daa31480b5037c08211080de03d80f1053cfe23a8862103dc5821629a79037c4420208016003805a2a18a8a2a38a720628c9213d835e28080de1608e0a69c40df23a888502dda723819a85020c00e01686e202080de03d80b66ad40f716790b5037ca721b88a8a386805659380821b88a0a003805a6348056005867a0539ab663d9aca6959ad23578c36037908e42785321fd8eb612099ba17784f662e982a0d080f5053ca8a003805a0058a86048df7e06240b73819ad1020ca027db858a3398a721b88a8a3868a0a003805a634859e1f68056005808202d89526a99aa26919aaa32c8c7630c84123578e06484904d02dd5ba29c8a8a3868426280969a5a780b66b59ac66aa9a6232c8c7630ca19633b88fa429983214c84f61f486b902dce06054408329c8a8a38698ee04898fe381969d015c4ba015800e016814e020858a66e8cce3b940830538a027db805606999ba0538426632806e00599c212b867a66b8c46254808242b90b27f08eea7f188ae1ae99c60e586d63f881b253299a2624823611582c25fc80b664241a7053800e01685a603c414f01584d2650408332ca031015c05602040bf65784d669c408313484ea65e405702f84ae003805a1078a02015818a053828e03481a617684aa14a8f727ee8c6a0b19a7a6a19a6a16280810b1ca0a2a28a8e63487350a3c14e003805a015818a12b828e139980a60a9832167858a7ee8522605428f1b884e6602414f003805a01580be12b841e19e85820e584e605386d631a8f72069980214d85da603414f0e585821078a0a281863e30a8f72069983214b814d069ca06283808e425418b1078a0a2818cce3188c29015c4e601541532859aa1015c05613a9821053ca027ee94d22859815015c4ae003805a2fb808e1198a06283841e034852a01540bf003805a02f801612b814e13997e1053c41e2cf8b3a2818a0e2a28a8e02380d201585de176853a14a8f7239c83da6389fba31898f6048858a5a0955a20696a502fd8c613598ed01ec4c210c4017003805a17a800e016841e0058a0a281807a31a936901ec00e016801601e858a06284ba21d85ee28298d20538a8a29c8e162a384721cf840a6a498ba63d9ad2695870e2a4815202f806e380828e49c8f55053c41e2828a06053418b1078a0a28185e266e814f318936901ec016003805a01e80b316780f101ec00e01685e2005800e0168cda1078a0a281807a30a845211680b256e407b01e80f20038526016407b003805a17a800e01685ee31c8bee005841e2cf8a0a2818a0e2a28a8e1cf83da19d807a1108d0e05399a266999aa1c1877e59b414f2828a0e19d814e1c393ad053da4269998e21c28396530407b2828a0e2a28a8e1cf86761bd8d6e02c800e016867a56e845605395ba1078a06283807a14aa009053ca0a2838a8a2a3873e19d99a266999aa1c1877e57440b312e84ea66c407b2a38b3e0f68a0211f8f4a3d485323b08faa3dd807a1c3861a52c95de1db9b9254c407b69998e212198a9005c00e016841e0638a0e01e854a06286fe17580b231c8c8613f8a4e0538016473414f1bb800e016867a1de864e1ed814e10b995e631994265983961c394b1053cf2e3ce85323f382c60539a6606998e10b1d9a663281a70e587ed005ca8a2a38015062c80601e412363d8952639407b003805a107812201e86fa178818a069919501ec7a601e41a72828a063169369048c00e01685e2062807f15e8582657407b2828a0e2a28a8e19d801717885ea1cf400f063800e01e8016143807e10e400f01e800e0488015062c4fe29395b9048c6c6155850e0b1407f34f85d101ec00e155850e063807a1b1807e173409301c806e631407f003807a1b386c61088556143867a2808a8a29c8e1a01f806e0489aae65c9ab2135a3063818f3e3fc993206281a60249a9d069c8ae285819a546418b6ab818e2cf8b362818a0228380926a78a163fd93ca58e981a1a8810d024ca022a18a72024412315581562808a8629c823e048997a10b8f3e7f181aa25280926a8412313a823e15581568fd8bd62f1862a3dfa01e43884a6664407f63a98c663b823e01c8c3e13590e101ec07a01f98ea155850e0638a022a18a72048894a02498e5048d8ea63b8a022a18a7203c85c61109f6e639891213a88f2580407f0638556143807d01ec556143818e01f800e155850e2a28a720489a6e6ab839601e86d63869ab213a8e06535844252d407b0638079048c00e005818e155850e08f81220e5807a1089a723308a0a2818c621038c2a30d8e0631c84ea326905e3e24123055806e08f85560699fc63e1818e03c8422330850e2828a06171845a30a8c8604899b212e8619048c4ea18a400f005800e1558156143818e2828a06636812268e83960629a4a08fa4967f18f8610f8cc203c85c6116841630a8c8669399a2130862110fda4a))))) (q (q (ReplayFast.packedGroup 3 0x6628b3a2a28e6252f8e521d09966179988901fc00e016806e465857a631854a015807e020996e65e8a022a28a722319992383a3b9020ccce3178cf901fc06e003805a465807e0208cce1078a0a281861241f86f9020ca0a28387a68a2867501bc016003805a2a18a8a020806e02d812203d40b72cc806f005805602080b6003805a01b95ba1698d4501bca862a2854a16080f67ee98de69c8c620629a6a01b8466324808e177980a629823602a40b70208056005800e0168b3e2ce8a022a18a8a29c80de02d854a16080f67ee98de69c8c620629a6a1198c92008808e694980a) (ReplayFast.packedGroup 1 0x1680f202085ae351408301f806e00598c60248056003805a657839602d988a0378082177994103dc90e85d40df17784fd02dc2220534083)) (ReplayFast.packedGroup 0 0x17238873d003c07e19e805601b809247b807e005800e)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(1,58550957),(3,14524141822477),(4,14315832778760),(5,1163753641891093775216278),(6,256661320673644413977103364),(14,16382927125648),(24,22859012653),(30,20217631886863),(39,31865277069),(41,14595424338073),(42,1108698586738673324548),(44,25412061740),(47,7436843799831081),(53,15829951401615),(54,26757124263),(60,88108),(61,28509047433),(62,31865277065),(63,4229353628782095),(64,105667),(65,8739149722774169),(67,3500750621911618697),(68,4475982331013661),(70,6836920374337156),(80,8775843361131652),(81,13766483845257),(82,66972831),(87,20493046666767),(90,1589307898742986840708),(92,8811378329066123),(93,17549547355801),(94,49370791),(95,1182874106877835323457178),(96,31859234459),(97,27295045803),(100,9998206727889413),(107,127732),(109,17069453423249),(114,45162637),(116,27952979976),(120,1173118358319320021521),(122,3418735867608593),(123,2002345645007969798),(124,4602061611485199522),(125,27835835019),(126,3501489495608204420),(127,41759889),(128,30253334161),(130,6836922119429764),(131,65399961),(146,3876957330356753),(147,5136923622819242504),(148,28096666249),(158,756918155005587818320406),(160,34267280537),(164,14816060118673427),(165,2784860963086856),(168,1875388849765298486119428),(173,4088064381053465),(174,33461973640),(178,22859030573),(187,28501422229),(188,14592728181383),(190,1750392832935080982),(201,25543392915),(202,4440069733091207337),(203,15147331820165),(206,4476813809827357),(212,21515020424),(213,49885841),(217,1182763120097559780877466),(223,59078303),(224,13078217174155),(226,1968079664698010981026),(227,93856),(228,34273057439),(230,19524392069132),(231,8772542816397457),(232,7755433906367141),(235,5118802502559740948),(237,19657937923086),(238,19662099985430),(239,19662099985422),(240,16791486146613),(241,1172956300338697876497),(242,3357093231153926183),(243,13078217176214),(244,8388202041261710),(245,130748),(246,13078081645710),(250,19662099986958),(253,81981),(268,20217629527567),(269,20075359784997),(279,12392635386500),(280,16860476166309),(281,15691170269828),(282,15692244011652),(283,15692245060228),(287,20217226874374),(293,2292091768809470489),(294,16243072505901),(296,16386289659534),(298,15829951401606),(303,20218437193225),(325,15830756707974),(332,199463),(336,4263158245243404),(337,16105367230090),(360,22994559117),(368,16314617119373),(371,16240656586796),(396,81553),(405,13419637127693),(408,8635867705732787),(409,3701381890594856),(410,16861284100275),(411,16654588274322),(413,16655125669522),(420,26746802457678),(421,185125),(422,24754742676520),(431,20218434833929),(432,31986098825),(453,11842739051140),(456,59091601),(457,4257671051461544468),(458,27022487767092),(459,25549431974),(460,2182844293613632026),(480,16448426692230),(484,66928273),(494,6733157594122380),(495,23124581002),(496,9293627406424585),(497,5660817893912503325),(499,20218438504487),(500,20218437722663),(508,3908838338076685),(512,4401786243832358924),(532,17138179475592),(533,66942647),(537,34273579662),(540,4257461050132154388),(553,11406618723912196),(554,24202298039885),(557,31865278661),(558,850138490570293909512),(559,4115038294071675529),(561,32945559723),(567,7442766773364734481),(568,2272956331818542517910),(570,14591656800300),(575,15765805830854),(576,30255718048),(577,2182562408059122193),(578,59085465),(581,59095193),(588,33464595089),(589,95904),(590,49378976),(591,2208392868298450875530),(604,7516304312079519258),(605,3811454284453059009050),(606,59085457),(607,11759150178276366),(608,11759150178274318),(609,9998210889430041),(610,8670639898856598),(611,16383207118022),(612,14321487285390),(613,30253356174),(614,4902630611648519176),(615,16383071587470),(629,1127001570016834108945),(631,24202295128593),(634,30256763537),(639,9999035523676692),(646,6129160785135704651),(647,11969020535539732),(648,23380213643801),(649,4422057950486812837),(652,12674015933009960),(653,3970782160593439381),(654,2784586084132881),(655,16797136956052),(656,17139789556377),(657,16797136145044),(659,43599913),(662,2290613471667301393),(664,2994939356789273),(665,14536653850295825),(667,7642263195390348310),(672,121937),(678,21516559934),(680,17274131786894),(704,1173118888356141088273),(706,2649236575264828042257),(707,6907978192029708),(709,7786519121491432474),(710,15691170269833),(715,19662107328025),(721,32943220404),(726,49102481),(743,24202299093072),(744,48050833),(746,66962127),(747,30256771280),(748,54366862),(749,33468273311),(750,24606230664),(751,30255718560),(752,25028546304044),(755,12425382807745553),(756,23130348164),(762,31871031461),(769,33484558004),(770,6696735056362541),(771,5378642594998538279),(779,20493313791498),(784,1959108913209084483592),(793,43585577),(795,49114784),(802,1894047872303763972),(803,33484826837),(805,2784864855931409),(808,2994940296313369),(809,24755145314344),(810,213845),(820,8740317004098064),(821,33484810933),(823,203557),(824,4259255867573033508),(826,20218434833926),(833,49156775502),(834,49637932),(835,8988677133927586),(836,2236207380934359090338),(838,8989152120498850),(845,8989225404431522),(850,8318859110013477),(858,31853726349),(864,31998186697),(869,32927468181),(875,5781250957926957),(876,33350330548),(879,1749582213826227220),(888,8986678219326612),(890,8989296682960034),(894,7588327269754741256),(895,59060881),(904,8530935482505890),(910,8847113526539938),(912,10068167183053329),(917,13449173917031486),(919,19679414073878),(920,34291182830),(921,34291182782),(922,34291178686),(923,34290130110),(929,21454583255064),(930,34290903733),(932,7154040715702963204),(933,7317582353594601511),(937,1533938094405071377),(938,49102489),(940,203529),(943,23128251018),(944,201485),(946,13012184418957),(948,34279881870),(950,217873),(951,221969),(952,7588219999861902358),(953,31871027757),(955,17061789063693),(956,8636832199836834),(957,7425738431041672204),(958,215833),(960,213789),(963,219933),(964,221981),(965,47270111824),(969,219935),(970,221983),(973,147229),(977,10104245042033684),(979,203559),(983,31724750988),(984,15490522110117),(995,17135753573012),(999,211767),(1000,215863),(1001,5640831240906476548),(1002,204601),(1004,211771),(1005,49903277),(1008,33461973652),(1009,31871060013),(1010,12004201134830612),(1012,3356741605425482884),(1013,199487),(1014,7444245549811274778),(1015,25530488335),(1017,57594899999),(1018,31869458603),(1019,8742592419293356),(1023,65400033),(1024,11839114910345),(1025,7516303143849202714),(1027,213837),(1028,217933),(1029,211791),(1032,49370767),(1033,32939009701),(1035,13011110677141),(1036,215893),(1039,7444104811786046486),(1040,201581),(1041,7732475925962986522),(1042,7570346339377648666),(1043,567737355584182770225186),(1044,539329297475363698656260),(1045,8777915298841762),(1046,204673),(1047,208745),(1048,188199),(1052,1749582217047980564),(1053,39487557129),(1056,13689750181400079),(1058,24202299085329),(1064,54365329),(1066,34279888073),(1069,31854778021),(1070,896255174690961896468),(1072,1588262417285523468),(1073,1792762621681474276484),(1079,34273571473),(1081,4087236378506265),(1082,1659510221278818836),(1083,2092772301066222106),(1084,66974361),(1085,16789600793133),(1086,211839),(1087,6838365632402564),(1088,54366879),(1089,13479879285156878),(1093,8599858836490885),(1094,1750498386051349014),(1095,10103214249882641),(1096,13010166950546),(1097,5922471102452356),(1098,15490523146381),(1099,15490523146377),(1100,28509047465),(1101,1425851493430864913),(1102,66946705),(1105,66953411),(1106,58767901),(1107,13012050987653),(1108,11969020128410137),(1109,11704364767277),(1110,4402419562538360844),(1111,14592593963652),(1112,2001149307240847881),(1113,16792828323893),(1114,11970670339856969),(1119,8598137351514165),(1120,32945579700),(1121,17488072983064),(1122,8601228505279013),(1123,30253596825),(1124,2319560602484690482850),(1125,8318033647131149),(1126,3068227619003849228),(1127,8315216172442157),(1128,7516303142908367898),(1129,8316453928329261),(1130,1078270508649607589013516),(1131,34290916542),(1134,2180107440857894114828),(1135,49900205),(1136,1913118077396995599),(1137,20287171644494),(1138,1750215465683399185),(1139,3393263744272378002),(1144,16106038318730),(1157,16861684125861),(1179,3091958432413905595406),(1222,28096676493),(1227,32128193160),(1229,9901652058125),(1232,4087236379032089),(1233,600590176353983160136721),(1238,17488091893800),(1239,4582214040905596432),(1240,17488091900982),(1241,44911245),(1242,16662251275426),(1243,17488091881488),(1246,34156429340),(1247,1177662016856293062292118),(1248,65389239),(1249,435270455049298007042056),(1250,4493056915609301650),(1251,8946743038458381),(1252,1071499418283345197590),(1254,33350342324),(1272,3418389583510041),(1277,5119330199421596689),(1284,17141404632728),(1285,7893691442197088),(1288,65389257),(1290,1750498175462418449),(1291,1389292250501490705),(1295,66974903),(1309,15421656855129),(1316,66974433),(1318,20493045356042),(1319,59078809),(1321,31862131337),(1329,48053905),(1338,30254925972),(1347,49361553),(1357,34290919577),(1358,24338846344),(1359,34150123129),(1363,9998691797842452),(1364,66972862),(1365,120943),(1387,66974395),(1388,17140997254809),(1389,17140733544596),(1397,4087236386372121),(1398,1750392832942435871),(1402,17063669973534),(1403,17488091903034),(1404,1750392832666121228),(1413,27832964238),(1418,17072014067353),(1420,47536800),(1421,32808217284),(1429,17136699139222),(1431,15693453019797),(1438,86691),(1439,81561),(1442,1126911498020117295633),(1445,65389201),(1450,115359),(1451,41759897),(1452,130743),(1455,66962073),(1460,4041641207615481897),(1463,1173027688467325008409),(1480,4475607460997318804),(1482,16860476164740),(1519,8741145934869076),(1527,59091609),(1534,32928516757),(1535,66962079),(1540,6677218756628),(1543,9856644067895313),(1545,1071661547869930533913),(1547,34290919649),(1550,25543128217),(1551,8316453934626861),(1556,7984500744212),(1558,5922058382938758),(1562,20492644013581),(1564,9997661133616145),(1565,3697732239499279),(1566,23376050819604),(1567,5569182390880286),(1568,14868013200017),(1569,4402422312391178288),(1574,4257178474545162252),(1575,27825087112),(1579,33193800340),(1584,33469852309),(1589,4403828446706324010),(1596,4258024414541537325),(1608,25280464532),(1614,7258857692533897),(1615,7049264363806857),(1617,17075360851621),(1619,7048441742037636),(1626,66943163),(1629,34274897568),(1635,7048510060961924),(1638,3609259984436666500),(1639,66943159),(1645,7471476821518872),(1647,66968763),(1653,16933634019990),(1657,27971654801),(1659,16860475116164),(1661,16310720350852),(1663,16317309627028),(1666,13081307075214),(1670,8315765930383413),(1673,17488500085946),(1674,29175148210),(1675,16310719302276),(1676,6627123442307724),(1677,25278367372),(1684,16311525660298),(1695,3885330769515879362079),(1699,16655125145237),(1701,4404040798633028260),(1710,16310720350869),(1712,27022150801),(1715,48054431),(1720,66925201),(1731,33479302816),(1735,49888913),(1736,49376927),(1752,1145012002746276724425870),(1755,389390747736080220227266423816),(1764,4087232486191633),(1765,65400009),(1766,295536007888346133676176406),(1767,65376951),(1768,15212553781407),(1769,24603868826),(1773,3752000702277491721),(1786,82079),(1792,10033596720490504),(1799,3429186710475713684),(1801,12941310087213),(1852,16868814727348),(1862,19662099986969),(1877,6624851253026845),(1881,8315766739854381),(1894,27017947281),(1917,66952905),(1920,1959107502054228369932),(1926,14592727389828),(1938,4403828036941666852),(1945,19598094151760),(1995,10280714513697284),(1996,16654588274325),(1998,19670830431770),(2001,25543124622),(2002,39607095312),(2004,147225),(2005,34288008379),(2006,7931348507765908),(2007,5984022775561750540),(2008,181021),(2009,59091616),(2010,174877),(2012,181077),(2013,9998210895723034),(2016,121965),(2017,25549431977),(2018,5174290599591316502),(2019,211743),(2021,3393051811661551748),(2022,12674635214932008),(2023,17132664728724),(2027,16655796233877),(2028,33484826825),(2029,10699422285438477),(2030,26486067365),(2031,16861283575442),(2032,203589),(2035,65383093),(2036,199467),(2037,813190148746605509142),(2038,32808217236),(2039,4602202693385159842),(2040,52529829),(2041,30654171797),(2043,127687),(2044,32932193941),(2047,40143968296),(2048,20493313791503),(2049,130806),(2052,16860746438821),(2053,4476100595728869524),(2054,5569045624065103),(2055,203625),(2056,8354875116201114),(2057,25680499364),(2058,39607097384),(2059,31858448013),(2061,4494221511301360290),(2062,24202295917081),(2064,32945591468),(2065,13456665012137022),(2068,12391577135651401),(2069,12392631184013),(2070,8989294401258658),(2071,26488166565),(2072,8777913827689634),(2076,33484288183),(2077,59091664),(2078,5660817893913029149),(2079,30256742033),(2080,59095241),(2081,30256742041),(2083,213819),(2084,59095185),(2085,13834129845393),(2086,30256742553),(2087,29711232693),(2088,14661852410516),(2089,14502291553137676),(2091,9998691797842457),(2092,25146769038),(2093,3843905110712587398),(2095,2051487103507484191878),(2096,130810),(2097,23380884744733),(2098,7332185136771729),(2099,49109664),(2100,11979542804607061),(2102,33476144821),(2103,16860475116173),(2105,2183831177381321289),(2107,3752634020990827025),(2108,11056628142729757),(2109,65384631),(2111,14868009003144),(2112,127605),(2113,17139658494645),(2114,5174429134292276250),(2115,3392557164545462796),(2116,8670227180917398),(2117,59091657),(2118,5921439235773062),(2121,8777019928701602),(2122,65367705),(2123,13078217176217),(2124,16655125145227),(2125,24202299088921),(2126,19662106279450),(2127,3068225480511735821),(2129,14595421407802),(2131,33479303328),(2133,11020968920664104),(2134,10317281478887464),(2139,24262142864398),(2140,19657938711054),(2141,28506688137),(2142,11757088458445326),(2144,7568867561991580686),(2145,285751209015182340887686158),(2147,12389946037892),(2150,11839786261130),(2152,33473005704),(2153,171807),(2154,34290103967),(2156,30254860821),(2158,30256763552),(2160,11839114910340),(2162,30654171789),(2163,156459),(2164,19670831480345),(2165,130809),(2166,10104240880494604),(2167,59085472),(2168,15489718126601),(2169,7448935515048132113),(2170,38401764895),(2172,8740317007768094),(2174,11757019470249489),(2177,33193800328),(2178,24202298038801),(2179,13835337804948),(2181,34291184366),(2182,11635106588817),(2185,11686650724760081),(2188,3811453721503374023194),(2189,59091663),(2191,30251781256),(2192,32939020485),(2194,1206513730503194565161998),(2197,1071499419523797518348),(2198,11971017158466121),(2199,19662099986966),(2200,19670830431773),(2201,1533938093599765516),(2202,31862131332),(2204,10068163423644689),(2205,33484271257),(2206,48059016),(2208,61969041),(2209,30783394470),(2211,15692245060237),(2212,48053913),(2213,55447416351),(2214,66972879),(2215,17551302691985),(2216,7755433892715146),(2217,66974409),(2218,96443),(2221,130747),(2222,7469548514339352),(2227,96439),(2228,95925),(2229,115407),(2230,849633170962901119508),(2231,97341),(2232,16383071587487),(2233,49378999),(2234,3500820990655270020),(2235,49903285),(2236,49378975),(2238,7515245269902177297),(2239,10071468409634321),(2240,2182526809497419281),(2242,8953894178684471),(2243,31856872077),(2244,14321487285439),(2245,503830878624697415509548169),(2246,9997661137811994),(2248,4402139599398264877),(2249,4401504215877573157),(2250,12942121703469),(2251,14595410397712),(2252,8316453904472613),(2253,28506622492),(2254,17484860682810),(2255,150285),(2256,4401504215877311013),(2257,30251761809),(2258,6556808354753053),(2259,24467488279),(2261,28395928590921),(2263,185097),(2264,496791068624948602080260),(2265,5173551107811849236),(2266,2584130318511991168525),(2267,1016014860589587770385),(2268,49365055),(2269,7894171539812496),(2270,17075377134260),(2272,15147331832453),(2274,19364911748),(2275,14538715573272081),(2276,16310720352421),(2277,3212555566740691498),(2278,6274107029609003),(2279,4263158245243418),(2280,4087445900257821),(2281,16317309628629),(2282,8389711585957032),(2283,5911824375046506504),(2285,28494080651),(2287,12392635386517),(2288,4401293109648187437),(2290,1750639124755791386),(2291,8315765919869461),(2292,12254092484629),(2293,37558921),(2294,16860746704530),(2295,27832184479),(2296,8314513383508493),(2298,15761771947666),(2300,9997661003594266),(2302,5590769657777507350),(2303,28103232137),(2305,30654171817),(2306,10280714513697293),(2310,5118802021523403796),(2311,54366865),(2312,31717663373),(2313,1970353771341206349712922),(2314,4902736164227914764),(2315,66968759),(2316,17555459175478),(2317,1750498319345136657),(2318,33479278737),(2320,24202297252425),(2321,11635913994901),(2323,15692245060245),(2324,65392344),(2325,16868808157349),(2326,66974969),(2327,14537822081400337),(2329,16866929109171),(2331,4494221854898743970),(2332,1736665005568474495500),(2334,49901219),(2335,7444245754626742810),(2337,1659510224232135193),(2338,16661848622242),(2340,4830535838628321796),(2342,4422057950488651924),(2343,3768428022059512854),(2344,17478938051124),(2346,49888921),(2352,9998206727893516),(2353,13764334262921),(2354,3876132708717076),(2356,130720),(2357,59079833),(2358,4403127721062910612),(2362,16861684124292),(2365,37820973),(2366,32677152940)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29794,get4 s29794 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29794 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1548586789456f78f856e785459360fa33216498f1283ca0e03c4b3335185e213f4b0b17a88752c1c98203c4adb0c08a2240a88767e38e5d2aacb6245a4a937819e0a1549e0d2a3ca8e79b854e79c4a8f15d855e79a4a8b34b81024da4a870118ebd29dcf1a3c0a4c129cc9be4464a3f8c88a3e72a85567b24a3f160855271846a728f86a61a19ed528fdd5219f9d4d283d1a62838a3e15591b928fca0e7b085827164a0f161858a1569c49282c04200981cd1a8c68e1a887ef1fb9d29281c9e226449eb27ba0c9262c03600782f507ec20a07e406301889ea2629de927ac062771498b1539d9d260c98236b9d9e15e9c05260dd8a8f89bed05ac0864008169146d19e146497f023972a06b494f155892f753868a757491f1629e8d246c91a75286867ac491b1ad868a75049131a288d77a99c621629ed1230c8c2155857275648c36f1855a6f648af8a3877e8fa4547151914e11b47172068ca1159c0861c5451b1468566165a13d159dc161599c4122adc321559e291fbc68e1569d351f2c7ca1fb98451c9c57e8f387251fdc57e1a09c8d1fbc7ee15f868269647ef1a09a0d1f2c7ca661858a65547cb1a0859669647bf04c85091e3c4d21399ae51e2c78a1ab8682753478b8f49d291dfc04200981bd1dbe31a7d888a91d0db96051464b1929c6d1cec022786473305b87bd0b9c34e02282e51a8c50e15386a11c7c32259545472fc8bf684c85451c3c376842a1e91bacc6a8a346bb22789be60446a31ab9d3e1a7c566756468f7519d3e15f9d2519cc24208a9bb5192dcb615f9c21191c7fe03c464314980f118fc3022b1911914dc5365734623375806e39941170fc81160d4461313684e678e45fb447a26116ec3de0c6937e84b459f20183d514dd4ba57e954a579874a016941a38a90f2594452b263899233f81d64418e55148c312446451f277830285b451b4679e3e7a8856271f45130bb915e1bc417f2a2817d130c4c27b7868279044c31ac868a78b44b3719868a72144a706b9056387448758d9fe67f644837da987911ecc3e1389f2d017c4ce0178c8911dcade2aa445b31885ba5974453156822a057a1ce188444f3698a3d10ed7be51d8aae2ae9481109c74e50042c7106841e181415338b8e3205440df008a18d01bd6b203782c64fb806e0cac74a53c42c703790f201b96b2549874e53c40df2d2832a0a080de01b8d2a0ca8b2290b891643c83e1037c84601b82c60ca8d2a46b95a6037840b1d395710f3e3a635140df46b95a62b08e3656083721f88e2e2c88dee0c887366a380de1cc959d0b1c32a34a806e90b884646b8b5e38d8b420f38efe3c09f8e41a840a2e789a239b8a9e26382c622a8e363899736016975d102ca562b0a25e5dd88125d443cf46b8e2e38d8b220f387e25dd874e5c943cf0db89fe7dd829e03797c61d397410cac43a0f3840a34a806e11391ae38b8e361d9875e109964e37b8329113cb5e0ab8e36203883e10f90ea1d2a34910fc74a55c443b01b840a34a843a1d2a42e5d2443b34a806e102949290b8766109c74a5d443cf10297fe01b8d2a0f3884a109442f61c97a1109d1ae5f3a42e104c75a5d243cf38d8b5e0f38f0282b874a90c43cf41a874a80e89a22d28b42212a42e39b8aa62a783ce26383e65cf89ba4e8440b34a806e5ac944e102940621291ae103c74e523440b38d9456389a42e513805b204805a81e43e35f3874e5d243db2b08aae5f142c75ed874e5cf414f34e97ad052e47a49d406f38d8b4a3898b925b992465388372211806e559983a5ff94425c48b5e05393960528dee0cc83da07582c633f83e25baa2a65c5840a5bf89ba80e906641a901625d8f0232a898225f88ca235892e262970a0648a224548d7235d9051102d4e2211806e559814e0528b4a60e94425ff97124e583320f683e25ba8b4242a43e307580ea06c907a3b7899a5be42c790b814b2d2983a51096d605291ae07cc75a5c5414b3968149053cb4a01b81fe559406f21194e238d96e62d0814e5ba81f20b194420c08ace01b96d620482fe5c4911a26c96fe8a78d262a78e6d0bfc3fe22042c76b881f305396ea5388e365b98b224e581f2245971206c89ca4199f8e87a96d637ba29a87996fd0b0c02604f41f30ec884607c828f100888107cc14e5ba94422b3939603a830238d96e62ea96fe26d88ce0798e428608b0a37e94925c5414f38d96e653883723898b220538ae627a89165be8bae4e594422da968a27396fd069c3f20c8a095053ce365b9814e20496b25b5414f5c483d65388b5e211924a4938e2e2c887da06993960d594420c08ac632890ea446970a0a789a22b6a01605391ad069ce365b983722ce81a62cba1ea0fa83ba51096d607982fe2bd8dee84496fd06ccb5e42241a73c68f02062d8725be41537f781f1053ce2e2c88d0e67f8d55048cd9a7f640df2b8a01502dc31a0f883cd024c5c68ca80f1020c5ca60f80f101fc44a07085c501bcdee554405b3f98fbd015db6a1339ee9) (ReplayFast.packedGroup 6 0x1078601275cb662754d0f2df8efd336c19a8994b7f2dfa231278c9e21bc4c930db837255f4c8b84a96d514ac9da14a4b5b0c88dde21387352d2cdda3748e212a8e24206b4a9b0ac8481238c19a120486323882127d146532a288968b88101000cca68d78001120c4820e6449f17684f90d8c8621cd873e194849e431410b0c7810a0d849e383486ed275cfca61e46fb3738b8289883127e245cf271819a57c45bb15583a510ece6e39a8aa62a843db54b935656f95c20a8c9ae0a8437f14685cd0bfd06a3c0954d0bac06e916404f108802a01384160ba86f90bdcd3a0408d0d093e05a88540b78218b2602d417f38b89c2093414f54782f605f814e3aa959d0bdc2f605f814e5e782fe0df95ae5d083da4f2a2d25c281e25f243db0bf97420db83f222188821f687fe20380f284e8f368c6437f0538c920bd42ff84a8cd90bdc17e05397c20fe89350a0c82a0d5414f5da817e05383de0a0837e0bf83da3f082ba022974222198c20bd43db0bf817e053828232242ff05f814e0f796ae2c982fd0dfc17e05382822e5883a91e837e32295b216e437f0f7883a6e882ff82697c10a0c2822128b4a39a8d2604092da05d414f5da817e5e7814e0fea1de46389f227693ca0bf959e5f2978a5eba1fa869a2fd0bfd6be05f414f10e979e2da817e0bf93ca0538d7e56797ca5f08b8620689c627597ae0df974236b83120ce8f2a4468cfe2928abe2c5978a2488d810dfe12a322414f0bf93ca10e979e2da97c287589c656783da90d8b9e053906690b9f8e36b42ff05f83f20bf8d7e56797c2322838e0df9741158c9e2679437f01685625c242ff6b8817d076c3f258c417f547817e076837e0bf48df33d8d550bfc2fe8b5817d0bfc2fe4f281da20a97ae21d979e1f68c9656743f71ffa2a90bfc1da20a82fe05f42a30668b6a24988de3bd42972738bbd076d79e05f81da0fb947e5daa1de5e281fe4f289c203a829627697ae5ff8d7e0dc97ca0fb8b6a0a88efe0fd987107fe07e2c981fd0a8cb820fb89262d68fda3948a990a5e0ee9319b2d076d79e2da817e2e6843a4b592de51f976a56783020a58df65a58e7e4f291120668d725eb8baa27697ca874881a3c8942e3b682ae5c2a1065e289c203a824607781da0a84d730c089265a289ae8db8e2635f8cfe88542970c08b6a5f18ad235c93ca0a597ae2ea89da5f28d7e874881a3718f2a4428e5633f8d510a5c302258829644d8e0e03888ca88f4d730ffa09227ca3462c78b222ef978a29e8d725eb8baa5f28dc63854d732e1892623389a664ba0c25f28d7e3719b9931ccdd68a64b5b26b897510ec36e0dc95790e4c206061860d05fd51e51f83925e78b725f0843a20b817e2d693ca06689c6277907a3b78c725d0874a8bb970931ccc8a82c9b9e075a42a5e2443b5f0839210e8c92567974235d8c728bb880e18f443b5f08ac60e4979e2098cda6e7a2ee56788765e2970a0db87fe26f82ae42e80f10e4d51e5da947e5f0843a35c83923968e310e4cac60dc979e38f83925d0830631ca03a419906a3e78f0238b80f2201963246f83e620393ca50a87525f2829e58f8dce11084fe1bb84728fe4c73390979d0e4d79e0e480f238b8f0241aa03a26889be451a1064a88c7138fc83a6e791be6c7978a03c93ca26f91c935cd7c210e8e3e35c8e5b5e7970a6e793e226f978938fd79e38f9742567881218f8e4326889be841978938fd79e5679b9e5e289be80e863e41a880e3c091be38b80f110ed51e10e976938ccd765d0443b10e97c651f875a5d0443b10e979e5f08e323228e3701b943d38ccc8a0dc883e90b91be05380f21f9876d38bc3728fc4e0f5e28e0e5eb4e170dd8e2a2068529384c1e623389b68924e0f21797c5381c2ae6074d37075a171054c15234d4dfb20d965536dc06e830456387a8f1a3c088120dc8b5e22196321f680f21c383a6158855676286e206b42f735f829e2d7970a0bd954e0c98efe2038fb281e4daf5d0a1ea5674d8b0dc93f5361c4022214d7f38a97c935dc74a5c24d735c297421d2947d346c06e8854cef2678101336c8563224cb320c8355324e2b632242ab6e5905606b42a30aa82a1322d7ca39d97c531cc84a3464c578189b95314c1960e64a3b06587ea0e9417f38d817d28dc83693549070ab8a39217c9b6241417f0e18b96217a1aa05f9f550e8ca367f883a1312c2da0454a378e08a3667b8a45216e30e216827e0239f95216c4168c3810e09f43d32168d2e0f44c473118c4a15d857a72a4c4b8f09ef5311de5a790858270c4bf32af91192f9cbe22f7857e4624be31a0868a7924bdf7069e2e1629e451a8c6a27594bdb8e6a3951a8c6861a84bd713086821a288a910cdf4a10c41cf007803207340bb02e8c7a8d84bcb09a8885157db6a1579b552f1db6a0d09d512ebdbc60d09aed02ac06a02a4b937b89c7215a9e992dddb5e7b18b4312f9e6d2cfdaf672984be70f4b3b2a28605263c892225898e040459309c888515bd83e164856e)) (q (ReplayFast.packedGroup 6 0x199dca67259c9e14ccc3a19940c30598a7203284ae35484ca18280c6075936e059808e0028c6211b867a03c80e235489a28ff80ba423909a14c8faa41680c2155819e7af8e0a5e940c779c9e927bc9eea32e8c7e38280c63a5905e8ff8c9a30e9ee1031dc6a4db81964de40c36199ca670f985e0919c9e33a80c61f38eda3828e86030871239f8ac629b40bb2c285567b19eb602e9ebd2c2dca67259c9e02ecc7e38280b9132c506032ca72182935a4db8b0a032937a221985a13284bb12e8f45132de721329d552c2c0568439b4a08d9e711afde727a49ef26da8cba1af4a0f2839b6a71a823a7b94a73002816616f809a870860901edc6a01e9c3d059ca72059451f2118605059c51e024860a0598d21147c51e29cc0923aa8609254c4f233e451f12d8606211935a13e8503181937620a884218281d6591800a481920255295fa5888b4a0dd820e147941913ec1ca02444f331681ad114ceba7ba84f26da400b0028d4609cc5f621d426f17c8875057db6a73b9ee27ba8e0a02a40837b888fa7ba400b0029e8679c808212b815e1748f5e70f858a7a08c324088e0a7389fb63df8f7a80790423298c9a23985022f0415f0029e8602084ae09c8d56351826e13f85a221d85fe79c9e6e1569ce27ff815d09cc00a6d29e8679c808212b84fa221887625482720958d4e738845217a9e6d254c082026800a7a19e7212b85a279b84528e29ce1140c9527f89e7908ac5ea351400b351800a2c285d101ac22a38c400b01a8bca020806a13f84ae002406b02084ae35585024d98a72086a2820969fe201a86263ab8f7e3dd8f4e7f490763ad4a734d9809a07281c2152816632d44bf2af8a71002c1ca4d9a3d6152800911fcc7a02ecc3a326407b7d29af612f9ca5002c0ba1878f7e3dd8f4e7f4807a4209d0273f949a31e800a11f407b7af807a73a4cb70268f4232d8f8a3ab4cb77bb8cb631e9ee93d0db6a1878f767f4a38a3ad408335180823d04bf32038836552964657996120c48bf103fc08e67b40bb7bb9e727ba9cee7a48c3203f406b7bb9b6a7ba9ee230c88fa01a80b93e2e02a41d4f8308689a222188760f9880e1898f82416954a18f8e7d3d0cf4221d964e5918e7621196513e1de723dcc4e66d24f6f5be82ae5194f6b39d97a93d0cf4279c8f4713a9e813d0c4ba3d1405712e805512dc4b63d09e7112dc4b612e9e31133ddaa77e84ce6c94743083874103fce0a03f4f678009cdd3d8df268009cfd267c99e6e24f5b6ec9ce273f869673740671a58c7a0199af5137cf5a76a44db1369e4e13c9b39136c4da1379b813d6dbf6764869731e8c3e3268696902406730f84e28568065267db5e8009b0911dca0211d4853267885227d4cb7026936607281c27a4854a0598cb64709ced3d5cad60e84f537ba887613285f679c4f4b6e589d2040a06138cce3271a4f471329ee93ccc87638285f603f9e71348cf460704d173638c8d020c08234b81023458d2221d85ea1748f3206b4ef70838401283cef628340830208b0a3514f4702184f93d0de0e1359e8130bc41630b4f3f36781ad301cc0606b4f3b7c59cf661d9e793ccc41680da0dd3cbd32e21d4ef70908236726477312b867a1b587761dc9ed60d0870a6da84f679c4eeb02391253b5ced621d4edf5698e7656a434b03381360d28885003c00e6184ed72119379283daf608f801108ac22a6bd82226c245d31748a0d08ac22a08d9bb13b3c2366e24c0f6d79b8a6d2861e3df8f763d39fd23034ebf80a84bd3aec4ea1399b813addb5e6e1815e6c24eaf7af9b827c8845273f4c7f31d8c7e7a0466731d86653aac25622146bf31f91c61af4c2f31a8a89094c5be09448c712f906223147d314c87d1055c15630b4c83317a1c9031cc82031847d09ecab209e42972b982953a8d58a227959d291d7aa5d7881a56447ef06593351a7c6e21b78a451a3c7ee1a3854e1a74e9f2bb831a7d64e9b28ba02135cc54a202445f1188d721174e8f2fda4f93a0e2ba5234e731a09c6539bcf4685c4173280817139aca2e0d94e5f0ac88e1396c7fe8b94e4335e97d938fd0fe6754e3b11580ad38cdb6a0879ced383ce0a7274d0311084fd2cdcb6638349d70ac89d5265c92207589950a1e3160a1432f64f912d037cad62db832e07080de44a493f0db9135231cc7e34047332cd893d0f4c2120f44653162919916ac892194447b16a8731019c06611e45af16b88c537cc6d66514de72d99151289ca12780493f2c7893d175cc6a28945b716d81c9172cc5a3fb416f2db8ad617585ca05ba2a1344cdf2344417305ca2a1378c75a5d544a32a284a236b4d132a78de6344486b0a7954d10ee05e3d8420b21a8d2a378820a10e4e1b2488b15194cbfa30786510b4c9c6472420b0b882d20824cef224889633b495733989550d9ce3a0d98c29383cb6a5e74ddb2be8da20b798ae3864daf2a29b61360cade83d4d7f59e8a8a17da285218c8627ef4d7710a9c15264c9920404d73817911534ec41a) (ReplayFast.packedGroup 6 0x34aa2b6211a02e183409f019809d02fc0be68440a331885be33e40670158492030841a00280a213d887617d85da0248d520728cee12b854a33d8e223568066243a405028c05e030800a0f5936e142806a16f81c901cca7e0f34067031861e7bc9eea78c9ee27a48c761018c3e382888a32e904d017c0c2015805e01980d2028a11a01c40a3034a12a2bea45212a4073002805601980d201780c201c8cee0508092333841a028814502eda7668584d665840a313c8c5501cc0d2178878284aa11a3ba8091019c0c200280a201985b2072406701780c200280a235a84da019a2ce33b8056106860e21084fa2d2820e01c40a3017809f030806a1149375017c00a01580c202784f6123841a221887617d85da33b8d5202480860178b4a4c6409f01580c2106800a3cb84f206b9fee21d850a1768d5202885be8c38cfa3688cca0278851028cd5214281ae12b806a02880f203e9132368a05d028c06a354850a13c84ae37d854a33c84463d2a26a05780ba1868f7e3dda01e7f480ca028412f05e8091030c0c2019812d01cc80e20a807104ecc0233e40c304e80c221d88862108d5226889ee09d84522fc94b904ec0c2015800a3218d3e09f80d214540c301980c204bc59235440c3030806604b800903ec0fa057412f22186c203c84ae086827e27b850a7f88c620578cfa33380fb05586263dfa01e02e8e0a032cc3a3298c9a23e8c766e240bb02e9c95030c0660308d5209d8885030c00a01980c216f8509030c54a14285a603040c73df8f763379fd203184367c79cf68009eb5031de563d99e1d030c4ae086809209f89ee7f8815e18a8f7e3dda01e3ac9fd2094899e02880ba30e88fa28c87c274140bb7c787f27ad40a33d89ebd019c272015c05634a806501ec5b215940730328535019c0560028d3e04f854a02e84ae0198df614184fe16f85a6031821a01c9ac201e94a6028862a3ce8f7e3dd8f7a8078ec20309cfe73e88f232940c7002887634f85fe002887659e888604e8b4a2108ef501cc8860978505019c05603180ba12b800a04f854a0158d3e03e80664db807a09f812e529807216980a218a8f3a3df8f763dea01e3b080c273f9ce273e8c7a30e88f232740c301da4922529eba4209e7d028dcee7ba9e927b88c3a3cc407301c862a3ce8f7e33784367839e4e10c9cdd019c06602880c103ec0ba002813e16f84fd02ec05602e80c717f887502ec00a04f8cf60158d3e04e80ba16f85a6059846a0088026023885a03180f9059c0ba015816606b8d9230b4167015935a12e8f5102ec00a04f854a0158d3e12d935a37d816608885c602e93768b385ea149887e0f9853502ec4b63d680ba019422300284b604f81664d685b28b38602210882a14d4167002813e01584b6480935a33d81ae3648a8901edc6a70f807a727413f002805604f800a0158cc212d8cfa13f8c5a06b9359055debe1559c9d04fccc22fa413b224889626440670199bb1015c3d601540fb01a9375030dcee0899ee502ec22202e406771a82327264057015800a01985a642d40bb12d9e7278c86967ba406713f84b63548056002935a37d80ba15285b2019950e03082761379df9030c4b6506800a01585b2152935a37d80c24d68df63e094b9019c00a02e805616c854a12d935a37d9376019841e408874233b8b49019c4b6030825a01982363af9c3d019db3a6d280666e040c312d9e7278c80667ba40bb12d935a0028056333895101ec4326ec407378c807a73b9ee201c84368cfa491028c23e0889cf9017c20e6e58139015c1660028056023805e318841635480a212b888606b88767fb827602e854a16f8cf2110a3fe3d289f62e380c2033820e84a8b4a014a3da098815679c9ed61a9870a48740cf2108401030e44604e803e03382f22d2847502ec056059800a0178d5202881ae37d80f225f97fa36880c203e86d612b826202e9e727ba9ee27548c7a30ea1561dc40bb15580ba79b9ec604f9ea9098dc6a7299c3e2c29c8a04fc7d242340a30238c62105846622182761d08b4a00f8102274813d015c00a059850635a8262086950e028854a01580c679c9e927bc9b6a4589c69032ccd650694ba0538ca255240a31418d6a31880f211980a2031941a0328bc5098c00a059805e14180c64dd85021418d6a01a80c631880f21199fba007802221d884208589621af8cfa02e825a32b908e31f8691050c08e31884161198142020cb4a387407b7b8894a7b9400f0039a11015c0560208079015c0563dc425b3b39ca5094dca6712a0026ec405f147805d030c252354405f05980c2086860a354825a098826627b9fe213384ae01e805e032808318a8c0e3df8f4e11f9e8a41d9f25017de726da9eea020805d133c4ce4d644cb6f39c962859ca911fc7f22d040cb1898f7e3d38b3e1558b75031c0563e140c30598a7203284ae35484ca03180c2152a3fe19981571878f7e3dda01e7f481567a29f267c78e0a11f41571c4815614c9eb51c4debe32e9869))) (q (q (ReplayFast.packedGroup 6 0x5e5949605587665c641571f687fa201977a03c837202f414302d8dfe02e80b61c8814e0ff897a1f681560578db20bb814251099b609f94620af818e27c889e0a2a17675e414302e80b6055872205382b225e815e05082ee0ff89f28248b1e08f85621d996fd08fc9a6748415f1c8814e27e8b3625e87da1fe880603c81a20579456518837238aa0922278b1e07f856251b41ff2698b7e4029f5d057c1a20ac815e22780be61e8b120db837240d9582404820225689a65d9415f0ac89fa5d6837238a84960eb958a3bf82022df9781055d466055975e1fe823d055c722053849607f959102dc0a64f680a602e8dc64ef80b64f2a0767d997de27989da0fb886e4c993b24f193522b48926233830205587664e541570db93be2da8b821fe88064ea80f20728e2a20681a261b9b9902dc0ba02993be2da8b8227e8a12055a1de4ec815e334a25a40c825e2bb890202d93c64d48926839836e3929049097d3961d99325057ca12877a32e4ec8ab64ef87da1fe88064ea80f20dc81a202f93262bb918e24089a209793c5055c0ba02983fa055932502fc89e0ac8de67da83ad02ed526029933a02f8dfe02e40bf54980a602f87fa4ce94aa54a951253f815e37f93ed057c722547897a5418dc60ff830227ca0922ef8b1e09e8a7a385951502fc0a607f9339029c7da02997de7d983ee21b80be09c815e09887fe0a5d48e56997da5e997165dd8b6a5b7426381d8b6e2b5821a072843a03c8eee098821a52395a65e997168c28c961d797525ed964e273832e2ee4287276970109cc0be05780a67d983ee81d97de1f682720a18c9627696fe1d9946d0a1d5661d9940509cd46608fc7665be415f08680a67d988060728b6e1a787fa02f886e0fb8ad681d97de1f680f206582622918b6a26889e6276815e09c8c9608f881a5ee42732da959a56095aa099837238a8e5225d4263302864a8e98fe902fd52602980be5f780b902fc0a67d9886e0fb8b6e1fe88061a7951208681ca52a952a53f80f2206819e1928c0a38085ae72e40a7029952602f97a60fe8aee1f680b65698c9624097b502fc0a6549814e2cd87da02f814e2cd948e5e997160ac8aba066839a2388f065e490321d28a222879752226826287c83ee20e9ba286e42630ac88e25e48c96034a1e25ed40bf27e87da1fe880652397da5e980c65dd80f238b83ee38a83723a98efe5e48b7e0a597b5029c2621f680a602f814e09c83fa2bb8bbe0a180b721080b50a1c19a2688ab687789da0a18c9615096fd0a1e1f23a8a25656640a702f814e0988272029880603c821a07283fa2bb8bbe1f689da0bc97ba32595a9029c0be098814e09c890a0fe80a620180f208681ca1fe819a0538aee2ef89162d489da0a142f33a786e61b790f50a1c9fa6fe889e851978238a83723438e2d09cc3fa2bb8bbe2688ab62458b265ea82725bea0c6276902a5e696ae08e959109cc3fa2bb8bbe2458b261fe975e0dca1de276977e5e696ae5648a360f19735098c0be0fe8aee2ef89a205389162d4951209894e235ea1de27695068cd95168968926839903633f90122558d45098d5120fe8aee2ef89a20538ab620180f2067a1de276a336545825f380a25502fc25e09c819a05387da02f826209fc14e1509441098c19a09f40bf02f828652540bf20180f209c87fa05389fa097819a2cd87da0a1945638a837202fa1de518889e098946e2768a2502fd4560dc8e2a2e083ee8c6940602f8efe3259f8e3f6946e26583e90a1c272097819a053827f1f682b20e68f0640c8e02288427354a814e09780ba2ad8b8208687fa20193ee53f81ca03c8e2a067826e87789e60fb886e52aa1d220683763c69cb24688caa3808a1909bd5068cd80ea270806631089da545425f5ea95125e787da097836e8e794665be87161fe975d097d5121f6946656483ee097836a6e9875a5cd42670668efe402839a86ca225098cb7e402a225097c14e38090e5096cb860c48dca7e2a1e9094ce024d0423f5d69776217976508ee38e3948a65088c43a2ee41fb81ca0da35b817b4d0814d059d46251b940651580f226da302362944e3bf8dee879415f5259456518946e03c940602f837226d8196299a0a5034c36e0c080d1055c14e1f683ee4f681561fe8cd21d9934255941574d487164ea41431d996e904fc6c613f413b38a879504bd352567958a564959a2ad819e019411b2ae82b2700839903ecaba0ac8345034caba26182b270040cb0468285031d7765238716569404f2ff8c2236a804d030d5a65d4a2da5dd40bf515881a50140bb53887664fb409f07d8e3d021c32607e407b1b28735019cb6222e405f03a9505015c23208f9ad9003c23a6eb4007015826e001400b2fb8139001c06601780c2015800a02780d20018d6a021a11a653834a09c8af601e860e21188364d680ba02fa0bd001c0560278066030800a04b80d23188eea0238b1a653834a68b8af658c80068b3985a003a0bd027c066017800a0278d6a136935a) (ReplayFast.packedGroup 6 0x5ed8c964f5404f03780ba01997fe569403b02e80a600e814e05080661f680be4d0828a35b982e013979102fc06652480ba029803a05387fa01997fe05087da324804e02f958502ec0a600e814e1fe814201987da37d804e04b96be5ff8baa02e8b6a15281664c9412f2da82b204b828a08e876a1d681d658488665cc412f5ff8baa0ac812e82489f20ff8b222ef8a7e3988cfe566a4ca562412f284833e37d812d013c04e877403b01997fe2ea81022b58b6e1c88d2a830a0060f3803a37a41430198baa04080a61f697fe56492c603797a65af819a51981427d98da621b8151066c0665ff959215280a61f696be519814281d9f662db869e4c690f5050cb3605382b208e876a1d681d658888665cd412f501935256295a603a812d029c0a69348065048c19e4ce40df5248065029c0a601980bb27c8d2a35440a7019949201980ba2ea80a60fe9526545933a541885e4fb404f8208b22019a1162798ae62ea81020fe886e0138e660548a9e23f40bb8208b228308065029d4aa5ff806702980de90e80ba01980de05081225ea9f66053819a0db93da3369719066d6aa01995a9048c0a6037a43a01993da02e80de7d9814e05081e622788e60668121079c8061fe814202e80de7d98b3605380665aa95964f0825e5d896a651a8d8a28d8efe8a59739050c066050897a5e540df02e80665aa80a61f683fe07981fa4f683fa5ea81fe066836e3258222037947288d814d088c19a2da836e0e98f063be8c960c08e5e607814e0ab828681d41ff0fe8aea502956a1d2a0f655d41fb07983fe0fe80ba01996aa02987da2019fce23a814e4e381fa12082b24ca940a0db826507ec1e60ff83fa02e806651a825e4f041e70ff814302e80665aa80a61f681e62ba94224ae958e4ad93b6325978627684a502ed52a019c7da050826202981fe7d9814e08880ba0a2836e07e806690e93264e5a12a0af93a261e902a40e8fb23c4a0f290686464ea40bb02981fe01980ba90e93b1088c0a609c81ff050826e0db81fe0ff83fa07e82622da80661f693264e58ace0c096de921828a0ab93864ea881e053875e03887fe4e882224dd426f0ff826d07fc3fe01980ba4ec41fb050806609887fa20180a67f3814e27e827a0db80ba07e827e22796966c381fd0a2c36e27541ff2da93c64ea80f21fb8e2a07f427f5a593b109ec0a607e827390e826f5aa80664d441fb0299fce05380ba2a888061fe826201981425aa8aea1f683fa0ff886e07288ea068826e0dba31a3bf9f8e89881fa22780be72b881a4c741fb4c881fa4e7426f4d38a9a4c5426301980a65a593bd037e2665104067086814202e80a61f68262066826e0379f666c3814e2278e5e019836e32585fa89981225b3a12a50e40671f68142098826e02980de7d9814e397889e2ac9b0e066821a02e96aa238829e0af81224fe95620d480e201941237d980a62018aa22c340df09b814209880a62ba87da0fe80de0db8c9617e8122099814e81d89da83d9449099d8723c190328408aa9048c142037836e09887da61c8efe7e38f063be85fa325886e0fe826e0298e5e0c0a172874814e60781d681d94127f3829e0ab89da7f6812248b96ce5b88d8e12840df0fe96aa501886e0fe826e0508262066821a02e96aa0298aea1f680ea397814e81d9fce0cb80de2769afa3948e1e3778266558874a55b42678d5826509bc26205080ba02987da09b9f666c3827209e836e32585fa516a12a5cb4273053819a09c426f098814202e96aa0298aea1f683fa09b93fe0db85fa83d944509bc0a62ba826205080ba1f6827a0db8c9617e98723c1903209b814e81d89da83d972d09ec0ba5aa958909cc2b20e68f0640c826f8408a21098c14207980a60989f66053825e2ac826e0db9b0e5e694660f1a12a5cd426f5aa9591098c3fa51980a60798262053a0762769fce05096aa5e6959224196f9098c3fa0509466097d6aa1f680ea0349591079c0ba5df414302981425a59339050c142029825e7d9814e85389a202e96aa0799b0e27e8b8254193ee52a95162aca12a233a1fa53c9a7e40741e76c393ea54094a2542a12a2ac81e623394e6373831220783c649b8b1285e414309b80a62ba96aa2e080ba097a14e2689f6605389fa2ae9b0e09895068cd951603a814109bd6aa52a426354094a254283020798e1e2338dc2861425f02e80a60978aea09894e23878dde0ca426302995062b3951208688067f381ca03c814e067826d097c3fa4fb423f394986d08ec36e39b42035cd874a5be415f3628f3689841572078ca1050c23a3fea3ad02ed42202940b738a94fd029c0a602d8dfe52380ba0298dfe1c8815e0bb83fe27c8bbe29ea0922c78156053897a02d82b25e4814261e902a7e397b60808a0634d95a5057c0a637f815602e8722053897a02d87da1fe880603c948e5e480be0dc9775055c0b65e940a702d80a64f54143269889e284a4ca75c8cfe22d8d4102dc0b637f814202e80b61c8814e25e97aa)) (q (ReplayFast.packedGroup 6 0x2984d259141e701e803a1fe977201997d62018632568952203c819b8748f1a3c0814338b97a1046cafe16e991501ec06601e811a56a87fa201977a03c952a2d7819a4f68d8a3bf8f027e3906a87a908a5d597966e78141066c06601e811a56a952a1fe977a20187da08197da2b081e652583f22e89756036831220497ba36f911a0a789b206641e7019807a08197da2b0952a1fe977a0dc880603c87da079838e37841e721b81e65ee876e5ea4207019807a54a87fa5de87da088816652541fb44097b9046c07a01987fa201977a03c952a2d786324f68d8a3c0906a04681435f68ac288297a9046c06601e952a18c93da2d787fa5de880603c8d8a3c0906a42297961f68af26e5816606b8aa652586e60f7835901ec11a019803a1fe880603c820601e937a57a81fa0db8b5e00e87da2068e764db815e36297523bf88367e38fb291783ea04e825a5ed407b046820620180f201e87fa1f68afa05d9fce053814253f933a52a94f220683760c482fa2719511050cb56092836e05093aa4d19725050cb562ab881a0508312057911a450913e26884a5050c36e050424b56093520dc85ce564420701e806600e82224de807a04682220fc880603c87fa57a836e39d88825dd88360999751046d67e01e40af0d4808e092407b019803a02b937a02b87fa07e807a201820602b811a03c83720988e7656982677ce8f1a3c08e2e5e9426339d9751046c80603c87fa019803a18c811a07ece765dd411b39d936e47289ca26e979244097b502bc2061fe807a02b94f202d94fe3738306205811a52a83767ce8f2a4428e5633f81ae3688d52927814d046d1b646c880603c88426fa875252e81ae3cf8d921b884fe2a284923548d4680d85c23338c0902bc80603c87fa01e87da04681fa56097260db9f3a02b8f1907ec1fa081425f12f9735046c20620180f21fe807a1f6863207e97264ea8306065875257e81ae36886e2053850a0388119081c80603c87fa01e945651393ee0dc82065019f3a3c68f0238b9465081c7fa515807a513881620193ee2d78e76523837245e917203c87da18c88426fa93263628efe3c08fb241a813a422850e5189b9606b90561b8931a30240af3c0a31a5d7407b01e806600e87fa57b806600e937a1fe820602b8ac620180f220d803a1f683720a381e639d97a61db97b5081c7fa019803a57b806600e80ae4de803a201863203c80661f68b5e0dc87ee0e98f0241a8e764db89de5e940af39d948d01ec7da1fe9b9e836814e01e80ae53f9582515975a0a2975d02bc7fa20d880600e838e01e8402079a0da0539b9e02b81fa541951652a89b20dd881a0c082f902bc7fa20d880600e838e01e8402079a0da0538aae03c87da50193ee51b83761db946501ee0da20da47a2019b9e37786320cc8bb616a8dfa01e81460d886c62a881ca02b418752a82b250140db6278562428820634b812606180da18242530838b4a09442230fc8221096c1d6143961505dc1760e342532bea45206ba46e351424b15291566948981088c20e06b86e662b420b0c886de1b19c1d029c3f262080a6886416b0c6816a866835107fc72e1cf86ca62b41fb1f6816705981ad079cd2e0e48561067c63a0a4419b766979505dc86e89d86ce1c7416735b8da2575814d019e1d601940c37569efe2859f0502fccfe092406321b8061019c80603c806602f93024c280c205d95a5030c0be5ac975254987fa5dd83721f6a1ea3c68f028c697a502fc0661fe80be53f80c26b89339030d1b246d817652a96b253c881200e952287a9f8e41980ba0538b5607a908a5459df654140bf01987fa03096b26b88b5e1f680be05993aa5c9958206583120db83a63bf8f027e3906a89c908a5d99df65d6416702f8ac22d781664d48d8a3c0906a2e789c656441671f683722d780ba053814287a8f1a3c0a31a36293bd050d3a21739735030c0661fe803a4bb92f605d95a20309ae24f340c300e92f64bb97725ac974a87a8f1a3c08d8a2d9807205340bf212a4a902ee0c20378b2258a406701993ee54996b21d694f1019c0661fe80ba52380be1e4940502fd45600e948621183722b08b5e2de917a5aca0c203780be513a34e389814e51b881287a89fa4468f1a909825902ec0661fe87da02e913a2d787925ac80de05382b2030825204bc75a55c40bb00e80ba5f340df34a88460b1807102fc2063b4407334aa0c221195520548b2201c40a71b29a29019c80603c80a652380a60198b6a1fe803a52193265158ac22719e6638b40a701987fa00e80a64f597ce0b49775029c0662da87fa00e87da2b480a64f393aa0dc8e2e1db8f024f1906a84d89be77d93b1029c1a21fe87da02e89c627791ca41a92964a48f0261c839a0db82b2029958102ec03a5ac8411019c80603c94664ef80661fe975e47289ba5e689ca77d977d029c20a05340675e8803b019803a36d404f0db9f763cd83e900ecd0a0198db60199492029804e00e80ba05080662ea87da5238dfe) (ReplayFast.packedGroup 6 0xe18d6e8e89395091c1aa061814e0b58622203806e50f8d1a3498dd609182be1f8a34e36f424720394425bf863e26c82450b5c14e06181aa2e682d600187e21f9944201d97190b5caae1f6832651087165c641ab061814e06aa1d6019950e0dc8aae27e8b5e2e68b7a84a935e02193a203ca1ea0c491be4f68f1a4468e2a1be900626888ca25989228c493c506ae1d606a425f097973106acb9a0058186053839206a8b9a0198aae096880e021a34e897911a3c682d60e694960eae1022b6439b0dc8aae27e8b5e2de8e2a01d86fa40188ca25990a251b42d751380765d541ab10082d5061c14e061a1d606a80162ab839a0dc89fa2d78b7a56a956655c8e2a0af87e283c8fba3ef90323c3904628783aa25195910e6c38e89d83f235ba3a24d241ab06a9b9e00595660e0d58a0e09591061c14e01980164799352543818606b8d6e3648d9e6148a8a2a04393019a2cd0e2c7ea03c41ab0059566056c43e50140772068e2a0dc8aae27e8b5e2de82b2874830218f8f1a3c7a3663c08caa4018efa9308de6056834601d88f606a8ec67f08a2231388a50e1c3f20c8938a3e3829a37e43630af83610e0c2be1ae437b3e987750dacbce882435b0b7817d0cbc2de3688a427f88221005d67e005426358c82610b5c06658c800603c87e64ea42d32e695ed005c2d236d8015098c08603c42132688ef1021c286021418b0989755005c01608482d60ab818a20b832e1d28fb603c83623c0906a27797350cbc01608482d618c81fb1d293a1005c2120b582ae0628632005832e8f781fa41a8f020d880f21ff9b2107ecb5e84d81b226e81fa0d4ce765ed432f08482ae20b9b9e2ed8fb603c83623c0906a1d781b258440172e6936e0058b9a4db9b9e4ec814e1ae93bd0b5c18a20b821218c82d22d793960bc924a0d6a03a41a8f024038caa06b8fb68aa8d6e03c87da288819605383a60928d9a2c496fa2a29f8225740172808ade005418b08486320b4818a0da832e0b583521d297250dacb9a4db874a4e88bb61d79375062c84208486320b493965b983720d6a03a41a8f0221d87da062435b27289ba5ba91025bf43534f8874a26889ca49e92760aa97310cbc7660ab8ac65dd837250a97a50b5c2ae0d29b9e053832e0b597590cbcac60c9e1028e842476e596e9084c2d236d832620b86320b48b9a46193260d4949645c832e3ed8a022b780160799326510882e0e18b9603c8196072824a914835a12981ae0d88e1e3668f0a818816a2a28eda0758d46091821280880e227d8a2a868435b2b7a45206b919209280f22b781ae3878d9a8188a8a14f87d68048c0a1ab8e5270b401720b8b960cc8dde6e7a3de005435318c93260b494420c9882e05382be0d683520d8c7ea314435b3c0906a0cb8f150d4cfb603c432f26889ba0f4946d0c9c3260b48db50c9d4560c9832e52586321f883724c9944e83c8fbe3c39872519432f0cb82d2461834b0cc883a2808b962b78dde5959b9e1cf8862323432f515832605386320dc82be2ab932650a94650c9c2d2510431b1fa80050bce4a25c542d7272a10261442a727b824a3888d55067c2a606741fb07e97950b4c84209642c72848e81057c58a05742930199a950a3c06647340f722f80f5067c37a067428b2db8f550a1c06635c427f0199a3109ec066667427301985c909bcb2a1cc426700e8885096c06621d424b3748d1508fc0661bd422301986fd082c0661bc420701986ed07fc06620241e730985a9066c066460417f019992105dc0663b2416b34e8dad059c066278415f46a8651050c0660e2413f0199721046ca8e2a440eb8c988a902bc06611586fe02585c5029c0666c840871f9800501ecace2618efe3c18efa40c89fa0ac8de640f88ee0d1406700e806601e97d61fe88065dc80f254880a64f3808602b83de568811a00e807a02180ae0f795a221b880654880f21fe97720dc80665f587da05d97ce37180da3bf8141036c81a38a9f8e3ec90fa0ef813a3f78e5502bc03a01e95221fe97721f6948602b974a059875a5f340af029803a021840221b807a201952203c93ce06587fa5dc837201997d638a80ae44097b25e881ca4528e2e26b8efe2df823e25d40af029803a021807a521886e20193ce54880f21fe97725e380ea5e8817e18596467e1848a04f408700e807a20180a64f380665f587fa5dc952203c92f64bb80da521808656880ae046d74a452815d02bc07a00e87fa5dc80665f592ee4bd880603c80a6036948602195a220693ce20d832207f9dda12286165914087210831a02183820b5816a02b40db00e807a201952203c87fa5dc80665f59bea06695a1029c03a01e95221fe977220180f201997d618c95a202983f20669485029c07a00e87fa5dc80665f5880618c95a220695220dc8e2a03c8b821f681e6521822227a97ce5e38dc62b280a65d280da0c4a2621c397b23c68f1e2338f020468ee1029c03a01e81e652187fa5dc80665f58632568881a20d9dda0829d96)))) (q (q (q (ReplayFast.packedGroup 6 0x1bc04e5dd92924a5801a39d80725de405b67581f6027833682d811e22c81ba38e404f006804e3a282e9013c01a005804e560977a5d782465c9831220784be5d69fce5b981e21d293aa51583f204aa2066e540377fc9fbe00d835d013c01a2b78b9a0dc82460449fce013a45201697aa4c393125c697561f8881287a83123c684be3c0979661c82a64f6405b0068ade914854a0928e2a0af87e2016927a49d8e2204e806e0a98d465cf80be4e8413b5cd8e2a20683722d7825e5cc8a562978a6a0c389be2e7906641a9f8e3ec90fa91f8f020ef813a395987207b42bf492924e5b58e225558339098dfce0064113091801a2b780162e695aa47991ea55c9fce092a452013956638895560444247360801907ac30238141ab1a19d8d013c1fe0138261067c3f2437a0a221a9719061c9c6148407b0c2819d00dc0360b0404f0e28005006c07a20a814e2ab804e0af801a005867a06181aa0db942a8b7a39e5e941ab87c98523b789ba66f8d26566418701e804e0538aae061836e06aa2a9061c07a053804e0068aae005882a3ed80f20d88f0241aa20a564407b013867a36d814e006804e01e82be2ab82d20dca3a250a8d7a5e9407b0538aae01382be006807a0db942a5d78aae0c9407b053804e0af801a2ab8016560837250a9591013c01a0058b5e01e804e06195660db81ea5b5a2b620a971a898a2aa3ed8f1a1f6a2fa03c41eb215a12a0bc41878b4804f01e801a05380162d7804e5b995660dc8db6493924a2ab82f25c6881a2c096fe01b96ea27282fa0c48c8901bc9d20aa404f006814e2ab89fa2d7806601b836e0e488762038846013977a5c986fa8f289c65d7404f053801a01b807a019887620388460e48aae2e6808603c804e062831244689c63da97a5034c3525ee404f053801a019887620381ea0db8b5e01380d284189a227482fa0c4973d013caae42289ca41a82fa32a8312013927a09440d34ac92ae09440cb5e48e765e5406f01e801601b859e47991ea0948edd01ec01a086814e2ab80162d78b9a10080ca091807a510818680e80d21f68939091c0ca0db801a0538aae09182c60ac942a5be40d30ac80d208b82390b1c246510426303c80865b9424701980ca2e68016006821a100814e21e880e58c836e03c8196021945629d9d19061d06e3be906a3c090667e3836e0ac830285ca36a93040cb005956601ec01a01dc0662e680160868d8501bc0162e680f20219581006c07601b801a2e6a2b64db407701e801a56b806e01d814e2ab93960af93da032a12a09193a1032d3da2e68016100932629880c7207838e4e8407b01b80164d4406f006814e01e806e031818603283f231ba2b60db8aae390818a43b83121f6a3724e440cb053801a01e806e03181860db8262215883203297521d9944d098d7da1d99185061c2be2ab8e4606191860fc8c6e062824720783124e486aa36f4187298880e8b78e4639d8016298a30a0628b9a034875e038a27a4d640c701b801a0058ede32c807a005806e0068ede21580c61d2842501bc14e01e82be00695ae061806e09197560c4874a525950e0d587da2038dbd091c186053807a37d806e39e910e3f5801a56b80761de87020e194962088a6101bc1860db814e01e801a2ab82460a082be2aba34e01b82622079fd5098c7da51386aa2b6406f8d389fe36f8f063c0881e3be903241a927601b8f15091c14e209887606ac7da84090ed061c07a006801606195720a080161d29405061c14e01e80166e78381055c82683d81ae3559a2a3168661032c14e8b78aae43b874a0b1407b006a2b601e80765c6407b0068076053807a0a0944101ece460bc80165598b7a01e96d605587da0ea407b0c0836e2099b9e5ba88761f68ca23938079031c01655c40778b4801901bc9a22ab927a51382aa0ac8de65cc88f60d1404f1088416059401b0138db6013801a01b93aa019827a5439776515875a5c9404f00682d201d801a01393aa0538b7a5b982be5de80c6515950e0e183561f697262039071031c36e0c08a622078e4e5c9a2ce6e787da01e975901dc01a0b4806f053801a01393aa019950e0ea9455013c016560401b01b8076032814e36d83722ab89fa0058b5e2e68b7a0bc936e0af87e28e89f768e780063908efe3c18f023c493064bf81fe38a881a0318fb240c906a2c581b61f1879636f804e2878f16250979218d8cbe058830e25a88a2006406f01d80ca005818601b943e06a840a55941ab00595a501dc0660f580760328b9a4db8b9a0fc826101dc1aa032814e09180750b5c402098424701983d501dcb9a021918601d97da0198e022b641ab01980ca00581aa091950e4d44247005827a569812e50141ab03281870058edd032e1d603241179109f722aa40cb09181aa061814e2ab82d60c98aae27e8b9a021939649280f254383561f6880e0328e2a5b583120ce86fa44688ca25b90a25bf40cb0fc92525b6831236f911a0a789a20459f9e0c580c90b5c14e2aba276) (ReplayFast.packedGroup 6 0x9983fa02d83f6513945683c94925254037017803602080b601780da51081f25b540db036803a22183ee55c874e56940db00ea34e02e887620380da0ab942e1d997a5036c40e51340bb07e932502dc05e53880fa4fb80b61d2938253c40b7017803a8b38145027d422541408303e805f00a809e02e80da050805e54897124f397725f594860209b9e5e380b62ed95a102de1d27d481e9020c05e5c480da52187665f3405f05080da02e809e00a805a4ce952a53894fe4fb80b605c8dde017808252a405f2b1881a0dda1d20c08f1a3c7a08e3be9b9e0179b6d05cc0ba01681424de40db02e809e05081724f3a12a54880768a495a25dc83725f597ce37188360364173016816f84a9379050ce3602740bb396809f02e809e02f805a050409f1ff809e36140bb02e83f605b805a5c4974a5dc97d683c8fbe3c9a26259f95a105bc16e0fd80ba53c952a53f80b659f881637391b646c94aa87a8f2a083910a2d2a04505bc3f602e937a016816e5c440bb43c80b905bc3e2016814502ec14602e83e25c4414753c95261d394e104fd4e2006971103de07603d82e22dba08266640f72db8ad653a844e03d953902bcaea9148f3e11082060a3865a01080260148c2a14b81c209f408b110851202b808a127407f110828e04f8042009a02601f412b0348ffd03ec03a52740830cc883a1cd9b9e0d2808206b40d3374967a2d2a48a351844a17d84fd02ec17e01640837ef9026009998d00ac02a020803700ea2cd00ac03604a94ba4dd95e6020803a0fe83ee21d941a552880e0c1875a593802a588814e0ac942d020c03652e9646011c3f6016402b508803a00a818a034403700d803a8b3812a00d83ee00e808221d880e01180ba05380fa1d4957103ec30274687523c793a23be80e603e40bb00d803a21d83f604a81a60fe8b8a2b58b6e82083a2051816e33d8cf21219a2631981721ee404700d803a21d83f604a83ee069880e0fe8b9a020945651394064c9917645b94960dca1ea0c48b8638a8dce3c68f1e3c88f2a3c08eda02e814e27e8b66011807a0648b165238e7e5089112519946224a80ee26681de3a440bb81d89da5198a5a51b4037020812a00d840200580ba20e91be521813b1d7971102ec08204a8036100801652180ba21091bd02ec13a5d2409f1ffa2f100dc08204a81e239680ba0e4805a027886e00d40bb02081e239681a604a839201697d65f38dc60f795a202e83724db8076027886e036c0da3bf842d078c1a604a83de02083f601697724bb974a4bd97d6568a1ea3c6a08e83c971209483f6020805a5d287565f341bb06b8c6603f8a4d069c59e36d4083020803a8b3812a02083fa069418b2baa452504824a3884083062812a02080661ff886e538819e00d81b71d793ed069d3ee1d494f1067d4e21d194f1020e2ce21d812a033818a0678876203802a46d812a0f78afa20a952a52a94fe53c80b6373a1ea3ca910a3958cfe0208d45067c12a06283d6019886e188418b04a81864de803a0fea2ce4fb876a1d494ed061c3d60198db505fc7fe65a40372be83221c7a2766e78035050d3ee0ca94e104ec74a5c4412b099812a22187fe047412b099838e04a888601987fe016974a1d1971104ad4f258c8746538411f591805a52e41131d896d1041d5a200694a9037c05a02740d30a2816d011e2623ca8f1a0ce8b8227e8b662ad86fa2c588ca25c892214a946d00ac04600a81c268d40bf5d297121d2948502ee33a5db409f00180775dc87e25c4406f01b82de05f8ae2193a09e041a0fe081844e0508b1901bc2de2b88da20cb806e8838aa67ec406f088823e1b4a4d9016c016016804e56991ea479801a39d807256a405b013801a016807601b809e39d80ba5d5874e5c6406f01d806e0dc8e3602f8ac239d971a5ea87e2034836a4f640d301d8e3601b8b5e02f8e765ea8ac2016804e006819e0698f02032906a81440bf01d8e3601b83720138b9a5e997165f687e220680be4db98723bf8f027e3906a8978a5688240bf01380765c597a6016806e0068b5e06983f25e4a0a22af89be0a782fe2e74077016806e013801a2e680660e4808654380f246f880e01d8ac239d80ba06297aa06193d901dc05a2e6806e02180f246f880e019950e0e483720138b5e2de97a65d493d687a83122718f2a12f911a8f297922928a5224f97b677d89d223697da3858e2a386405b01b804e0168db600582f246187e21d98295016c06e0058b9a0b580760e4a34e0168ac2019804e006887620384be44689aa02f913a03740bf032a41e03440770168e7600692c64b280725ea405b01b804e5e9948e2b18302016975220484be44680765e489aa4f5a41e5ed405b013948e5e9806601b80162e6805a10093d665d89c65f6881a18f405b013948e0c08ac65e993024c2806e0068b9a09e97da206808612f911a03c80ca26889aa23797b63448059027c06e0dc804e5e997525c5881287a83121f884be3c697923c08e2e61c80f206d93d5)) (q (ReplayFast.packedGroup 6 0x7b6857a72340f753781a25b240ef1c19e361628649034c02e012802a03c80d21f28bde1a18be221c82ee0928d9a39a40eb1e980db036847a03a80ee1658e7103bc6827b640eb15e87f5036c7261e240d3654919661040cb00a81fd01ecbe6130407700a80f20f0a056014cbd62f6404f03aa342790404b492967a0128746480404b012814a00a927620981fd012c02a03c8c1a10784162ff8cfa15b403f00b841e8ba402f01e802a307804e2fe810200b889630580523098892012803e4c2953e8a782f60718cfa66f8fd201d404f2248102428802a00b804a06f80f201381023058bfa34b81e626389da10082ca478825a33e846e2c1407700a80f200b8bfa174851a019846d013c0ca034802a03c80ca01d81022e395b200b8c1e014804a00f91b64bd914249e801a005804e0658dda61f931219b924e0c4881e6fc87ea1a18dbd034db0e04040cb0f7810231c83fa01d81022e395b2032888e29092f600691b5032cbfa00a8c1633e80f200b846e032886e46d8656192927a4c4802e014804a00f881e61f40cb12680f101dc02e01281c101bc5b22f4404f56b804d011cd4a338403701d805a2158b9a00d80da01b80464db406f01d805a006802a00d806e21580da0bc80163b7836e2d780f20658a3a3c0906a42280d2032813289e40d308682f22b8802a03c8b9a11780d24d640db84a8035034c42a18581ca705403701d805a20988560068876019803636080bd017c05e0e940bf2e682f246180af1d7935900dcb9a01d8016016882621d80661f688562d7801a22084023608ede0bc91860ab823a1d981d64c28036682407700a8b9a01d80d20368876220806607f8e364de8dde08380be02b8401036cb9a20f937a6e7a0f606b95062b78d6e053811654440d320d8b9a03493ee21d806638d816d034d4ba1d7825a53840772e69ace0f9933a01d9b9e54189ca0f793ee20e887683d81ae0198ade35b94e20ad814d02fe0f606b8ade4099a2902bc826220a0f62b7850a09d8155017c1a23db89fd011c3f231b403791e9f8614e865e043a27900ac0360968836011802a034803602b825a019950e521974a1d4805e59140af00d80668b38046034802a00d97ce5d281da1d6948501dd6b24de404700d825a011882a016404700d80668b3803600a8046096806654393ee53c805e1d494b900dc0ae034971202b80d200d80da568403702b80d2548803602f80ee06b80f683d8e5a35b94862b7807605e40ef02f80ae034802a5f387662e8948502fc0ae03480365d280ee02f80f724c802903bc0ae034874e5f340af03b80d202b94e204f944201687fe65a971a03d8e5a5b540f70059566492924e39d881e5c5863e06b8c06092821102bc0ee0fd805a53f81a654a80f602b93ee52a83762068e7654981ae83d8d6e2b7982605340f70fd805a03b832a4fb40ef00a80ee01680360fc8126881820e034937a6b8802903bc0ee00a403703480f65c480f6034964600d80f6034875e521403700d802a03d80d20fc8afa0e3a452042964612a81b903dc3f601680f6041d4ba06d94e103dc02a0fd805a0fc838e06794b900dc0d2011803650597cd036c63200a403701180d200a83f2220a0ce20d8036047404701180d903bc7fe54340db03481a64de40d300a80bb0ff826502bd4c600a40a70dba1da746409f03b9431022ce0a7ba408352280164fc407f4cf801a4f4405f06b84423648d7e59e84fe35185f21248cf233ba12500dc1125c387465d1402b01f802a4e0802a01f808200d402b01f803600a805e46f8ffe034807b8b58101017c05e0368035017c07e37d805e00a8036110867a12b833e1ef8afa0cb814e00689fa2d980fa5d2978e4f392ea4bc83f62ac97720dc963246f8f3e91483de20381062e1a13a3c68f1e3c0a08e32a807a064816618b808a5f58e2a1be90061e688d20588379022d2f64bb8dd654da05a384824e80d8d325ec407f00d80668b3809e00d807e0fb963101fc3f6029809e017802a00d844201991be03d814e01f808a1b68d6e02b93d65699b9252340af2d980662ad816640a9f8e02b8ada04b40af515940687a944d029c036029809f027839200d409f00d80da017802a00d844258c91be0f7880e0fd805a5dc97ce5d295a2372831287a8f1a3c78caa3e880ae0b7809e08140af37284420538b662ad8166027c62e1c68472340405f00d802a46c83f601780ba027829e4e080ad027c05e02e82660fe93ee0fb94aa0fd94fe00d91be2038b2e3c78efa0c0933a607809d02ec05e00d80ba020e12a02040bb548805e0fd933a00d802a53c80ba036d63203391bd02ed4fe11087be0cb950605389ca58c91be0f7880e57694a9017c036019a2ce54994f201780b71d693ed017c0fa01740a70fe9631020d6320298401017c0360198ed500dc02a017803a00d8876020924e04a408301780364e0805e09983ee0fe815a017803a21d880e09983fa02d836e8d380ba0ee8f1a02082ae50b8201020e08e0178036) (ReplayFast.packedGroup 6 0x86802a93d800e02485e6015400f076821a037802a93d812e0fb83fa01782520bb80be071801e008808e045800e08589da28380ee510400f04b805e07680de02f802a0718022045808e33983fa09482ee086a4f60fb800e01a89da03b943a4fe94360a893e5045ccce04540bf0fe802a09482ee05381e6086a4f617480be31a81ca1798022023800e0458ba6304a499027c02a076821a065809e0f640e770986160399c161389aed039c58e736821e6cd409f00a81da1859aee039809d076d39602e80df01794e28aa80dd075c05e22141d327b8d51070c84e68241b306c823104bc05e21d40b304b80b1060c1ee00a412707a8029045c1da00a41130d6804902ac55e6cd401317481c28ca400f003801209082266c1405700381d208980566c1400f08b800d000c1b631a806607e823e02381262d181d60a9a456358800204480aa6c697e606082ad044c0f275640ab00080660a9a456409807237d812607c84ae07e808e079823e01781b614180f2045811275d9d7e08d85de02a9ccd000c1b607c8066079812601c82a6409a456017868607d82aa0d08df612b823e03c81167c39f0a08d80010aac0f27b641f70a9902607e808e07d9b650a9c07201981e606d95b62c982a62b7812607e808e08f81f2017850683d819e0aa811107dc1d60198c6a2d1812607e808e08f90269159b7a6019af235885566d6818306082a62d341d72c781f603c81d50abdb121559add090c05619c8011075cb1e31a81b601981e6075812607e808e08f81f201781120aa850501cc126019823e07c81fa06d8df236c939a07b8022017803a10581120769f8601c8116090874e4d842430908c4a3bb4243017803a09041170459bd9049c2ae31a8ce606d805e019823e049819e37c8d8291942af07e808e07c850633982a9090c24203642ab1788d4509bcd5609b8d450a9c2a60a7405719c80550a9c03a2c8828621b81ee16b8b721f58d82067429f24d82850a5c03a8dd8285090c74a4d8415b05682410a3c57a056428b36580fe0d7400323e8001090dc1a1a29c3108cc4ea6d0422708c82266bb422f08b8289003dbb6090800d075cd6692641b313b861103dccce3f1405f00e805e0199711017c0ca8ad803601996d6019971a0a7828e0a5836e2d7802a01980f605c87da8988f1a3c0805d03dc06653880f601993960a7828e0db8b5e0c4802a01987da06583a63bf8f027e3906a89883b689c81b207597022ec96ed03dc03603d429f0198016538429701994e10a3c066559428b19c9bb60879c750a0c8d67c18572721427f1f99771014c54a014412f152812d03cc54a3a3402b00a80f1002c54a002427b1528b1909cc54a8ef425f152a44d096c54a86642531528439093c54a28242471528a85073c54a073423f15286e908ec54a22b4213152897d081c54a1df4203152902d07fc54a4c641fb152a4e907dc54a17541f3152921507bc54a09c41eb152a041079c54a81741e31528461077c54a8a341db15291e1072c54a5ca41c715299f5070c54a6ae41bf152a1c106ec54a8e441b715297f906ac54a81541a7152965d067c54a8044163152846d04ec54a11940871de8085042c10a7198552711410b160856a7a340ef03b80c303085821549ae903bc10a160856a03b410b2eb85520d09bc103bc34274f40eb71e856a7a740c36bb856a6d540bf02f80c216085867309cca2859bd9030c0c2166915902fd886132858a75a9f1a2859f29018c0be00a80f2018802a03c80be03b851902fc7a202f813a03a80ef908888103ac7a61e8806600a80f203b80ea042859615f96d61928706719410b00a80f201980ee040810a1c180f5042c10a72d40f701996d503bcbde1a180ee70a9e5e1c180f503bc0ee5b5413b00d81a5041cd8e3668169036d18652140bf00a80f205c80660678b3202f8105034d3ee1d794b902fc7da00e806600a80f205c819e8ad8b3204e81620f980be8a0914a0068ade914a422034956627f8f0241a80da2688d55036e03a2e78abe50c40d31e987ae1e8806600a80f203680d102fc17202f416305c802a03c8066058819d069cb3204e419f146a0561a3413b04e80ba591413b01980ba05c948602e813900bc02e0aa407300b807105ac02e05a419b00b8365064c02e129415300b8151062c02e3bc417f00b8c2905ed7aa02e8e765e841730fc802a03c82820a1888505bc7a21e786a1059c5526cc41631e88881057c02a33e415705586ae06a41577458682742414b019819a3a69cf1050c91a1ad8155014c04e01486b61ac9f32052814274a415b1a086b272441472f6878a1a0868605141572538801052df3219b9d4a00986b267d9d25051dd26050c5566ef413f04c855a15c84b1049c12604c86860579d3d04cc91e7114127230855a15c868671941130498686044412f0198545043c10e1ad86867c4412b049868a7c19cca1559ed1049deda72385567ab41171a19c8d044c8c2751410f760868a758410b15e9ef9040cbde))) (q (q (ReplayFast.packedGroup 6 0x5805600e93520fb8885005d33a4d480164f34057015801200a806a4ce914a1fa80c6921406b19e803a7d993ca0bba4f64ce808a91c405700483b2100803a00aa2ce002a4f600e867a00a88763d7880e094874a4f28a624cc401f002a4f60df4013004801e014c24a04481ae3668a8a010c00a351401f00497de007402301593d5007ce464db401300480fa4f340130069339002c01e00a808a008801e027807601b802a05c83fe01081a200280923188162023802a00480060c680ee50d400b007802a01081a201d8022012886e0028c6201a8152025400b00a807603c800a21b8022012809e01481260609cf233080a22b78081014c02a01b809e01d80f2017801e01081a20ff802201480365e8404301d83fe008809e01b802a01080f28de800e021828602980522159379029c076021886e00880420ff804a31881524de408701b807602780420ff81720248c620578cc2021404301d8172008804a027806e00a800a03c800e010806a03480a306b850a09d818901ac00206b40430ff817200a8092004821200180ee4fb4023007809e01d806e00a8066024802201081720ff806a02880064fb8d5209d81ae06d80ed028c06a01d801e00880420ff8172021d37a90b952602d94f101ac07601b809e007802a01980420ff81a201a802a02197a65d7996a05e406b019809200a8006160856a0e59d3e06d81ad010c08a00a402301b809e0198092318802200a401f00a80a200780233308fc5007c04200a80a20088066058808e009801e00080f2116805e027806e01aa27a19b406b050880200cc68672440238b3802a01b809e0298076010801e12b887602a806a35480320088c7602f80c2023a3fe09d81c602b867a30e8c9a4268faa1dd833e03340bf00a80e202f810a19f80da28f81b603b87763eb905e32988e623e9fe202b40db19f8c361a68d5e1ca909102fc02a0678a3e1a686aa426800e3ea86d203b877501acd520158b9a02a806e027802a029801e12b804227980227f88c7602b8c3a01a40af2e4855271440a70299c5d01ac06a32640ab01b809e00a801e12b804272980062e6805635489e60089fe27258c3a7e6806b426905a39f4023715806a727401f028802a0108fc632b813a008801e06e800a09e809e01d806e02a9c5e7109aea139839212a86061829c36210882a23180be04740ab01b8076027804200a80a204e827a00281ba0198fc632b8026008801e03c851600a80a6181860a210883620a867602a80ae71a9af600188c602fc3fe80640af030810a13187860f240ab70e855270f40a77208552729404f1e38d75010c06e01d809e028809200a800a03c8fc60138182010806636e8ade330809221b80833878dde8ea4043024806636e8ade37d8cc2012886e054802a3028286017803a064850a83d8e1e09d8a9605a80a6051a3da010808270586ae6f1408300a8082717854e70b408339480820f7993a2588d0642f905a39e408310080821d2974e00594f5029c34e0a58149013c0a200a807601b809e0248fc63308066012886e0548c0a03c8286017803a013815a01486b238087aa00d98426119c2e8088e522dc8d825f440a33168c622fd809e01d806e00a8092013803a019805e0a186b605680521ac84f2215865e7059bbe0b980a5022c08a1fb9511027c0a200a80760fe8cce3f18c5a3179636318803a21d809e8ed8115028ccce01b802a02880aa01785ae0a187a63f18c6213c90f63bb815902accce00a8ee600a8cce07a887620d802a01b800631186aa003820a1ed80f20a440a3333815e0288cce13c815d028c07601b8c5a318802a02a828621d884617680a102ae2aa00a805e1e984c20a3a2b602885e23548276029c50a06c9359028c4fe293935901dc8860a7802901bc02a01ba4f609a8076221406f00a807601b80a2330888607f8d51025c17a5e9406f00aa4f605c824601d81ce06380ba00280f201b8886142887600183e620380aa8b384aa04684c650694ba0d0914a029954901bccce01b817e0258c5a02740ab02a85760599b3501dc0668c3802a017828693d817206a80761e985ae0f04077019802a93d817206a824e0a180f28c3805e02f807645f866e2208256682802a93d80f20a1805e019817206aa30e02f917e220825600280ae13c816902bc02a0a180f2093806693d8172017a30e02f807619b885600e80ae03640bf00a80f20a1a4f6019817206aa30e01781263168cc633081d2320a49a2c980be1f5886e05540bf00a80f293d8c5a0a1800a1e788820958169027c222459800d022c7ee048405709983fe00aa4f600e803201583fe00aa4f60228c6231690f5022c05603d802900cc08a00c858238280e9022c08a38385563829ebd00cc032382806b1549c79015c03a21d83fe00aa4f608a85d100cce0a715400f075812e037802a076821a01783fa0fba4f60038f5e0248ce68b585e600c806a01589e614280e602794ad00cc11600880328098135015c12e01781da) (ReplayFast.packedGroup 5 0x78016015806600481de2fd809a05d800e006823a06f8206070866d006c01200680ca1e78881007c066004801e16d817206a401f00480020698bf60808066003805e00c829a7cc9fae22082e689e401300a80ca004800e0074013008801201981a9008c00a017816e220801200e80520f9a4f5004c012003c03e0028062000804e008800e019804a01780ca1e987a21eb804601b82ee280824a28b8ade366a452066406306b8021013c04e1e880c9014c062100404f220a42293d4023032805e01987a61eb87b20088db201c8a02013806e1f28a2e2d3853a09b404f0088072018a4f5008c04e019802a1e987a20178882014802209c8d4635585ee01a8076178a44501dc03a4489f46100406b09d85e2141405300685a1013c7a601783c211e807900fc642032402793d8029006c0668c3a421003c00e019801a2be805206b83220a280ca00a87a6007c172007401b05c81ae0148066003a3da00999ee19a87a600a8206004c00a0df400f05c80ca01f8afa91481ae01480662d6882a00384aa035831e0d78106262400f032882a2d6806606b805200a81e201f82ba43c8afa914804a004831e0d7800e3638d9a2ce853e05f40130328b5a01f90f2004806606b805200a81e201d805d004c82a01981ae014802a07882ba2bea452012800e3638d9a0b382da05a803e2ce400f00a805e019873a096801200394ba185842a01a9b35004c14e00a805e00e801a00483620658efe0139f8e551964a89895e101fc0ca01981ae01480fe017808200a807793d800a01b4013004807d014c1ae01d8afa0178066083a0f62a98dd20e7802a000805273c8b320df868e081868619b9d6501dc0ca01d80830d3893501dc1ae14281b600a406b1319e09015c06a0434017000805e0088056005403304a813e00c868a162828101ac06a1568919015c7a602c404701787ca1e98045008c10e008858a01a4017000805e005805501bc06e1e24023008880101bc06e6868bde1628686626406f15f8682040406b24b86b61a19edd015c2821ad88c274f403304a84b2156891204c40231ad8031005c002017801600888c215686b67324023000801601788d61ad9bc1005c05e155858a19e9ed21ad9d460978bf67b398d61a29eae7cc829a448a27605c8eed003d33e391801600380224db40170049325003c01600380560fb81d5015c00e00593964d49fce4ce93ca0ac8aba0db802a02290c2508a32d003c0164ce800e09893cd005c056)) (q (ReplayFast.packedGroup 2 0xc006000a2a9001c002001801a00494fd006c002001802a1f987de538952246c803653c8016061937a06b8da2364951e00690663c589a200b8d52062950634789b2545401b54a8dce38a880e43e8e5633f8041005c00221d401300a805a09f400f1748003002802a0048002003805e) (ReplayFast.packedGroup 1 0x202e8016009800a08a800d)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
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
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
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
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2474:=zu 47 1 [45,43,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3218:=zu 62 0 [63,58,30] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3405:=zb 8 2 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  intro h16 h28 h62 h64 h78 h87 h88 h92 h96 h102 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29794 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 35 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z825 u78 78),(zp true [11,14,59] [] 0 0 (by decide)),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1550,(zp false [3,24] [40] 1 0 (by decide)),Z1550,Z1550⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u116 116),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z166,(zb 62 1 (by decide)),Z166,Z166⟩,⟨(R (R Z1038 u88 88) u116 116),(R (R (zp true [13,35,37] [] 0 0 (by decide)) u78 78) u102 102),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1858,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z1858,Z1858⟩,⟨(R (R Z2810 u23 23) u56 56),(zp false [6,29,53] [] 0 0 (by decide)),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z335,(R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u126 126),Z335,Z335⟩,⟨(R (R u87 Z1195 87) u88 88),(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [20,54] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u64 (R u28 Z3065 28) 64),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),(R u64 (R u28 Z3065 28) 64),(R u64 (R u28 Z3065 28) 64)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1360,(zp true [25,38,62] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk45.1.2.2.2.1,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3452,(R (R (zp false [23,51,57] [] 0 0 (by decide)) u88 88) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 42 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z920,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z920,Z920⟩,⟨(R u96 (R u87 Z1606 87) 96),(zp false [5,17] [40] 1 0 (by decide)),(R u96 (R u87 Z1606 87) 96),(R u96 (R u87 Z1606 87) 96)⟩,⟨bk49.1.2.2.2.1,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z191,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),Z191,Z191⟩,⟨Z1088,(zp true [14,19,41] [] 0 0 (by decide)),Z1088,Z1088⟩,⟨Z1944,(zp false [17,18] [40] 1 0 (by decide)),Z1944,Z1944⟩,⟨(R (R u120 (R Z2887 u116 116) 120) u128 128),(zp false [9,20,24] [] 0 0 (by decide)),(R (R u120 (R Z2887 u116 116) 120) u128 128),(R (R u120 (R Z2887 u116 116) 120) u128 128)⟩⟩,⟨⟨Z372,(zp true [25,59] [32] 0 1 (by decide)),Z372,Z372⟩,⟨Z1276,(zp true [19,41,62] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨Z2205,(zp false [24,30] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨(R Z3153 u126 126),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u28 Z579 28),(zp true [7,14,19] [] 0 0 (by decide)),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1412,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1412,Z1412⟩,⟨bk109.1.2.1.2.1,(R (zp false [3,17,51] [] 0 0 (by decide)) u116 116),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 48 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z960,(zp true [11,47,59] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128),(zp false [5,53] [46] 0 1 (by decide)),(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1676 u88 88) u92 92) 96) u128 128)⟩,⟨bk49.2.1.1.1.1,(R (zp false [5,23,54] [] 0 0 (by decide)) u88 88),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1109,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1109,Z1109⟩,⟨Z2021,(zp false [17,53] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨Z2970,(zp false [9,53,57] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨(R Z403 u88 88),(zp true [28,35] [32] 0 1 (by decide)),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u28 Z1309 28),(R (zp true [21,28,37] [] 0 0 (by decide)) u102 102),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨bk107.1.2.2.2.1.1,(zp false [29,54] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3317,(R (zp false [18,29,51] [] 0 0 (by decide)) u116 116),Z3317,Z3317⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,21,26] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1468,(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1468,Z1468⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,29,51] [] 0 0 (by decide)) u116 116),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 23 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(m.conC 3 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z996,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z996,Z996⟩,⟨Z1781,(zp false [6,54] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨bk113.2.2.1.2.1,(zp false [5,33,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(zp true [14,25] [16] 1 0 (by decide)),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1141,(zp true [19,25,38] [] 0 0 (by decide)),Z1141,Z1141⟩,⟨Z2062,(zp false [18,54] [40] 1 0 (by decide)),Z2062,Z2062⟩,⟨Z2999,(R (R (zp false [15,20,51] [] 0 0 (by decide)) u16 16) u116 116),Z2999,Z2999⟩⟩,⟨⟨Z480,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),Z480,Z480⟩,⟨Z1326,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1326,Z1326⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [51,54] [46] 0 1 (by decide)) u116 116),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3373,(zp false [20,29,53] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [7,37,62] [] 0 0 (by decide)) u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1513,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1513,Z1513⟩,⟨bk49.1.1.1.1.2.2,(zp false [5,9,20] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 29 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 37 3 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,19,35] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1584,(zp false [3,30] [46] 0 1 (by decide)),Z1584,Z1584⟩,⟨bk113.1.2.1.1.1,(zp false [5,17,20] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z175,(zb 63 2 (by decide)),Z175,Z175⟩,⟨(R Z1063 u23 23),(R (R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u102 102) u126 126),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z1884 u116 116),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R Z1884 u116 116),(R Z1884 u116 116)⟩,⟨(R u120 Z2816 120),(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u87 Z346 87),(zp true [21,59] [32] 0 0 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2155,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z2155,Z2155⟩,⟨(R (R (R Z3100 u92 92) u116 116) u128 128),(R (zp false [17,18,51] [] 0 0 (by decide)) u116 116),(R (R (R Z3100 u92 92) u116 116) u128 128),(R (R (R Z3100 u92 92) u116 116) u128 128)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u28 Z1369 28),(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨bk45.1.2.1.2.1,(zp false [3,9,20] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3458,(zp false [24,53,57] [] 0 0 (by decide)),Z3458,Z3458⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 44 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z924,(zp true [11,28,59] [] 0 0 (by decide)),Z924,Z924⟩,⟨Z1610,(zp false [5,20] [46] 0 1 (by decide)),Z1610,Z1610⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,20,33] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [11,25] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1097,(zp true [14,21,28] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1962,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),Z1962,Z1962⟩,⟨(R (R u120 (R (R Z2891 u88 88) u116 116) 120) u128 128),(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),(R (R u120 (R (R Z2891 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨Z380,(zp true [25,62] [32] 0 1 (by decide)),Z380,Z380⟩,⟨Z1283,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1283,Z1283⟩,⟨bk43.2.1.1.1.1,(R (zp false [24,51] [46] 0 1 (by decide)) u116 116),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u64 Z3220 64),(zp false [17,29,53] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u28 Z1421 28),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨Z2329,(R (zp false [3,18,51] [] 0 0 (by decide)) u116 116),Z2329,Z2329⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 51 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u87 Z969 87),(zp true [11,59,62] [] 0 0 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [6,18] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R Z2626 u116 116),(zp false [5,24,57] [] 0 0 (by decide)),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z258,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z258,Z258⟩,⟨Z1113,(R (R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1113,Z1113⟩,⟨Z2044,(zp false [17,57] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨Z2976,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),Z2976,Z2976⟩⟩,⟨⟨Z429,(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),Z429,Z429⟩,⟨Z1313,(zp true [21,35,38] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨bk107.2.1.1.1.2.2,(zp false [30,53] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3321,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [7,25,37] [] 0 0 (by decide)) u102 102),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1489,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1489,Z1489⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,30,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 57 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u28 Z1000 28),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨bk43.1.1.2.2.1.1,(zp false [9,20] [46] 0 1 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.2.2.2.1.1,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(zp true [14,35] [32] 0 1 (by decide)),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R Z1145 u88 88),(zp true [19,26,28] [] 0 0 (by decide)),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u120 Z2081 120),(zp false [20,24] [40] 1 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨bk107.2.2.2.2.1.1,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z495,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z495,Z495⟩,⟨Z1341,(zp true [25,26,47] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨bk43.2.2.1.1.1,(zp false [53,57] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3392,(zp false [20,53,57] [] 0 0 (by decide)),Z3392,Z3392⟩⟩,⟨⟨Z774,(zp true [7,47,62] [] 0 0 (by decide)),Z774,Z774⟩,⟨Z1517,(zp true [47,59,62] [] 0 0 (by decide)),Z1517,Z1517⟩,⟨bk49.1.1.1.1.1,(zp false [5,9,30] [] 0 0 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,(zb 29 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 38 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,21,38] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R (R Z1594 u23 23) u32 32),(R (zp false [3,51] [40] 1 0 (by decide)) u116 116),(R (R Z1594 u23 23) u32 32),(R (R Z1594 u23 23) u32 32)⟩,⟨bk113.1.2.1.1.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z182,(zp true [7,14] [32] 0 1 (by decide)),Z182,Z182⟩,⟨(R Z1068 u23 23),(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1890,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),Z1890,Z1890⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z356,(zp true [25,28] [32] 0 1 (by decide)),Z356,Z356⟩,⟨(R (R Z1224 u23 23) u56 56),(R (R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2178,(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),Z2178,Z2178⟩,⟨(R (R (R Z3104 u92 92) u116 116) u128 128),(zp false [17,20,30] [] 0 0 (by decide)),(R (R (R Z3104 u92 92) u116 116) u128 128),(R (R (R Z3104 u92 92) u116 116) u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [7,11,35] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1398,(zp true [26,28,59] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk109.2.1.1.1.1,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3464,(R (zp false [29,51,53] [] 0 0 (by decide)) u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(m.conC 4 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z931,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z931,Z931⟩,⟨(R u87 Z1615 87),(zp false [5,29] [40] 1 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,20,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1101,(zp true [14,25,38] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1996,(zp false [17,29] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨bk113.2.2.2.2.1.1,(zp false [9,24,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z386,(zp true [26,41] [32] 0 1 (by decide)),Z386,Z386⟩,⟨Z1293,(zp true [21,25,38] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨bk43.2.1.1.1.2.2,(zp false [24,57] [40] 1 0 (by decide)),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,⟨(R Z3258 u128 128),(R (zp false [17,51,57] [] 0 0 (by decide)) u116 116),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z616 u92 92),(R (zp true [7,19,37] [] 0 0 (by decide)) u102 102),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u28 Z1428 28),(R (zp true [28,37,62] [] 0 0 (by decide)) u102 102),(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨bk45.2.1.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 51 5 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u87 Z980 87),(R (R (zp true [13,14,37] [] 0 0 (by decide)) u78 78) u102 102),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1746,(zp false [6,24] [40] 1 0 (by decide)),Z1746,Z1746⟩,⟨Z2652,(zp false [5,29,53] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z267,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z267,Z267⟩,⟨Z1127,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1127,Z1127⟩,⟨Z2049,(zp false [18,24] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨Z2988,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z2988,Z2988⟩⟩,⟨⟨Z460,(zp true [35,41] [16] 1 0 (by decide)),Z460,Z460⟩,⟨(R u28 Z1318 28),(R (R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [33,51] [40] 1 0 (by decide)) u116 116),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3326,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R Z694 u16 16),(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1494,(R (R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1494,Z1494⟩,⟨Z2474,(zp false [3,39,54] [] 0 0 (by decide)),Z2474,Z2474⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 57 5 (by decide)),Z141,Z141⟩,⟨Z1005,(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1005,Z1005⟩,⟨Z1833,(zp false [9,30] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨Z2731,(zp false [6,18,29] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z307,(zp true [14,59] [16] 1 0 (by decide)),Z307,Z307⟩,⟨(R u87 Z1187 87),(zp true [19,26,47] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u120 Z2085 120),(zp false [20,33] [40] 1 0 (by decide)),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z505,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),Z505,Z505⟩,⟨Z1351,(zp true [25,28,38] [] 0 0 (by decide)),Z1351,Z1351⟩,⟨bk107.2.1.2.1.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3405,(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z3405,Z3405⟩⟩,⟨⟨Z810,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z810,Z810⟩,⟨Z1525,(zp false [3,9] [40] 1 0 (by decide)),Z1525,Z1525⟩,⟨bk49.1.1.2.2.2.1,(zp false [5,9,57] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,(zb 33 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 41 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z905,(zp true [11,25,35] [] 0 0 (by decide)),Z905,Z905⟩,⟨(R u96 Z1602 96),(zp false [3,57] [40] 1 0 (by decide)),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨bk49.1.2.1.2.2.2,(zp false [5,17,57] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z187,(zp true [7,35] [32] 0 1 (by decide)),Z187,Z187⟩,⟨Z1076,(zp true [14,19,26] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1913,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),Z1913,Z1913⟩,⟨Z2827,(zp false [9,17,29] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z363,(zp true [25,41] [32] 0 1 (by decide)),Z363,Z363⟩,⟨Z1255,(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1255,Z1255⟩,⟨Z2201,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),Z2201,Z2201⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R Z1408 u92 92),(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk109.2.1.1.1.2,(zp false [3,17,20] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 47 3 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z936,(zp true [11,38,62] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R u96 (R (R Z1672 u88 88) u92 92) 96),(zp false [5,30] [40] 1 0 (by decide)),(R u96 (R (R Z1672 u88 88) u92 92) 96),(R u96 (R (R Z1672 u88 88) u92 92) 96)⟩,⟨Z2575,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),Z2575,Z2575⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1105,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1105,Z1105⟩,⟨Z2008,(zp false [17,39] [40] 1 0 (by decide)),Z2008,Z2008⟩,⟨Z2949,(zp false [9,33,39] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨Z394,(zp true [26,59] [32] 0 0 (by decide)),Z394,Z394⟩,⟨Z1305,(zp true [21,26,41] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [29,51] [40] 1 0 (by decide)) u116 116),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3263,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),Z3263,Z3263⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,19,59] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R (R u28 Z1435 28) u32 32),(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u28 Z1435 28) u32 32),(R (R u28 Z1435 28) u32 32)⟩,⟨(R (R (R Z2381 u78 78) u102 102) u126 126),(R (R (zp false [3,23,51] [] 0 0 (by decide)) u88 88) u116 116),(R (R (R Z2381 u78 78) u102 102) u126 126),(R (R (R Z2381 u78 78) u102 102) u126 126)⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 53 4 (by decide)),Z88,Z88⟩,⟨Z990,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨Z1772,(zp false [6,39] [46] 0 1 (by decide)),Z1772,Z1772⟩,⟨bk49.2.2.1.1.2.2,(zp false [5,30,39] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z273,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),Z273,Z273⟩,⟨Z1131,(zp true [19,21,41] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨Z2054,(R (zp false [18,51] [40] 1 0 (by decide)) u116 116),Z2054,Z2054⟩,⟨(R Z2995 u126 126),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z472,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),Z472,Z472⟩,⟨(R u28 Z1322 28),(zp true [21,41,47] [] 0 0 (by decide)),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨bk43.2.1.2.1.2.1,(zp false [39,57] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3353,(zp false [20,24,57] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨Z724,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z724,Z724⟩,⟨Z1501,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1501,Z1501⟩,⟨Z2483,(zp false [5,6,29] [] 0 0 (by decide)),Z2483,Z2483⟩,(zb 28 0 (by decide))⟩⟩,⟨⟨⟨Z161,(m.conC 1 (by decide)),Z161,Z161⟩,⟨(R u28 Z1009 28),(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1849,(R (zp false [9,51] [46] 0 1 (by decide)) u116 116),Z1849,Z1849⟩,⟨(R u120 Z2764 120),(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u87 Z329 87),(zp true [19,26] [32] 0 1 (by decide)),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1191 87),(zp true [19,28,38] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u120 Z2095 120),(R (zp false [20,51] [40] 1 0 (by decide)) u116 116),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z509,(R (R (zp true [47,61] [32] 0 0 (by decide)) u62 62) u126 126),Z509,Z509⟩,⟨(R Z1355 u92 92),(R (zp true [25,37,41] [] 0 0 (by decide)) u102 102),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk107.2.1.1.2.2.2,(zp false [3,5,24] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3432,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u96 Z820 96),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R u96 Z820 96),(R u96 Z820 96)⟩,⟨(R (R Z1541 u32 32) u62 62),(zp false [3,18] [40] 1 0 (by decide)),(R (R Z1541 u32 32) u62 62),(R (R Z1541 u32 32) u62 62)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 36 5 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u96 Z1556 96),(zp false [3,24] [46] 0 1 (by decide)),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z167,(zb 62 4 (by decide)),Z167,Z167⟩,⟨(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,⟨Z1859,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1859,Z1859⟩,⟨(R (R Z2811 u23 23) u56 56),(zp false [6,29,54] [] 0 0 (by decide)),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z336 87),(R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u87 Z1196 87) u88 88),(zp true [19,35,38] [] 0 0 (by decide)),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [20,57] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u28 Z3067 28),(zp false [17,18,20] [] 0 0 (by decide)),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [59,61] [32] 0 0 (by decide)) u62 62) u126 126),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u28 Z1361 28),(zp true [25,41,59] [] 0 0 (by decide)),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3454,(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 42 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z921,(zp true [11,26,35] [] 0 0 (by decide)),Z921,Z921⟩,⟨(R u96 (R u87 Z1607 87) 96),(zp false [5,17] [46] 0 1 (by decide)),(R u96 (R u87 Z1607 87) 96),(R u96 (R u87 Z1607 87) 96)⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,20,24] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z192,(zp true [7,62] [32] 0 1 (by decide)),Z192,Z192⟩,⟨Z1093,(zp true [14,19,47] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1950,(zp false [17,18] [46] 0 1 (by decide)),Z1950,Z1950⟩,⟨(R (R u120 (R (R Z2888 u88 88) u116 116) 120) u128 128),(zp false [9,20,53] [] 0 0 (by decide)),(R (R u120 (R (R Z2888 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2888 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z375 u16 16),(R (R (zp true [25,61] [16] 0 0 (by decide)) u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1278,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1278,Z1278⟩,⟨Z2206,(zp false [24,33] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨Z3211,(zp false [17,24,53] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R Z587 u16 16),(zp true [7,14,21] [] 0 0 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u28 Z1415 28),(zp true [26,47,59] [] 0 0 (by decide)),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨bk109.1.2.1.1.2,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 48 2 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R Z962 u23 23),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128),(zp false [5,54] [46] 0 1 (by decide)),(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1677 u88 88) u92 92) 96) u128 128)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1110,(zp true [14,35,59] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z2025,(zp false [17,53] [46] 0 1 (by decide)),Z2025,Z2025⟩,⟨(R Z2971 u62 62),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R Z404 u88 88),(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u28 Z1310 28),(zp true [21,28,38] [] 0 0 (by decide)),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨bk107.1.2.2.1.2.1,(zp false [29,57] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3318,(zp false [18,29,53] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,21,28] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1471,(zp true [35,38,62] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,29,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 23 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 54 5 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u28 Z997 28),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R Z1782 u102 102),(zp false [9,17] [40] 1 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [5,51,57] [] 0 0 (by decide)) u116 116),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z296 u102 102),(zp true [14,25] [32] 0 1 (by decide)),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1142 u88 88),(zp true [19,25,47] [] 0 0 (by decide)),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2064,(zp false [18,57] [40] 1 0 (by decide)),Z2064,Z2064⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z483,(R (R (R (zp true [37,61] [16] 1 0 (by decide)) u62 62) u102 102) u126 126),Z483,Z483⟩,⟨Z1338,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1338,Z1338⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [51,57] [40] 1 0 (by decide)) u116 116),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3375,(zp false [20,29,54] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨Z750,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z750,Z750⟩,⟨Z1514,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1514,Z1514⟩,⟨bk49.1.1.1.2.1,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 29 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 38 0 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,19,47] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1585,(zp false [3,33] [40] 1 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z178,(zb 63 3 (by decide)),Z178,Z178⟩,⟨(R Z1064 u23 23),(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1885,(R (R (zp false [15,23] [40] 0 0 (by decide)) u16 16) u88 88),Z1885,Z1885⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z348,(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),Z348,Z348⟩,⟨Z1213,(R (zp true [19,37,38] [] 0 0 (by decide)) u102 102),Z1213,Z1213⟩,⟨Z2175,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),Z2175,Z2175⟩,⟨(R (R Z3101 u92 92) u128 128),(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,11,14] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1371,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1371,Z1371⟩,⟨(R u45 Z2312 45),(zp false [3,9,39] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3460,(R (zp false [29,33,51] [] 0 0 (by decide)) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 44 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z926,Z926⟩,⟨Z1611,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),Z1611,Z1611⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [5,20,51] [] 0 0 (by decide)) u116 116),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zp true [11,26] [32] 0 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1098,(zp true [14,21,35] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1964,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z1964,Z1964⟩,⟨(R (R u120 (R (R Z2892 u88 88) u116 116) 120) u128 128),(R (R (zp false [9,23,51] [] 0 0 (by decide)) u88 88) u116 116),(R (R u120 (R (R Z2892 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u116 116) 120) u128 128)⟩⟩,⟨⟨Z381,(zp true [26,28] [32] 0 1 (by decide)),Z381,Z381⟩,⟨Z1284,(zp true [21,25,26] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨bk43.1.2.2.2.1.1,(zp false [24,53] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3237,(zp false [17,29,54] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z613,(zp true [7,19,25] [] 0 0 (by decide)),Z613,Z613⟩,⟨(R u28 Z1422 28),(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 51 2 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z970,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z970,Z970⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [6,20] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R Z2649 u56 56),(zp false [5,29,33] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z261,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z261,Z261⟩,⟨Z1114,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),Z1114,Z1114⟩,⟨Z2046,(zp false [18,20] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨Z2982,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),Z2982,Z2982⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1315,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1315,Z1315⟩,⟨bk107.2.1.1.2.1.1,(zp false [30,53] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3322,(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),Z3322,Z3322⟩⟩,⟨⟨Z688,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z688,Z688⟩,⟨Z1490,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1490,Z1490⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,33,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 24 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 57 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1002,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨bk43.1.1.2.2.2.2,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z300,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),Z300,Z300⟩,⟨(R Z1147 u88 88),(R (zp true [19,26,37] [] 0 0 (by decide)) u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2082,(zp false [20,24] [46] 0 1 (by decide)),Z2082,Z2082⟩,⟨bk107.2.2.2.2.1.2,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z499,(R (R (zp true [41,61] [16] 0 0 (by decide)) u62 62) u126 126),Z499,Z499⟩,⟨Z1342,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1342,Z1342⟩,⟨bk107.2.1.2.1.2.2,(zp false [54,57] [40] 1 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3393,(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),Z3393,Z3393⟩⟩,⟨⟨Z775,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z775,Z775⟩,⟨Z1518,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1518,Z1518⟩,⟨bk49.1.1.2.1.2.1,(zp false [5,9,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 30 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 38 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z883,(zp true [11,21,41] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R u96 Z1599 96),(R (zp false [3,51] [46] 0 1 (by decide)) u116 116),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨bk113.1.1.1.1.1,(R (zp false [5,17,51] [] 0 0 (by decide)) u116 116),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z184,(zp true [7,19] [16] 0 0 (by decide)),Z184,Z184⟩,⟨(R u87 Z1070 87),(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨bk45.1.1.2.2.1,(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 Z2821 120),(zp false [9,17,20] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z357,(zp true [25,35] [32] 0 1 (by decide)),Z357,Z357⟩,⟨(R (R (R Z1226 u23 23) u32 32) u56 56),(R (zp true [19,37,62] [] 0 0 (by decide)) u102 102),(R (R (R Z1226 u23 23) u32 32) u56 56),(R (R (R Z1226 u23 23) u32 32) u56 56)⟩,⟨Z2195,(R (zp false [23,39] [46] 0 1 (by decide)) u88 88),Z2195,Z2195⟩,⟨Z3105,(zp false [17,20,53] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1399,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1399,Z1399⟩,⟨bk109.1.2.2.1.2,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3465,(R (zp false [29,51,54] [] 0 0 (by decide)) u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 47 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z932,(R (R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z932,Z932⟩,⟨(R u87 Z1616 87),(zp false [5,29] [46] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [11,41] [32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1102,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1102,Z1102⟩,⟨Z1997,(zp false [17,30] [40] 1 0 (by decide)),Z1997,Z1997⟩,⟨bk113.2.2.2.1.2.1,(zp false [9,24,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z388,(zp true [26,47] [16] 1 0 (by decide)),Z388,Z388⟩,⟨Z1301,(zp true [21,25,41] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨bk43.1.2.1.2.2.1,(zp false [29,30] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R Z3260 u128 128),(zp false [17,53,57] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z617 u92 92),(zp true [7,19,38] [] 0 0 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u28 Z1429 28),(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [3,23,24] [] 0 0 (by decide)) u88 88),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 53 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z982,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z982,Z982⟩,⟨Z1754,(zp false [6,29] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨(R Z2653 u56 56),(zp false [5,29,54] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z268,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z268,Z268⟩,⟨Z1128,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1128,Z1128⟩,⟨Z2050,(zp false [18,29] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨Z2992,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z466,(zp true [35,41] [32] 0 1 (by decide)),Z466,Z466⟩,⟨(R u28 Z1319 28),(R (zp true [21,37,62] [] 0 0 (by decide)) u102 102),(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨bk107.2.1.1.2.1.2,(zp false [33,54] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3327,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R Z695 u16 16),(zp true [7,26,62] [] 0 0 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1497,(R (R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1497,Z1497⟩,⟨Z2476,(zp false [3,39,57] [] 0 0 (by decide)),Z2476,Z2476⟩,(zb 27 0 (by decide))⟩⟩,⟨⟨⟨Z158,(m.conC 2 (by decide)),Z158,Z158⟩,⟨(R u28 Z1006 28),(R (R (zp true [13,26,37] [] 0 0 (by decide)) u78 78) u102 102),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1837,(zp false [9,33] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨Z2734,(zp false [6,18,30] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z309,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),Z309,Z309⟩,⟨(R u87 Z1188 87),(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u120 Z2092 120),(zp false [20,33] [46] 0 1 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨bk107.2.2.1.2.2.2,(R (R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88) u116 116),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z506 u78 78),(zp true [47,59] [16] 1 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1352,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1352,Z1352⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,5,17] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3412,(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u96 Z811 96),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1527,(zp false [3,9] [46] 0 1 (by decide)),Z1527,Z1527⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,(zb 33 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 41 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z906,(R (zp true [11,25,37] [] 0 0 (by decide)) u102 102),Z906,Z906⟩,⟨(R u96 (R u87 Z1603 87) 96),(zp false [5,6] [46] 0 1 (by decide)),(R u96 (R u87 Z1603 87) 96),(R u96 (R u87 Z1603 87) 96)⟩,⟨bk49.1.2.2.1.1,(zp false [5,18,20] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z188,(R (zp true [7,37] [32] 0 1 (by decide)) u102 102),Z188,Z188⟩,⟨Z1077,(zp true [14,19,28] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp false [15,51] [40] 1 0 (by decide)) u16 16) u116 116),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u87 Z2828 87),(zp false [9,17,53] [] 0 0 (by decide)),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z365,(zp true [25,47] [16] 1 0 (by decide)),Z365,Z365⟩,⟨Z1260,(zp true [19,38,62] [] 0 0 (by decide)),Z1260,Z1260⟩,⟨Z2202,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),Z2202,Z2202⟩,⟨bk109.2.2.2.2.1,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1409 u92 92),(R (R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(m.conC 10 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z957 u23 23),(zp true [11,41,47] [] 0 0 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128),(zp false [5,30] [46] 0 1 (by decide)),(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128),(R (R u96 (R (R Z1673 u88 88) u92 92) 96) u128 128)⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (zp true [11,61] [32] 0 0 (by decide)) u62 62) u126 126),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1106,(zp true [14,26,62] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z2017,(zp false [17,39] [46] 0 1 (by decide)),Z2017,Z2017⟩,⟨Z2960,(zp false [9,33,53] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨Z397,(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),Z397,Z397⟩,⟨Z1306,(zp true [21,26,59] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [29,51] [46] 0 1 (by decide)) u116 116),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u64 Z3270 64),(R (R (zp false [18,23,51] [] 0 0 (by decide)) u88 88) u116 116),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R u28 Z1439 28) u32 32),(R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u28 Z1439 28) u32 32),(R (R u28 Z1439 28) u32 32)⟩,⟨Z2382,(zp false [3,24,39] [] 0 0 (by decide)),Z2382,Z2382⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 53 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u28 Z991 28),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R Z1778 u102 102),(R (zp false [6,51] [46] 0 1 (by decide)) u116 116),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨bk49.2.1.2.2.2.2,(zp false [5,30,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z276,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),Z276,Z276⟩,⟨Z1138,(zp true [19,21,59] [] 0 0 (by decide)),Z1138,Z1138⟩,⟨Z2056,(R (zp false [18,51] [46] 0 1 (by decide)) u116 116),Z2056,Z2056⟩,⟨Z2996,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z2996,Z2996⟩⟩,⟨⟨Z475,(zp true [35,62] [16] 1 0 (by decide)),Z475,Z475⟩,⟨(R u28 Z1323 28),(zp true [21,41,59] [] 0 0 (by decide)),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [51,53] [40] 1 0 (by decide)) u116 116),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3357,(zp false [20,29,33] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨(R Z746 u16 16),(zp true [7,35,62] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1503,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1503,Z1503⟩,⟨(R Z2484 u128 128),(zp false [5,6,39] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 28 1 (by decide))⟩⟩,⟨⟨⟨Z162,(m.conC 7 (by decide)),Z162,Z162⟩,⟨Z1018,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨Z1850,(zp false [9,53] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨(R u120 Z2773 120),(zp false [6,29,33] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z330,(zp true [19,28] [32] 0 1 (by decide)),Z330,Z330⟩,⟨(R u87 Z1192 87),(zp true [19,28,47] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2097 u102 102),(R (zp false [20,51] [46] 0 1 (by decide)) u116 116),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z3052,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),Z3052,Z3052⟩⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1356 u92 92),(R (zp true [25,37,59] [] 0 0 (by decide)) u102 102),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,5,29] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3433,(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),Z3433,Z3433⟩⟩,⟨⟨Z821,(zp true [11,14,21] [] 0 0 (by decide)),Z821,Z821⟩,⟨(R (R Z1545 u32 32) u62 62),(zp false [3,20] [40] 1 0 (by decide)),(R (R Z1545 u32 32) u62 62),(R (R Z1545 u32 32) u62 62)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 37 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,14,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1570 u78 78) u126 126),(zp false [3,29] [40] 1 0 (by decide)),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z172,(zb 62 5 (by decide)),Z172,Z172⟩,⟨(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,⟨Z1862,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),Z1862,Z1862⟩,⟨(R (R Z2812 u23 23) u56 56),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z340 87),(zp true [19,62] [32] 0 1 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u87 Z1197 87) u88 88),(zp true [19,35,41] [] 0 0 (by decide)),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [20,57] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u64 (R u28 Z3070 28) 64),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),(R u64 (R u28 Z3070 28) 64),(R u64 (R u28 Z3070 28) 64)⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨(R u28 Z1362 28),(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨bk45.1.2.2.1.1,(zp false [3,6,29] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3455,(zp false [24,33,53] [] 0 0 (by decide)),Z3455,Z3455⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 42 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z922,(zp true [11,26,38] [] 0 0 (by decide)),Z922,Z922⟩,⟨(R u96 Z1608 96),(zp false [5,18] [46] 0 1 (by decide)),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,20,29] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z193,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z193,Z193⟩,⟨Z1095,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z1095,Z1095⟩,⟨Z1956,(zp false [17,20] [40] 1 0 (by decide)),Z1956,Z1956⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),(zp false [9,20,57] [] 0 0 (by decide)),(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1279,(zp true [19,47,62] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨bk43.1.2.2.2.2.1,(zp false [24,39] [40] 1 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R u64 Z3213 64),(zp false [17,24,57] [] 0 0 (by decide)),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨Z596,(zp true [7,14,25] [] 0 0 (by decide)),Z596,Z596⟩,⟨(R u28 Z1416 28),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨bk109.2.1.2.1.1,(zp false [3,18,29] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 48 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u87 Z967 87),(zp true [11,47,62] [] 0 0 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [6,17] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,24,29] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z244,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),Z244,Z244⟩,⟨Z1111,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1111,Z1111⟩,⟨Z2038,(zp false [17,54] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨(R Z2972 u62 62),(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R Z405 u88 88),(zp true [28,41] [32] 0 1 (by decide)),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u28 Z1311 28),(zp true [21,28,41] [] 0 0 (by decide)),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [30,51] [40] 1 0 (by decide)) u116 116),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3319,(zp false [18,29,54] [] 0 0 (by decide)),Z3319,Z3319⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [7,21,37] [] 0 0 (by decide)) u102 102),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1477,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1477,Z1477⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,29,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 23 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 9 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u28 Z998 28),(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u102 102),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1784,(zp false [9,18] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨bk113.2.2.1.1.2.1,(zp false [5,53,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(zp true [14,26] [16] 1 0 (by decide)),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R Z1143 u88 88),(zp true [19,25,59] [] 0 0 (by decide)),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2067,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z2067,Z2067⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z484,(R (R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u102 102) u126 126),Z484,Z484⟩,⟨Z1339,(R (zp true [25,26,37] [] 0 0 (by decide)) u102 102),Z1339,Z1339⟩,⟨bk43.2.1.1.2.2.2,(zp false [53,54] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3378,(zp false [20,29,57] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨Z772,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z772,Z772⟩,⟨Z1515,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1515,Z1515⟩,⟨bk49.1.1.1.2.2.1,(zp false [5,9,24] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 29 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 38 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1588,(zp false [3,39] [40] 1 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,17,24] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z179,(zp true [7,11] [32] 0 1 (by decide)),Z179,Z179⟩,⟨(R Z1065 u23 23),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z1887 u116 116),(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u88 88),(R Z1887 u116 116),(R Z1887 u116 116)⟩,⟨(R u120 Z2818 120),(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z353,(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),Z353,Z353⟩,⟨(R (R Z1222 u23 23) u32 32),(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,⟨Z2176,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),Z2176,Z2176⟩,⟨(R (R Z3102 u92 92) u116 116),(zp false [17,20,24] [] 0 0 (by decide)),(R (R Z3102 u92 92) u116 116),(R (R Z3102 u92 92) u116 116)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,11,21] [] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1386,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1386,Z1386⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,9,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3462,(zp false [29,33,53] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z35,(zb 44 4 (by decide)),Z35,Z35⟩,⟨Z927,(zp true [11,35,38] [] 0 0 (by decide)),Z927,Z927⟩,⟨(R u87 Z1612 87),(zp false [5,24] [46] 0 1 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zp true [11,28] [32] 0 1 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1099,(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),Z1099,Z1099⟩,⟨Z1965,(zp false [17,24] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨Z2893,(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z383,(zp true [26,35] [32] 0 1 (by decide)),Z383,Z383⟩,⟨Z1290,(zp true [21,25,28] [] 0 0 (by decide)),Z1290,Z1290⟩,⟨bk43.1.2.2.1.2.1,(zp false [24,53] [46] 0 1 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3248,(zp false [17,29,57] [] 0 0 (by decide)),Z3248,Z3248⟩⟩,⟨⟨(R Z614 u92 92),(zp true [7,19,26] [] 0 0 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u28 Z1423 28),(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨bk45.2.2.1.1.1,(zp false [3,20,24] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 51 3 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z971,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z971,Z971⟩,⟨Z1731,(zp false [6,20] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨(R Z2650 u56 56),(zp false [5,29,39] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z262,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Z262,Z262⟩,⟨Z1115,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1115,Z1115⟩,⟨Z2047,(zp false [18,20] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨Z2986,(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u116 116),Z2986,Z2986⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1316,(R (zp true [21,37,41] [] 0 0 (by decide)) u102 102),Z1316,Z1316⟩,⟨bk107.2.1.1.1.2.1,(zp false [30,54] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3324,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R Z692 u16 16),(zp true [7,26,28] [] 0 0 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1492,(R (R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1492,Z1492⟩,⟨Z2435,(R (zp false [3,39,51] [] 0 0 (by decide)) u116 116),Z2435,Z2435⟩,(zb 24 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 57 3 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u28 Z1003 28),(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨bk107.1.1.2.1.2.2,(zp false [9,24] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z302,(zp true [14,41] [32] 0 1 (by decide)),Z302,Z302⟩,⟨(R u87 Z1185 87),(zp true [19,26,38] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u120 Z2083 120),(zp false [20,29] [40] 1 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨bk107.2.2.2.1.2.2,(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z500,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),Z500,Z500⟩,⟨Z1343,(zp true [25,26,62] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,5,6] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3395,(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),Z3395,Z3395⟩⟩,⟨⟨Z776,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z776,Z776⟩,⟨Z1519,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1519,Z1519⟩,⟨bk49.1.1.2.1.2.2,(zp false [5,9,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 41 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z894,(zp true [11,21,47] [] 0 0 (by decide)),Z894,Z894⟩,⟨(R u96 (R u87 Z1600 87) 96),(zp false [3,53] [40] 1 0 (by decide)),(R u96 (R u87 Z1600 87) 96),(R u96 (R u87 Z1600 87) 96)⟩,⟨(R u113 Z2521 113),(zp false [5,17,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z185,(zp true [7,26] [32] 0 1 (by decide)),Z185,Z185⟩,⟨(R u87 Z1071 87),(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨bk45.1.1.2.2.2.1,(R (zp false [15,30] [40] 0 0 (by decide)) u16 16),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R u120 (R u87 Z2822 87) 120),(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z359,(R (zp true [25,37] [32] 0 1 (by decide)) u102 102),Z359,Z359⟩,⟨(R (R Z1227 u32 32) u56 56),(zp true [19,38,47] [] 0 0 (by decide)),(R (R Z1227 u32 32) u56 56),(R (R Z1227 u32 32) u56 56)⟩,⟨Z2198,(R (R (zp false [23,51] [46] 0 1 (by decide)) u88 88) u116 116),Z2198,Z2198⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,20,57] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,11,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1400,(zp true [26,28,62] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk109.2.1.1.2.1,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3467,(zp false [29,53,57] [] 0 0 (by decide)),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 47 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z933,(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),Z933,Z933⟩,⟨(R u87 Z1618 87),(zp false [5,29] [46] 0 1 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [11,47] [32] 0 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1103,(zp true [14,25,62] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z2000,(zp false [17,30] [46] 0 1 (by decide)),Z2000,Z2000⟩,⟨Z2942,(zp false [9,29,53] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z390,(zp true [26,47] [32] 0 1 (by decide)),Z390,Z390⟩,⟨Z1302,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1302,Z1302⟩,⟨bk43.2.1.1.2.1.2,(zp false [29,33] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R Z3261 u128 128),(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z618,(zp true [7,19,41] [] 0 0 (by decide)),Z618,Z618⟩,⟨(R u28 Z1433 28),(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨bk45.2.1.2.1.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,(zb 20 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 53 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z986,(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z986,Z986⟩,⟨Z1755,(zp false [6,30] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨(R Z2654 u56 56),(zp false [5,29,57] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z270,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),Z270,Z270⟩,⟨Z1129,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1129,Z1129⟩,⟨Z2051,(zp false [18,30] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨(R Z2993 u126 126),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z470,(zp true [35,47] [32] 0 1 (by decide)),Z470,Z470⟩,⟨(R u28 Z1320 28),(zp true [21,38,41] [] 0 0 (by decide)),(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨(R u107 Z2241 107),(zp false [33,57] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3328,(zp false [20,24,29] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨Z696,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z696,Z696⟩,⟨Z1498,(R (R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1498,Z1498⟩,⟨Z2479,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z2479,Z2479⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨Z159,(m.conC 8 (by decide)),Z159,Z159⟩,⟨(R u28 Z1007 28),(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1838,(zp false [9,39] [40] 1 0 (by decide)),Z1838,Z1838⟩,⟨(R (R Z2756 u56 56) u62 62),(zp false [6,20,29] [] 0 0 (by decide)),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z318,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),Z318,Z318⟩,⟨(R u87 Z1189 87),(zp true [19,26,62] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2093,(zp false [20,39] [40] 1 0 (by decide)),Z2093,Z2093⟩,⟨bk107.2.2.2.2.2.2,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [47,61] [16] 0 0 (by decide)) u62 62) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1353,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1353,Z1353⟩,⟨bk107.2.1.2.2.2.2,(zp false [3,5,20] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3415,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u88 88) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z812,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u78 78) u102 102),Z812,Z812⟩,⟨Z1536,(zp false [3,17] [40] 1 0 (by decide)),Z1536,Z1536⟩,⟨(R u49 Z2505 49),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 33 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 41 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z907,(zp true [11,25,38] [] 0 0 (by decide)),Z907,Z907⟩,⟨(R u96 Z1604 96),(zp false [5,9] [46] 0 1 (by decide)),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z189,(zp true [7,47] [32] 0 1 (by decide)),Z189,Z189⟩,⟨(R u87 Z1082 87),(R (zp true [14,19,37] [] 0 0 (by decide)) u102 102),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u87 Z2833 87),(zp false [9,17,57] [] 0 0 (by decide)),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z366,(zp true [25,47] [32] 0 1 (by decide)),Z366,Z366⟩,⟨Z1266,(zp true [19,41,59] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨Z2203,(zp false [24,29] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨bk109.2.2.1.2.2.1,(R (R (zp false [17,23,51] [] 0 0 (by decide)) u88 88) u116 116),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z559,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z559,Z559⟩,⟨(R Z1410 u92 92),(R (zp true [26,37,62] [] 0 0 (by decide)) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk109.1.2.2.1.1,(zp false [3,17,29] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 47 5 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z958 u23 23),(zp true [11,41,59] [] 0 0 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R (R u96 (R Z1674 u92 92) 96) u128 128),(zp false [5,39] [46] 0 1 (by decide)),(R (R u96 (R Z1674 u92 92) 96) u128 128),(R (R u96 (R Z1674 u92 92) 96) u128 128)⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u88 88) u116 116),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1107,(zp true [14,28,41] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z2018,(R (zp false [17,51] [40] 1 0 (by decide)) u116 116),Z2018,Z2018⟩,⟨Z2962,(zp false [9,33,57] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R Z400 u88 88),(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1307,(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1307,Z1307⟩,⟨bk107.1.2.2.2.1.2,(zp false [29,53] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64),(zp false [18,29,33] [] 0 0 (by decide)),(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3286 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(zp true [7,19,62] [] 0 0 (by decide)),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1466,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1466,Z1466⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,24,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 54 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u28 Z994 28),(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R Z1779 u102 102),(zp false [6,53] [40] 1 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨bk49.2.2.1.2.1,(zp false [5,30,57] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z285,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z285,Z285⟩,⟨Z1139,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1139,Z1139⟩,⟨Z2058,(zp false [18,53] [40] 1 0 (by decide)),Z2058,Z2058⟩,⟨(R Z2997 u126 126),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z477,(zp true [35,62] [32] 0 1 (by decide)),Z477,Z477⟩,⟨Z1324,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1324,Z1324⟩,⟨bk43.2.1.2.1.1,(R (zp false [51,53] [46] 0 1 (by decide)) u116 116),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3359,(zp false [20,29,39] [] 0 0 (by decide)),Z3359,Z3359⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [7,37,59] [] 0 0 (by decide)) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1509,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1509,Z1509⟩,⟨(R Z2485 u128 128),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(zb 28 2 (by decide))⟩⟩,⟨⟨⟨Z164,(zb 62 0 (by decide)),Z164,Z164⟩,⟨(R (R Z1036 u88 88) u92 92),(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1853,(zp false [9,54] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨(R (R Z2785 u102 102) u126 126),(zp false [6,29,39] [] 0 0 (by decide)),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u87 Z332 87),(zp true [19,35] [32] 0 1 (by decide)),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1193 87),(R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [20,53] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u28 Z3061 28),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u116 116),(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨(R Z511 u78 78),(zp true [47,62] [32] 0 1 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1357 u92 92),(R (R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk107.2.2.1.1.1,(zp false [3,5,30] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3434,(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u96 Z822 96),(zp true [11,14,25] [] 0 0 (by decide)),(R u96 Z822 96),(R u96 Z822 96)⟩,⟨(R u96 Z1546 96),(zp false [3,20] [46] 0 1 (by decide)),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 37 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,19,25] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1572,(zp false [3,30] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.1.2.1.1,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z173,(zb 63 0 (by decide)),Z173,Z173⟩,⟨Z1042,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),Z1042,Z1042⟩,⟨Z1876,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1876,Z1876⟩,⟨(R u120 Z2815 120),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u87 Z343 87),(zp true [21,47] [32] 0 1 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R u87 Z1198 87) u88 88),(zp true [19,35,47] [] 0 0 (by decide)),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R (R Z3099 u116 116) u128 128),(zp false [17,18,29] [] 0 0 (by decide)),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R u28 Z1365 28),(zp true [25,47,59] [] 0 0 (by decide)),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨bk45.1.2.1.2.2.2,(zp false [3,6,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3456,(R (zp false [24,51,53] [] 0 0 (by decide)) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 44 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z923,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z923,Z923⟩,⟨(R u87 Z1609 87),(zp false [5,20] [40] 1 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,20,30] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z194,(zp true [11,14] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1096,(zp true [14,21,26] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1959,(zp false [17,20] [46] 0 1 (by decide)),Z1959,Z1959⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z379 u16 16),(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1281,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1281,Z1281⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [24,51] [40] 1 0 (by decide)) u116 116),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u64 Z3218 64),(R (zp false [17,29,51] [] 0 0 (by decide)) u116 116),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z602,(zp true [7,14,35] [] 0 0 (by decide)),Z602,Z602⟩,⟨(R u28 Z1417 28),(zp true [26,47,62] [] 0 0 (by decide)),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u109 Z2328 109),(zp false [3,18,39] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 51 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u87 Z968 87),(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [6,17] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,24,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z247,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z247,Z247⟩,⟨Z1112,(zp true [14,35,62] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z2043,(zp false [17,54] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨Z2975,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z2975,Z2975⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [28,47] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1312,(R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1312,Z1312⟩,⟨bk107.1.2.2.1.1,(R (zp false [30,51] [46] 0 1 (by decide)) u116 116),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3320,(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),Z3320,Z3320⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1483,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1483,Z1483⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,30,33] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 57 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z999,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨bk43.1.1.2.1.2.2,(zp false [9,20] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.2.1.1.1,(zp false [6,9,53] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zp true [14,26] [32] 0 1 (by decide)),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1144 u88 88),(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2080,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Z2080,Z2080⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z489,(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),Z489,Z489⟩,⟨Z1340,(zp true [25,26,38] [] 0 0 (by decide)),Z1340,Z1340⟩,⟨bk43.2.1.1.2.2.1,(zp false [53,54] [46] 0 1 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3388,(R (zp false [20,51,53] [] 0 0 (by decide)) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z773,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z773,Z773⟩,⟨Z1516,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1516,Z1516⟩,⟨bk49.1.1.1.1.2.1,(zp false [5,9,29] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,(zb 29 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 38 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,21,26] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1591,(zp false [3,39] [46] 0 1 (by decide)),Z1591,Z1591⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,17,29] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z180,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z180,Z180⟩,⟨Z1067,(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1067,Z1067⟩,⟨(R Z1888 u116 116),(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),(R Z1888 u116 116),(R Z1888 u116 116)⟩,⟨(R u120 Z2819 120),(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z354,(zp true [25,26] [32] 0 1 (by decide)),Z354,Z354⟩,⟨(R (R (R Z1223 u23 23) u32 32) u56 56),(R (zp true [19,37,59] [] 0 0 (by decide)) u102 102),(R (R (R Z1223 u23 23) u32 32) u56 56),(R (R (R Z1223 u23 23) u32 32) u56 56)⟩,⟨Z2177,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),Z2177,Z2177⟩,⟨(R (R (R Z3103 u92 92) u116 116) u128 128),(zp false [17,20,29] [] 0 0 (by decide)),(R (R (R Z3103 u92 92) u116 116) u128 128),(R (R (R Z3103 u92 92) u116 116) u128 128)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [7,11,28] [] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1397,(zp true [26,28,47] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3463,(zp false [29,33,54] [] 0 0 (by decide)),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 44 5 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z930,(zp true [11,35,41] [] 0 0 (by decide)),Z930,Z930⟩,⟨Z1614,(zp false [5,29] [40] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.1.2.2.2.1,(zp false [5,20,54] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [11,35] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1100,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1100,Z1100⟩,⟨Z1967,(zp false [17,29] [40] 1 0 (by decide)),Z1967,Z1967⟩,⟨bk49.2.2.2.1.1,(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z384,(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),Z384,Z384⟩,⟨Z1292,(R (zp true [21,25,37] [] 0 0 (by decide)) u102 102),Z1292,Z1292⟩,⟨bk43.1.2.2.1.1,(zp false [24,54] [40] 1 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨Z3250,(zp false [17,30,53] [] 0 0 (by decide)),Z3250,Z3250⟩⟩,⟨⟨(R Z615 u92 92),(zp true [7,19,28] [] 0 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u28 Z1427 28),(R (R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨bk45.2.1.2.2.2.2,(zp false [3,20,29] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 51 4 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u87 Z979 87),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1742,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),Z1742,Z1742⟩,⟨(R Z2651 u56 56),(R (zp false [5,29,51] [] 0 0 (by decide)) u116 116),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z263,(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),Z263,Z263⟩,⟨Z1126,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1126,Z1126⟩,⟨Z2048,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z2048,Z2048⟩,⟨Z2987,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z2987,Z2987⟩⟩,⟨⟨Z459,(zp true [35,38] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1317,(R (zp true [21,37,59] [] 0 0 (by decide)) u102 102),Z1317,Z1317⟩,⟨bk107.1.2.1.2.2.2,(zp false [33,39] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3325,(R (R (zp false [20,23,51] [] 0 0 (by decide)) u88 88) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R Z693 u16 16),(zp true [7,26,35] [] 0 0 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1493,(R (R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1493,Z1493⟩,⟨(R Z2457 u16 16),(zp false [3,39,53] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 57 4 (by decide)),Z139,Z139⟩,⟨(R u28 Z1004 28),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨bk107.1.1.2.2.1.2,(zp false [9,29] [40] 1 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.2.2.1,(zp false [6,17,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z305,(zp true [14,47] [32] 0 1 (by decide)),Z305,Z305⟩,⟨(R u87 Z1186 87),(zp true [19,26,41] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2084,(zp false [20,30] [40] 1 0 (by decide)),Z2084,Z2084⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z501,(R (R (zp true [41,61] [32] 0 0 (by decide)) u62 62) u126 126),Z501,Z501⟩,⟨Z1350,(R (zp true [25,28,37] [] 0 0 (by decide)) u102 102),Z1350,Z1350⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,5,9] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3399,(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u96 Z809 96),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R u96 Z809 96),(R u96 Z809 96)⟩,⟨Z1524,(zp false [3,5] [46] 0 1 (by decide)),Z1524,Z1524⟩,⟨bk49.1.1.2.2.2.2,(zp false [5,9,54] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 41 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z904,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z904,Z904⟩,⟨(R u96 Z1601 96),(zp false [3,53] [46] 0 1 (by decide)),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2522,(zp false [5,17,54] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z186,(zp true [7,28] [32] 0 1 (by decide)),Z186,Z186⟩,⟨(R u87 Z1072 87),(zp true [14,19,25] [] 0 0 (by decide)),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨bk45.1.2.1.1.2.1,(R (zp false [15,39] [40] 0 0 (by decide)) u16 16),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R u120 (R u87 Z2823 87) 120),(zp false [9,17,24] [] 0 0 (by decide)),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z360,(zp true [25,38] [16] 1 0 (by decide)),Z360,Z360⟩,⟨Z1254,(zp true [19,38,59] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2200,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),Z2200,Z2200⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1407 u92 92),(zp true [26,35,38] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 47 2 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z934,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z934,Z934⟩,⟨(R u96 Z1654 96),(zp false [5,30] [40] 0 0 (by decide)),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (zp true [11,61] [16] 0 0 (by decide)) u62 62) u126 126),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1104,(zp true [14,26,38] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z2002,(zp false [17,33] [40] 1 0 (by decide)),Z2002,Z2002⟩,⟨Z2946,(zp false [9,29,57] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z392,(zp true [26,59] [16] 1 0 (by decide)),Z392,Z392⟩,⟨Z1304,(zp true [21,26,28] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨(R u43 Z2225 43),(zp false [29,39] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3262 u128 128),(zp false [18,20,29] [] 0 0 (by decide)),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,19,47] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R (R u28 Z1434 28) u32 32),(zp true [28,47,59] [] 0 0 (by decide)),(R (R u28 Z1434 28) u32 32),(R (R u28 Z1434 28) u32 32)⟩,⟨bk109.2.2.1.1.1,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 53 2 (by decide)),Z87,Z87⟩,⟨Z989,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z989,Z989⟩,⟨Z1756,(zp false [6,30] [46] 0 1 (by decide)),Z1756,Z1756⟩,⟨Z2681,(zp false [5,30,33] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z272,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),Z272,Z272⟩,⟨Z1130,(zp true [19,21,28] [] 0 0 (by decide)),Z1130,Z1130⟩,⟨Z2053,(zp false [18,33] [40] 1 0 (by decide)),Z2053,Z2053⟩,⟨(R Z2994 u126 126),(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z471,(R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u126 126),Z471,Z471⟩,⟨(R u28 Z1321 28),(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [39,51] [40] 1 0 (by decide)) u116 116),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3351,(zp false [20,24,53] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨(R Z697 u16 16),(zp true [7,28,62] [] 0 0 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1500,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1500,Z1500⟩,⟨(R Z2482 u128 128),(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 27 5 (by decide))⟩⟩,⟨⟨⟨Z160,(m.conC 0 (by decide)),Z160,Z160⟩,⟨Z1008,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨Z1841,(R (zp false [9,51] [40] 1 0 (by decide)) u116 116),Z1841,Z1841⟩,⟨(R Z2757 u56 56),(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z323 u23 23),(zp true [14,62] [32] 0 1 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1190 87),(R (zp true [19,28,37] [] 0 0 (by decide)) u102 102),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u120 Z2094 120),(zp false [20,39] [46] 0 1 (by decide)),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1354 u92 92),(zp true [25,35,62] [] 0 0 (by decide)),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3417,(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u96 Z813 96),(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨(R Z1540 u32 32),(zp false [3,17] [46] 0 1 (by decide)),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 33 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 42 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z908,(zp true [11,25,47] [] 0 0 (by decide)),Z908,Z908⟩,⟨(R u96 Z1605 96),(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨bk49.1.2.1.2.1,(zp false [5,18,29] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z190,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),Z190,Z190⟩,⟨(R u87 Z1083 87),(zp true [14,19,38] [] 0 0 (by decide)),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1939 u102 102),(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u120 Z2869 120),(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z369,(zp true [25,59] [16] 1 0 (by decide)),Z369,Z369⟩,⟨Z1275,(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1275,Z1275⟩,⟨Z2204,(zp false [24,30] [40] 0 0 (by decide)),Z2204,Z2204⟩,⟨bk109.2.2.1.2.1,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z565,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z565,Z565⟩,⟨(R Z1411 u92 92),(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 48 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z959 u23 23),(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R u96 (R Z1675 u88 88) 96) u128 128),(R (zp false [5,51] [46] 0 1 (by decide)) u116 116),(R (R u96 (R Z1675 u88 88) 96) u128 128),(R (R u96 (R Z1675 u88 88) 96) u128 128)⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [11,62] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1108,(zp true [14,28,59] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z2020,(R (zp false [17,51] [46] 0 1 (by decide)) u116 116),Z2020,Z2020⟩,⟨(R Z2968 u62 62),(R (zp false [9,51,53] [] 0 0 (by decide)) u116 116),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R Z402 u88 88),(zp true [26,62] [32] 0 1 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u28 Z1308 28),(zp true [21,26,62] [] 0 0 (by decide)),(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨bk107.2.1.1.1.1,(zp false [29,53] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),(zp false [18,29,39] [] 0 0 (by decide)),(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64),(R u64 (R (R (R Z3290 u32 32) u56 56) u62 62) 64)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,21,25] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1467,(R (R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),Z1467,Z1467⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,29,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 54 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z995,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨(R Z1780 u102 102),(zp false [6,54] [40] 1 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨bk49.2.1.2.2.1,(zp false [5,33,39] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R Z294 u78 78),(zp true [14,19] [16] 0 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1140,(R (zp true [19,25,37] [] 0 0 (by decide)) u102 102),Z1140,Z1140⟩,⟨Z2060,(zp false [18,53] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨(R Z2998 u126 126),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z478,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z478,Z478⟩,⟨Z1325,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1325,Z1325⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [51,54] [40] 1 0 (by decide)) u116 116),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3372,(R (zp false [20,29,51] [] 0 0 (by decide)) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u102 102) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1510,(zp true [41,47,59] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨(R Z2486 u128 128),(zp false [5,9,17] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(zb 28 4 (by decide))⟩⟩,⟨⟨⟨Z165,(m.conC 6 (by decide)),Z165,Z165⟩,⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,⟨Z1856,(zp false [9,57] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨Z2787,(R (zp false [6,29,51] [] 0 0 (by decide)) u116 116),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z334 87),(zp true [19,47] [32] 0 1 (by decide)),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1194 87),(zp true [19,28,62] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [20,53] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R u64 Z3063 64),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z512,(R (R (zp true [59,61] [16] 0 0 (by decide)) u62 62) u126 126),Z512,Z512⟩,⟨(R Z1359 u92 92),(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk45.1.2.2.2.2.1,(zp false [3,5,39] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3451,(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u96 Z823 96),(zp true [11,14,35] [] 0 0 (by decide)),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R u96 Z1547 96),(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 35 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
