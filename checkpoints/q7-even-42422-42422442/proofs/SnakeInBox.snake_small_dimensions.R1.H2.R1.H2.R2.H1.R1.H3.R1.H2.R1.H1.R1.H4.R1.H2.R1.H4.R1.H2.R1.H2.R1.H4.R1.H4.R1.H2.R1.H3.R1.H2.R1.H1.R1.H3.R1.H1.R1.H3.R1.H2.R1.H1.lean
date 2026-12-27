import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s38599 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3211559) (lf 882793497827508244) (lf 90119)) (node (lf 26940786663461) (lf 92369177608216) (lf 8707746005082144538672) (lf 26940786663461)) (node (lf 106115691405495) (lf 864793387331960878) (lf 106115691405495) (lf 106115691405495)) (node (lf 1925351) (lf 134154579509304) (lf 1925351) (lf 1925351))) (node (node (lf 756688309476966532) (lf 3391829) (lf 1098968479770247204) (lf 756688309476966532)) (node (lf 59926672416781) (lf 5100634140) (lf 9003074061943710777406) (lf 59926672416781)) (node (lf 119311039013061) (lf 8855392020763685584954) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108474212521) (lf 792708304966385672) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10403094675) (lf 100066497314844) (lf 6567806592340562624548) (lf 10403094675)) (node (lf 102816619585683) (lf 86866519228446) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510223433) (lf 136353267253326) (lf 6510223433) (lf 6510223433)) (node (lf 7584194641) (lf 1098966279404814348) (lf 7584194641) (lf 7584194641))) (node (node (lf 837756402512576650) (lf 1008908582051905594) (lf 9003074048749571244070) (lf 837756402512576650)) (node (lf 35737953443865) (lf 864783492532666408) (lf 35737953443865) (lf 35737953443865)) (node (lf 14564368585) (lf 129757338665068) (lf 14564368585) (lf 14564368585)) (node (lf 2056435) (lf 8781505939988143390732) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1597587) (lf 3227955) (lf 6936723450620822208532) (lf 1597587)) (node (lf 31339370061833) (lf 10200924184) (lf 1098976173398360114) (lf 31339370061833)) (node (lf 11806208975238779568176) (lf 622638) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 630578718380752904) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476885643) (lf 3539297) (lf 1062942981286101034) (lf 11476885643)) (node (lf 61027123601455) (lf 837769590141796380) (lf 61027123601455) (lf 61027123601455)) (node (lf 15772278987) (lf 1080969471202000960) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 7674692286165279014920) (lf 16846266603) (lf 16846266603))) (node (node (lf 954846693886673028) (lf 878301993499017246) (lf 9002803831672416895012) (lf 954846693886673028)) (node (lf 7852154901) (lf 100066161770526) (lf 7852154901) (lf 7852154901)) (node (lf 1745107) (lf 950340894631034892) (lf 1745107) (lf 1745107)) (node (lf 132506789224625) (lf 6936723446222775697420) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 105014166282383) (lf 13423370312) (lf 9002812842170206535722) (lf 105014166282383)) (node (lf 94905178124558541550600218) (lf 116559507521576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608356753915930) (lf 1044957720103157796) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1126034063100707004) (lf 792721504877281294) (lf 1126034063100707004) (lf 1126034063100707004)))) (node (node (node (lf 11074117765) (lf 3244351) (lf 801722101290909716) (lf 11074117765)) (node (lf 8560081976655523119240) (lf 7822320290746845429784) (lf 1062952873400696888) (lf 8560081976655523119240)) (node (lf 97926681079912863791333380) (lf 9150422830154240180278) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449944167) (lf 7674512142180183867400) (lf 7449944167) (lf 7449944167))) (node (node (lf 5301723147) (lf 3260783) (lf 1098976176351641650) (lf 5301723147)) (node (lf 35737416622125) (lf 954868679756480540) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644900102929465414) (lf 136352327729216) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177963) (lf 6272532573176966791180) (lf 16175177963) (lf 16175177963))) (node (node (lf 12282159239) (lf 1080971124227833896) (lf 7674692301558441803812) (lf 12282159239)) (node (lf 31339772796967) (lf 109961766567966) (lf 31339772796967) (lf 31339772796967)) (node (lf 974937) (lf 950373879980359692) (lf 974937) (lf 974937)) (node (lf 13724918087124272316500) (lf 792710503989641228) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 123158188531870) (lf 15033720928) (lf 8707718980185845383210) (lf 123158188531870)) (node (lf 9224227824150620029098) (lf 900822184887795756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321741) (lf 1004406082405629994) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 8560054940210190172174) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3375433) (lf 9002866873271107174420) (lf 13355835527)) (node (lf 1053944578863022218) (lf 864777994168942620) (lf 9002866895261339729980) (lf 1053944578863022218)) (node (lf 15503843527) (lf 123157516910646) (lf 15503843527) (lf 15503843527)) (node (lf 108807751488355205487820840) (lf 8560027915313891016712) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3288457225) (lf 878294296514854936) (lf 1044942876427747396) (lf 3288457225)) (node (lf 7583703081) (lf 1008922871206674460) (lf 7583703081) (lf 7583703081)) (node (lf 53331750412365) (lf 1008919572671742028) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957436235982) (lf 7674512144379207122956) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 720660063086346376) (lf 116561319460910) (lf 765703199876530214) (lf 720660063086346376)) (node (lf 1107989974220062870) (lf 11274649640) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023623) (lf 122606285127700) (lf 2023623) (lf 2023623)) (node (lf 16577781943) (lf 855760899175546892) (lf 16577781943) (lf 16577781943))) (node (node (lf 1026913085091496068) (lf 1008889885857382424) (lf 846773490995888176) (lf 1026913085091496068)) (node (lf 12953559227) (lf 622636) (lf 12953559227) (lf 12953559227)) (node (lf 123709890896033) (lf 1062965522348212272) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375389) (lf 8781496933888400261134) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 6272631656766815633428) (lf 1138821)) (node (lf 31339370061863) (lf 83567984345112) (lf 9002947953457562779696) (lf 31339370061863)) (node (lf 105565935583414) (lf 954865381221548078) (lf 105565935583414) (lf 105565935583414)) (node (lf 1925315) (lf 1071979319478042684) (lf 1925315) (lf 1925315))) (node (node (lf 900812294652502150) (lf 3539285) (lf 91270202982438) (lf 900812294652502150)) (node (lf 59927477723149) (lf 360476) (lf 8781695128555888640080) (lf 59927477723149)) (node (lf 128106595131529) (lf 9150593969139103825978) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835670185) (lf 8560081958509419560968) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1220629) (lf 107215269134364) (lf 7674611236765148987428) (lf 1220629)) (node (lf 1089971177395601554) (lf 10603560990) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132505178595529) (lf 136353669906516) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584161841) (lf 6567779557548658819084) (lf 7584161841) (lf 7584161841))) (node (node (lf 10478164998020038606868) (lf 105564055633984) (lf 7010555475006696325162) (lf 10478164998020038606868)) (node (lf 94300641436780481776779288) (lf 105564391079976) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 16711950553) (lf 1004399484933111844) (lf 16711950553) (lf 16711950553)) (node (lf 16846250171) (lf 8560226075896518934540) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1409359877) (lf 3522869) (lf 6936741465019331723284) (lf 1409359877)) (node (lf 97318121824421) (lf 100065759117336) (lf 8781496953679609561138) (lf 97318121824421)) (node (lf 106115557105825) (lf 13825065006) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906709733) (lf 8559919828922833928200) (lf 15906709733) (lf 15906709733))) (node (node (lf 5167489035) (lf 3178857) (lf 846773497706807344) (lf 5167489035)) (node (lf 61026049810471) (lf 1116992771199516700) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551710789) (lf 8855365002464456196160) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 7231979435594699227144) (lf 16040943819) (lf 16040943819))) (node (node (lf 1677910035) (lf 107212987531294) (lf 7674647265562168016932) (lf 1677910035)) (node (lf 3825508373) (lf 8855274911780210950174) (lf 3825508373) (lf 3825508373)) (node (lf 1744981) (lf 950349690724188172) (lf 1744981) (lf 1744981)) (node (lf 1085498367919390896) (lf 6494019602851450667020) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 8191075032088930599054) (lf 123158389325900) (lf 936842186350592042) (lf 8191075032088930599054)) (node (lf 103916399648939) (lf 9150666016837537234984) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056413) (lf 1098994318561935396) (lf 2056413) (lf 2056413)) (node (lf 8120967233) (lf 6272631653468280750094) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 8707664924895688933396) (lf 13221798021)) (node (lf 1400875) (lf 1116976278525280280) (lf 1098982770468175928) (lf 1400875)) (node (lf 117111478853765) (lf 9150449851752004452406) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577798375) (lf 792721504474628104) (lf 16577798375) (lf 16577798375))) (node (node (lf 5301985295) (lf 3195253) (lf 114359947362360) (lf 5301985295)) (node (lf 3288719401) (lf 12885426204) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967755) (lf 1117002666804346952) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856700463) (lf 7674485122781442850828) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10330428896601853558792) (lf 102265520603180) (lf 9002857874867945439268) (lf 10330428896601853558792)) (node (lf 93696104730989123407855638) (lf 8265069173412979130398) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038938879508502) (lf 1062972117002059788) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712114389) (lf 7674638245168773726220) (lf 16712114389) (lf 16712114389))) (node (node (lf 352291) (lf 16107462768) (lf 8707908131370195288106) (lf 352291)) (node (lf 9224227823600260169882) (lf 1116994970222805036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241755165) (lf 1044951123436044330) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 7674638246268285353998) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1677795333) (lf 3539273) (lf 9003074038853966594068) (lf 1677795333)) (node (lf 59926672416811) (lf 1080950779503951900) (lf 8781532987974186729532) (lf 59926672416811)) (node (lf 57729796874309) (lf 864793388137316410) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205353373736) (lf 747672308692598792) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5435924489) (lf 878307490654584856) (lf 1071971071261786192) (lf 5435924489)) (node (lf 12886352040) (lf 1080987063388209180) (lf 12886352040) (lf 12886352040)) (node (lf 62127843434569) (lf 14227767372) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211053) (lf 747685508469276684) (lf 7584211053) (lf 7584211053))) (node (node (lf 972865490711117960) (lf 878307492667850806) (lf 7010555472807673069606) (lf 972865490711117960)) (node (lf 8120639543) (lf 92364077383720) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 950356288330924052) (lf 1777753) (lf 1777753)) (node (lf 8121131065) (lf 1062926485121597452) (lf 8121131065) (lf 8121131065))) (node (node (lf 88859811120685952419553314) (lf 711652307095502872) (lf 1062946276330897456) (lf 88859811120685952419553314)) (node (lf 35738356244527) (lf 14227767340) (lf 35738356244527) (lf 35738356244527)) (node (lf 1013431976714698912) (lf 116010422566962) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490077) (lf 8560226076996030562318) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3375405) (lf 6936714443421567451156) (lf 1138823)) (node (lf 57728185999399) (lf 10200907800) (lf 8781713125362212110384) (lf 57728185999399)) (node (lf 105015844192414) (lf 1080969471201902638) (lf 105015844192414) (lf 105015844192414)) (node (lf 1597603) (lf 1071979320820219984) (lf 1597603) (lf 1597603))) (node (node (lf 2885804043) (lf 3539291) (lf 1071947981517602854) (lf 2885804043)) (node (lf 26941189349415) (lf 109955994992668) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443769540) (lf 900825483691229248) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150634525732254580904) (lf 7674647250169005228040) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 46731190542357) (lf 116561319460892) (lf 9002776810074652622884) (lf 46731190542357)) (node (lf 3825623077) (lf 954849988058660894) (lf 3825623077) (lf 3825623077)) (node (lf 123159329751240) (lf 950336496316022792) (lf 123159329751240) (lf 123159329751240)) (node (lf 132507192107217) (lf 7231862344203410636812) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302559) (lf 1080971125838446656) (lf 8707655929791062081578) (lf 1302559)) (node (lf 67624193466427) (lf 9150485872852442087464) (lf 67624193466427) (lf 67624193466427)) (node (lf 16711884953) (lf 122606552809508) (lf 16711884953) (lf 16711884953)) (node (lf 16443613405) (lf 8707908114877520871436) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 4630618117) (lf 3506487) (lf 6567833605142233874452) (lf 4630618117)) (node (lf 128104984289447) (lf 8264979098121896673304) (lf 8707908135768241799218) (lf 128104984289447)) (node (lf 106115489988768) (lf 14227767342) (lf 106115489988768) (lf 106115489988768)) (node (lf 16443613413) (lf 6493893499862860808200) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217805837) (lf 3309929) (lf 1071953479075741744) (lf 42334217805837)) (node (lf 34637770711055) (lf 102259682131996) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132458639373) (lf 8855392024062220468288) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224444023324234301610) (lf 7674728314962298044424) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3691241495) (lf 10940039198) (lf 846766893926121508) (lf 3691241495)) (node (lf 7852236837) (lf 8265006123018195828766) (lf 7852236837) (lf 7852236837)) (node (lf 102762974726248130400632852) (lf 950356287794053132) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 7010528436916257636364) (lf 16577896691) (lf 16577896691))) (node (node (lf 8191210140077751713934) (lf 13826023502) (lf 7010609518202224869418) (lf 8191210140077751713934)) (node (lf 138001394393259) (lf 105557411610668) (lf 138001394393259) (lf 138001394393259)) (node (lf 2056403) (lf 1004407181648838694) (lf 2056403) (lf 2056403)) (node (lf 1729448235124916288) (lf 7674584203072756809742) (lf 1729448235124916288) (lf 1729448235124916288)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 936830091722686484) (lf 2617319431)) (node (lf 90068884532267570048622626) (lf 9150539907251877609496) (lf 1062977062656868408) (lf 90068884532267570048622626)) (node (lf 8412670170696942895236) (lf 1116992771199696950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911047) (lf 1044923083607834632) (lf 16040911047) (lf 16040911047))) (node (node (lf 927828394254614662) (lf 3219847) (lf 936852087324147772) (lf 927828394254614662)) (node (lf 35737416605737) (lf 113254932774940) (lf 35737416605737) (lf 35737416605737)) (node (lf 131405532717199) (lf 8855365006862502707272) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503521126143666798638) (lf 6051198665889813790732) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10330573028832560988168) (lf 116561319460908) (lf 8781587017975575740452) (lf 10330573028832560988168)) (node (lf 135802505322675) (lf 8265096195010743402526) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023641) (lf 1004396184921784334) (lf 2023641) (lf 2023641)) (node (lf 2023543) (lf 9002803818478277361676) (lf 2023543) (lf 2023543))) (node (node (lf 1400995) (lf 16644595832) (lf 801737494453698608) (lf 1400995)) (node (lf 35738222026781) (lf 927851479636181036) (lf 35738222026781) (lf 35738222026781)) (node (lf 794719) (lf 1099000916034355242) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 936826793187803150) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40134926082057) (lf 3457357) (lf 801730904363253796) (lf 40134926082057)) (node (lf 33538124898317) (lf 864783491727163420) (lf 8707908141265799938108) (lf 33538124898317)) (node (lf 99135754527527676485877828) (lf 9150485882748046737466) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835915977) (lf 8560036922513145774088) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1225023080049508360) (lf 1008913529116033048) (lf 1099008062188847212) (lf 1225023080049508360)) (node (lf 131954281685160) (lf 7084306415907579953182) (lf 131954281685160) (lf 131954281685160)) (node (lf 7583965263) (lf 16107044940) (lf 7583965263) (lf 7583965263)) (node (lf 62129856913489) (lf 87970325921804) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1946378251) (lf 1008906383028650038) (lf 1044926379994841126) (lf 1946378251)) (node (lf 66524279136297) (lf 11274666024) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973385241) (lf 1062965520469164052) (lf 5973385241) (lf 5973385241)) (node (lf 136905641238745) (lf 7231970430594467725324) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 127005875314855) (lf 86871619387416) (lf 7231970450385677025328) (lf 127005875314855)) (node (lf 35738356146207) (lf 16107044908) (lf 35738356146207) (lf 35738356146207)) (node (lf 876647) (lf 1062972119552196658) (lf 876647) (lf 876647)) (node (lf 3440927) (lf 738678309751390228) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204363) (lf 3178801) (lf 8781388850795878055956) (lf 1204363)) (node (lf 57727649128485) (lf 927825091356901400) (lf 855781789896474674) (lf 57727649128485)) (node (lf 4362592313) (lf 13422362670) (lf 4362592313) (lf 4362592313)) (node (lf 7852597349) (lf 720652915320127496) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624254603) (lf 3440993) (lf 93469226237994) (lf 13624254603)) (node (lf 34637904994343) (lf 123151745138716) (lf 34637904994343) (lf 34637904994343)) (node (lf 8560262142083443769480) (lf 9150485886046581620800) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 1062924286098341896) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108257235077) (lf 1597468) (lf 7010555471708161441828) (lf 117108257235077)) (node (lf 4094058517) (lf 6863008537417445982238) (lf 4094058517) (lf 4094058517)) (node (lf 131956429430984) (lf 950356287525617672) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507191877809) (lf 8781388846397831544844) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10551960982613777367054) (lf 927851487487967304) (lf 6936777505910978658346) (lf 10551960982613777367054)) (node (lf 34638576115755) (lf 11274911784) (lf 34638576115755) (lf 34638576115755)) (node (lf 778267) (lf 1004407181514620964) (lf 778267) (lf 778267)) (node (lf 137455329968348) (lf 7010429358823966933006) (lf 137455329968348) (lf 137455329968348)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 8560081965106489327636) (lf 10000343173)) (node (lf 128104447385737) (lf 8265006119719660945432) (lf 9003074055346641010738) (lf 128104447385737)) (node (lf 1630403) (lf 1117024657037197358) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 8781289765007005958152) (lf 16443547813) (lf 16443547813))) (node (node (lf 1155210) (lf 3244397) (lf 855781796473192498) (lf 1155210)) (node (lf 91276186993368266130636814) (lf 12482723868) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114947084) (lf 9150593972437638709312) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429734148749317144620) (lf 9002947931467330224136) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10671546515) (lf 900827139132686376) (lf 1062939679261130788) (lf 10671546515)) (node (lf 11363716799950966112276) (lf 7600959365160463040542) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9003002018649834406036) (lf 950362884863918092) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056519836713138) (lf 8707628891700623392780) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 123708011454617) (lf 14227767363) (lf 8707709972986590625834) (lf 123708011454617)) (node (lf 138001528610987) (lf 131948911902764) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056347) (lf 1004400584847409194) (lf 2056347) (lf 2056347)) (node (lf 3195139) (lf 6494019603950962294798) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 8560136008302017871892) (lf 11208302727)) (node (lf 102266058326154) (lf 131951596797976) (lf 7674701321951836094524) (lf 102266058326154)) (node (lf 98531217785703672605851654) (lf 113261912113206) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 6272631650169745866760) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927828394254614662) (lf 3244417) (lf 1098981673909780540) (lf 927828394254614662)) (node (lf 62126769446957) (lf 136347495530524) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092566125265038) (lf 123158724870216) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192058063) (lf 666609714423037964) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 88520954929289) (lf 107214597963822) (lf 8781713118765142343716) (lf 88520954929289)) (node (lf 855784546461073558) (lf 123155906297886) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728663) (lf 1004417075643023374) (lf 1728663) (lf 1728663)) (node (lf 16712130803) (lf 8560090967907697573900) (lf 16712130803) (lf 16712130803))) (node (node (lf 88255274378863047984037892) (lf 864774695634042904) (lf 8560090987698906873904) (lf 88255274378863047984037892)) (node (lf 4362575917) (lf 116553870311468) (lf 4362575917) (lf 4362575917)) (node (lf 1827023) (lf 950362887279837232) (lf 1827023) (lf 1827023)) (node (lf 3408153) (lf 7231970431693979353102) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110512261111943) (lf 3440975) (lf 936838893184614436) (lf 110512261111943)) (node (lf 26941055082509) (lf 1080956277062172700) (lf 9003074060844199149628) (lf 26941055082509)) (node (lf 114912455614661) (lf 7822347331036307374138) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789388489) (lf 6936741458422261956616) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1204243) (lf 107213658325020) (lf 6936723459416915230756) (lf 1204243)) (node (lf 7717969971) (lf 92369580261406) (lf 7717969971) (lf 7717969971)) (node (lf 62128917192781) (lf 8855446074954330406990) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 936836692819181580) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671579275) (lf 878307492936286266) (lf 7674692302657953431590) (lf 10671579275)) (node (lf 8120705081) (lf 100066832859176) (lf 8120705081) (lf 8120705081)) (node (lf 8120901705) (lf 116009886548010) (lf 8120901705) (lf 8120901705)) (node (lf 1121531563521933528) (lf 8781496932788888633356) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1035920284480454790) (lf 7379454317788934766616) (lf 8781496952580097933360) (lf 1035920284480454790)) (node (lf 34638307647519) (lf 954863182198259758) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925349) (lf 122609505796152) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 801728704534691860) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155659) (lf 3227943) (lf 1044923084413141012) (lf 155659)) (node (lf 31338833174565) (lf 83565971079192) (lf 8560226095687728234544) (lf 31338833174565)) (node (lf 106115691405471) (lf 900822184887795758) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990887) (lf 1044957721713770556) (lf 1990887) (lf 1990887))) (node (node (lf 900803497552822404) (lf 3424597) (lf 765703206855852070) (lf 900803497552822404)) (node (lf 33538124849165) (lf 116553870049308) (lf 9003083069142965534782) (lf 33538124849165)) (node (lf 128107132035269) (lf 9150539925943575281722) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803273) (lf 6936768480020026228744) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 12013707411) (lf 107214597963804) (lf 765702100364902436) (lf 12013707411)) (node (lf 133603213631667) (lf 927828389891768350) (lf 133603213631667) (lf 133603213631667)) (node (lf 7583965257) (lf 9150593983432754987092) (lf 7583965257) (lf 7583965257)) (node (lf 7584194609) (lf 6125057699778824273932) (lf 7584194609) (lf 7584194609))) (node (node (lf 33537050976269) (lf 12483584058) (lf 6567833617236861780010) (lf 33537050976269)) (node (lf 66524816023593) (lf 7822284270745919422504) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885013) (lf 950352990869733412) (lf 16711885013) (lf 16711885013)) (node (lf 2056427) (lf 9002866868873060663308) (lf 2056427) (lf 2056427)))) (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 6494019607249497178132) (lf 7158066364012550996100)) (node (lf 57728186064937) (lf 7084369463003828371480) (lf 7010609522600271380530) (lf 57728186064937)) (node (lf 106115691421873) (lf 954876376337989678) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315693605) (lf 6936606350433440595976) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3162467) (lf 1098971778305130538) (lf 13624500363)) (node (lf 61026184060943) (lf 864791188308672540) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893197963) (lf 1116998268757835840) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 8560136001704948105224) (lf 15906726091) (lf 15906726091))) (node (node (lf 116558232961156) (lf 837759151492251678) (lf 801730897383931940) (lf 116558232961156)) (node (lf 4094107685) (lf 7084387480700872769566) (lf 4094107685) (lf 4094107685)) (node (lf 1728707) (lf 1004384090159480844) (lf 1728707) (lf 1728707)) (node (lf 1085498367919587536) (lf 7674593209172499939340) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 105014032031895) (lf 113262784528460) (lf 846770192461004842) (lf 105014032031895)) (node (lf 94905178115550791936065562) (lf 8855446054063609479208) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1827037) (lf 1062965521542905892) (lf 1827037) (lf 1827037)) (node (lf 134156258083004) (lf 846764700405825550) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 13221601413) (lf 3277119) (lf 6936777493816350752788) (lf 13221601413)) (node (lf 1044928033423917192) (lf 109961363914776) (lf 1071960072789655608) (lf 1044928033423917192)) (node (lf 97926681115941660810297348) (lf 102266795671606) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 738678308946083848) (lf 7047274535) (lf 7047274535))) (node (node (lf 3154239495) (lf 3285391) (lf 103364830920760) (lf 3154239495)) (node (lf 3288719405) (lf 1008911876090232860) (lf 3288719405) (lf 3288719405)) (node (lf 100948774286038799349235726) (lf 927851479636213832) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175177957) (lf 6493893502061884063756) (lf 16175177957) (lf 16175177957))) (node (node (lf 6715326495144419672198) (lf 11275624488) (lf 8560136017098110894116) (lf 6715326495144419672198)) (node (lf 34638441930791) (lf 1116979577060163614) (lf 34638441930791) (lf 34638441930791)) (node (lf 729111) (lf 1004417075508805644) (lf 729111) (lf 729111)) (node (lf 16712114419) (lf 6936768482219049484300) (lf 16712114419) (lf 16712114419))) (node (node (lf 123158188531864) (lf 15033983072) (lf 9002866885365735079978) (lf 123158188531864)) (node (lf 9224227824150620029082) (lf 102259682132012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321693) (lf 1004407181917274154) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 9002776797980024717326) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3408201) (lf 8707908119275567382548) (lf 11208417415)) (node (lf 26941055131685) (lf 900806791724777500) (lf 7674728343549600366652) (lf 26941055131685)) (node (lf 13893165191) (lf 131953610063926) (lf 13893165191) (lf 13893165191)) (node (lf 108807456308923179341512744) (lf 8707601867903835865096) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5435940873) (lf 878301993096364056) (lf 1062957274937262148) (lf 5435940873)) (node (lf 7583834161) (lf 1080980466318344220) (lf 7583834161) (lf 7583834161)) (node (lf 62127843434573) (lf 1080977167783411788) (lf 62127843434573) (lf 62127843434573)) (node (lf 131407344877774) (lf 8707529812508821061644) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 972865490711134356) (lf 123156241842222) (lf 6936741474914936373286) (lf 972865490711134356)) (node (lf 4362543159) (lf 819747494782418984) (lf 4362543159) (lf 4362543159)) (node (lf 1630359) (lf 950349691261059092) (lf 1630359) (lf 1630359)) (node (lf 1117028513516142774) (lf 882782497342423052) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 125355399856260) (lf 1080947480969052184) (lf 855780690384846896) (lf 125355399856260)) (node (lf 12886450362) (lf 1117005965339246636) (lf 12886450362) (lf 12886450362)) (node (lf 123709622460577) (lf 1062972119417978928) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391773) (lf 7231979438893234110478) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 6493992585651732906004) (lf 1204357)) (node (lf 26940786663433) (lf 954846689523761176) (lf 8707908134668730171440) (lf 26940786663433)) (node (lf 864796144299327646) (lf 1116994970222805038) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925283) (lf 1062972120357503038) (lf 1925283) (lf 1925283))) (node (node (lf 900812294652502148) (lf 3473751) (lf 846768000148668454) (lf 900812294652502148)) (node (lf 90673421238059478307651596) (lf 100059182383132) (lf 8781713142954398154832) (lf 90673421238059478307651596)) (node (lf 128107668971721) (lf 123157785346106) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150666052579048063176) (lf 8781442887394336833544) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 46730922074131) (lf 109964249595932) (lf 8560054952304818077732) (lf 46730922074131)) (node (lf 1089973376418857106) (lf 837756396002197534) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132506252353743) (lf 131956428636256) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129454063665) (lf 738667308461096972) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10478164998020038606860) (lf 107215269232704) (lf 7231916403891613597738) (lf 10478164998020038606860)) (node (lf 1531963) (lf 900812289551695912) (lf 1531963) (lf 1531963)) (node (lf 15101272217) (lf 950357388916310052) (lf 15101272217) (lf 15101272217)) (node (lf 16846332141) (lf 8707800028486463782924) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 7010528441314304147476) (lf 2483101701)) (node (lf 92919941079177) (lf 7379535382582227583000) (lf 9002857882564526833714) (lf 92919941079177)) (node (lf 106115624304816) (lf 1008922871206674478) (lf 106115624304816) (lf 106115624304816)) (node (lf 16443580645) (lf 8707493781512778776584) (lf 16443580645) (lf 16443580645))) (node (node (lf 3020136461) (lf 3211625) (lf 882802294725836848) (lf 3020136461)) (node (lf 34637770743823) (lf 12214255644) (lf 34637770743823) (lf 34637770743823)) (node (lf 59928820162629) (lf 9150512907644345892928) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 7674701293364533772296) (lf 16040943787) (lf 16040943787))) (node (node (lf 2080579607) (lf 954870333990141982) (lf 8707664933691781955620) (lf 2080579607)) (node (lf 7852204069) (lf 9150422816960100646942) (lf 7852204069) (lf 7852204069)) (node (lf 64327135043605) (lf 1004392886252634124) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367650955440) (lf 6567806579146423091212) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 8191210140627843104918) (lf 1335372) (lf 1044928579018096682) (lf 8191210140627843104918)) (node (lf 103916399648923) (lf 131952670539816) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810587) (lf 950352991003951142) (lf 1810587) (lf 1810587)) (node (lf 7584096321) (lf 6493992582353198022670) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 9002812830075578630164) (lf 7231862348606289805445)) (node (lf 32438747504683) (lf 10201169944) (lf 1062957271447273528) (lf 32438747504683)) (node (lf 1026937276696404162) (lf 105565330604086) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638257863) (lf 87970057486344) (lf 15638257863) (lf 15638257863))) (node (node (lf 43433863667727) (lf 3252619) (lf 127554087092280) (lf 43433863667727)) (node (lf 4362477615) (lf 1080973869248479260) (lf 4362477615) (lf 4362477615)) (node (lf 114912858300559) (lf 13422395464) (lf 114912858300559) (lf 114912858300559)) (node (lf 13503521126143666995278) (lf 8559928838321111941132) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10330573011789929414664) (lf 109962102112300) (lf 8707718976887310499876) (lf 10330573011789929414664)) (node (lf 93696104730989123407757334) (lf 8855364983772758523934) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777875) (lf 1071979316256817164) (lf 1777875) (lf 1777875)) (node (lf 136905641205973) (lf 8560081960708442816524) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 417827) (lf 16107044931) (lf 9003056036550084984874) (lf 417827)) (node (lf 1548349) (lf 12482723884) (lf 1548349) (lf 1548349)) (node (lf 15101305045) (lf 1062965521945559082) (lf 15101305045) (lf 15101305045)) (node (lf 3375377) (lf 6936777490517815869454) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2751668233) (lf 3375437) (lf 747687708834709540) (lf 2751668233)) (node (lf 33538124898341) (lf 10603446300) (lf 8560226102284798001212) (lf 33538124898341)) (node (lf 44535120437257) (lf 7822284280641524072506) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803303) (lf 6936723444023752441864) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5436219405) (lf 900827138058944536) (lf 1062977066146562152) (lf 5436219405)) (node (lf 16107577512) (lf 15033171996) (lf 16107577512) (lf 16107577512)) (node (lf 5436465225) (lf 1080987063388209228) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946257) (lf 765699906978791436) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269787) (lf 900827140072210486) (lf 8560081975002093977638) (lf 1269787)) (node (lf 35737953558569) (lf 954855485616799784) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510288981) (lf 1004399483859370004) (lf 6510288981) (lf 6510288981)) (node (lf 66528306077753) (lf 1071933684510556172) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88859811084653856798556166) (lf 6715326495137909162008) (lf 1071953475719856176) (lf 88859811084653856798556166)) (node (lf 35738356244511) (lf 1080987063388209196) (lf 35738356244511) (lf 35738356244511)) (node (lf 1013431976446263456) (lf 122607492333618) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522845) (lf 8707800029585975410702) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 7010501419716539875348) (lf 1204359)) (node (lf 57727112241161) (lf 819738698689396760) (lf 9003074054247129382960) (lf 57727112241161)) (node (lf 1581121) (lf 12885426222) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 1099005866588143720) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3318163) (lf 1098969579281874982) (lf 9597722763)) (node (lf 34637904994347) (lf 5100650524) (lf 34637904994347) (lf 34637904994347)) (node (lf 7969930299079227113608) (lf 7600959383852160712768) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579047833768) (lf 846751500763332616) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5704458261) (lf 123158389325852) (lf 6567833613938326896676) (lf 5704458261)) (node (lf 3825623061) (lf 1080950779504082974) (lf 3825623061) (lf 3825623061)) (node (lf 131955422773448) (lf 1004379691844468744) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507192107185) (lf 7674584201973245181964) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10551960965571011592206) (lf 12886237248) (lf 8781442906086034505770) (lf 10551960965571011592206)) (node (lf 33539064487979) (lf 109962437656616) (lf 33539064487979) (lf 33539064487979)) (node (lf 761931) (lf 950362886474530852) (lf 761931) (lf 761931)) (node (lf 16443613373) (lf 9003056020057410568204) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 4630683653) (lf 3211577) (lf 792714902036152340) (lf 4630683653)) (node (lf 128104447402121) (lf 9150422813661565763608) (lf 8781695112063214223410) (lf 128104447402121)) (node (lf 565315) (lf 1080987063388209198) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 6936615357632695353352) (lf 15906676933) (lf 15906676933))) (node (node (lf 9463480452) (lf 3342697) (lf 1098975076840013872) (lf 9463480452)) (node (lf 61027123585063) (lf 1008908577555300380) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928551661581) (lf 9150539929242110165056) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 8560226073697495678984) (lf 1941613) (lf 1941613))) (node (node (lf 10671562903) (lf 13087522846) (lf 855774093315080228) (lf 10671562903)) (node (lf 7852236821) (lf 8855301933377975222302) (lf 7852236821) (lf 7852236821)) (node (lf 134704470204565) (lf 1004399483322499084) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 7231889365801174908940) (lf 16443662515) (lf 16443662515))) (node (node (lf 106113677910169) (lf 1008922877850550356) (lf 7231970447087142141994) (lf 106113677910169)) (node (lf 105015911276715) (lf 113254932529196) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728667) (lf 950356289807319082) (lf 1728667) (lf 1728667)) (node (lf 1729448235124916288) (lf 8707601871202370748430) (lf 1729448235124916288) (lf 1729448235124916288)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 1062930883168108564) (lf 2617368583)) (node (lf 90068884478223274941366282) (lf 116558433779736) (lf 1071984262045827128) (lf 90068884478223274941366282)) (node (lf 1026937276495052932) (lf 12214435894) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 1062937482117349384) (lf 16040911015) (lf 16040911015))) (node (node (lf 113259295359110) (lf 3416479) (lf 1044938478381236284) (lf 113259295359110)) (node (lf 3288703017) (lf 116553870311452) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297862) (lf 9150539933640156676168) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13503521126143398363182) (lf 6272559594774731063308) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10330573028832560971784) (lf 1335340) (lf 9002947946860493013028) (lf 10330573028832560971784)) (node (lf 100617327796375) (lf 9150539910550412492830) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777815) (lf 1004399483456716814) (lf 1777815) (lf 1777815)) (node (lf 8121147507) (lf 801717703244398604) (lf 8121147507) (lf 8121147507))) (node (node (lf 1466531) (lf 756688302966538264) (lf 6936777509209513541680) (lf 1466531)) (node (lf 4094124077) (lf 1080973869248479276) (lf 4094124077) (lf 4094124077)) (node (lf 778319) (lf 1004400585250062384) (lf 778319) (lf 778319)) (node (lf 3522833) (lf 1044913185855307790) (lf 3522833) (lf 3522833)))) (node (node (node (lf 79791760605869319544422404) (lf 3490125) (lf 90170691354660) (lf 79791760605869319544422404)) (node (lf 59927477723179) (lf 900812289282998300) (lf 8781695117560772362300) (lf 59927477723179)) (node (lf 99135164195684672269221896) (lf 109963645616186) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136904835915945) (lf 8707610875103090622472) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1225023082331226124) (lf 1080971123154092056) (lf 6272640672762163413028) (lf 1225023082331226124)) (node (lf 1466419) (lf 7822176178857304195102) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 16643981388) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913457) (lf 846764700271607820) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3959660571) (lf 1008913531129298998) (lf 1062940778772758566) (lf 3959660571)) (node (lf 66524279136281) (lf 7084369471799921393704) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288969) (lf 1062972117538930708) (lf 6510288969) (lf 6510288969)) (node (lf 1121531563521933528) (lf 7674692288364302270476) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 127005875298439) (lf 756688303369289752) (lf 7674692308155511570480) (lf 127005875298439)) (node (lf 34638576148527) (lf 16643981356) (lf 34638576148527) (lf 34638576148527)) (node (lf 942183) (lf 1098994319501459506) (lf 942183) (lf 942183)) (node (lf 3473695) (lf 747685509006147604) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335435) (lf 3211569) (lf 9002749779680795328532) (lf 1335435)) (node (lf 31338833158153) (lf 954846689523777560) (lf 936846584397103154) (lf 31338833158153)) (node (lf 4362592305) (lf 113254932774958) (lf 4362592305) (lf 4362592305)) (node (lf 7047258181) (lf 6051162634893771505672) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403045515) (lf 3473761) (lf 846770199171924010) (lf 10403045515)) (node (lf 26941189316623) (lf 131948911902748) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262142083443753096) (lf 109964048269376) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742763) (lf 1098953083654176776) (lf 7315742763) (lf 7315742763))) (node (node (lf 83572884127876) (lf 107212987269150) (lf 7674638258362913259556) (lf 83572884127876)) (node (lf 7852236851) (lf 7084369466302363254814) (lf 7852236851) (lf 7852236851)) (node (lf 696403) (lf 950362884595482632) (lf 696403) (lf 696403)) (node (lf 132507057856721) (lf 9002749775282748817420) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 86441664369572064459407374) (lf 954873085252239432) (lf 7010564482205951082538) (lf 86441664369572064459407374)) (node (lf 94902964506261946789871642) (lf 7822347321140702724136) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1007691) (lf 950373881590972452) (lf 1007691) (lf 1007691)) (node (lf 137455329968316) (lf 738678309348737038) (lf 137455329968316) (lf 137455329968316)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 8707655917696434176020) (lf 11074084997)) (node (lf 128104984289417) (lf 8855301930079440338968) (lf 855787287454646328) (lf 128104984289417)) (node (lf 1663171) (lf 16107044910) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 720657313366704136) (lf 15369543845) (lf 15369543845))) (node (node (lf 9463480452) (lf 3162479) (lf 936846589766008882) (lf 9463480452)) (node (lf 91277957943850287122169894) (lf 900825483422728220) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114897932) (lf 123158187999296) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016382146554406048989228) (lf 9003056017858387312648) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12282159251) (lf 1008913530189774888) (lf 1098968476816965668) (lf 12282159251)) (node (lf 11363716799950965997588) (lf 7822320294045380313118) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 9002984002601856041108) (lf 1004406080392364044) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007157) (lf 8781415867995595816972) (lf 2007157) (lf 2007157))) (node (node (lf 105563922088088) (lf 14228676692) (lf 8781496949281563050026) (lf 105563922088088)) (node (lf 102816351084699) (lf 376876) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956932425629850) (lf 116009885696042) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3252619) (lf 765690005736996878) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 3293509) (lf 8707709960891962720276) (lf 13355786375)) (node (lf 128655344099490) (lf 136349643374616) (lf 8560145037491505184828) (lf 128655344099490)) (node (lf 13893181639) (lf 8265096208204882935862) (lf 13893181639) (lf 13893181639)) (node (lf 1908841) (lf 6493992579054663139336) (lf 1908841) (lf 1908841))) (node (node (lf 1006739465) (lf 3277185) (lf 1062953976402378814) (lf 1006739465)) (node (lf 7583703085) (lf 622620) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092016033906830) (lf 9150666034429723279432) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080995317913796814) (lf 6936642381429482881036) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 88520954912905) (lf 102265520603182) (lf 9003074047650059616292) (lf 88520954912905)) (node (lf 1107989974220161190) (lf 9150666011339979096094) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827015) (lf 1044957718626762766) (lf 1827015) (lf 1827015)) (node (lf 16712130791) (lf 8707664920497642422284) (lf 16712130791) (lf 16712130791))) (node (node (lf 125905424130181) (lf 900803493189877784) (lf 8707664940288851722288) (lf 125905424130181)) (node (lf 4362575901) (lf 123151745384492) (lf 4362575901) (lf 4362575901)) (node (lf 1826975) (lf 1004406082808283184) (lf 1826975) (lf 1826975)) (node (lf 3424537) (lf 7674692289463813898254) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92919001325701) (lf 3457359) (lf 1044925284241702948) (lf 92919001325701)) (node (lf 59926672416805) (lf 11274616860) (lf 7674728344649111994430) (lf 59926672416805)) (node (lf 128106595147973) (lf 9150512904345811009594) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388457) (lf 7010528434717234380808) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3422724115) (lf 13086588956) (lf 8560036937906308562980) (lf 3422724115)) (node (lf 7718002739) (lf 819741997224263710) (lf 7718002739) (lf 7718002739)) (node (lf 6510223437) (lf 123159127523406) (lf 6510223437) (lf 6510223437)) (node (lf 7584194665) (lf 1044923083876270092) (lf 7584194665) (lf 7584194665))) (node (node (lf 12550660251) (lf 900822190994817082) (lf 8560136018197622521894) (lf 12550660251)) (node (lf 3825541145) (lf 8264979106917989695528) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 122607493185586) (lf 5973286937) (lf 5973286937)) (node (lf 136905708339416) (lf 9002857861673805905932) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 8486322021408760414342) (lf 756688305382555672) (lf 9002857881465015205936) (lf 8486322021408760414342)) (node (lf 11732417495893935570990) (lf 1008906378532012078) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1990885) (lf 127557509644344) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 87970862792724) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 1062937482922655764) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 837753097467297816) (lf 8707800048277673082928) (lf 22542605918217)) (node (lf 106115691372703) (lf 102259682132014) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892547) (lf 1062965523153518652) (lf 1892547) (lf 1892547))) (node (node (lf 900812293645844612) (lf 3473749) (lf 792724804620124198) (lf 900812293645844612)) (node (lf 59927477723173) (lf 123151745122332) (lf 8707800059272789360708) (lf 59927477723173)) (node (lf 114912455598217) (lf 116560715481146) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803241) (lf 7010555456314998652936) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12013723795) (lf 102265520603164) (lf 6936741473815424745508) (lf 12013723795)) (node (lf 837769598262853778) (lf 1080950779504066590) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7584096337) (lf 123159530176596) (lf 7584096337) (lf 7584096337)) (node (lf 62129722499121) (lf 6272631652368769122316) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10478020865789331144716) (lf 13087752250) (lf 792726996664057898) (lf 10478020865789331144716)) (node (lf 66524816023577) (lf 8265006128515753967656) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564368537) (lf 1004396186398179364) (lf 14564368537) (lf 14564368537)) (node (lf 2056379) (lf 7674728317161321299980) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1089541) (lf 3424565) (lf 6567806583544469602324) (lf 1089541)) (node (lf 57727649128457) (lf 8264961083723387158552) (lf 8560136024794692288562) (lf 57727649128457)) (node (lf 106115691421857) (lf 1080977167783411758) (lf 106115691421857) (lf 106115691421857)) (node (lf 7852564549) (lf 7231754255613330292744) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3228003) (lf 801737501433020464) (lf 1155085)) (node (lf 34637770743847) (lf 100060658843676) (lf 34637770743847) (lf 34637770743847)) (node (lf 15772246155) (lf 12885524544) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 8707709954294892953608) (lf 15906726059) (lf 15906726059))) (node (node (lf 116558434312324) (lf 878307491057238046) (lf 6936777502612443775012) (lf 116558434312324)) (node (lf 4094107669) (lf 7822257243650597011486) (lf 4094107669) (lf 4094107669)) (node (lf 1990867) (lf 87970326142988) (lf 1990867) (lf 1990867)) (node (lf 1085498367919587504) (lf 8707610877302113878028) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 105014032031887) (lf 116559171977292) (lf 855777391849963562) (lf 105014032031887)) (node (lf 105016045559987) (lf 9150593959243499175976) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810643) (lf 1062972118612672548) (lf 1810643) (lf 1810643)) (node (lf 8121098337) (lf 936836692953399310) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 11074183301) (lf 3326271) (lf 7010564470111323176980) (lf 11074183301)) (node (lf 1044931881915957384) (lf 954846689524023320) (lf 1098981670956531768) (lf 1044931881915957384)) (node (lf 97926681115943859833552900) (lf 7822284278442500816950) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 747685508200841224) (lf 7449927719) (lf 7449927719))) (node (node (lf 3154370575) (lf 3342703) (lf 104464342564920) (lf 3154370575)) (node (lf 62125695688749) (lf 1080969471201902620) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364644900102929465358) (lf 1008916274136842312) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957302051044) (lf 639588116658765836) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1253401) (lf 13087604776) (lf 8707709969688055742500) (lf 1253401)) (node (lf 34638307680295) (lf 10603823134) (lf 34638307680295) (lf 34638307680295)) (node (lf 680007) (lf 1044951121422778380) (lf 680007) (lf 680007)) (node (lf 16443662549) (lf 7010555458514021908492) (lf 16443662549) (lf 16443662549))) (node (node (lf 303139) (lf 1117024662070427760) (lf 8707746001783609655338) (lf 303139)) (node (lf 9224227824150619963546) (lf 954865381221548076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820749) (lf 950367284923760682) (lf 6241820749) (lf 6241820749)) (node (lf 3211529) (lf 792711603501269006) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3424585) (lf 8781695095570539806740) (lf 13356032135)) (node (lf 33538393350187) (lf 927828389891653660) (lf 8560172059089269456956) (lf 33538393350187)) (node (lf 8486430125394151096454) (lf 136351656640566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751456828358694338600) (lf 6272640657369000624136) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5436219407) (lf 837759151089598488) (lf 1098986071956291652) (lf 5436219407)) (node (lf 91882494649641645491191848) (lf 1117009263874179100) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 5436465229) (lf 1117005965339246668) (lf 5436465229) (lf 5436465229)) (node (lf 1974385) (lf 9002677717688710758412) (lf 1974385) (lf 1974385))) (node (node (lf 972861642219094152) (lf 1335342) (lf 792724797640802342) (lf 972861642219094152)) (node (lf 3825655849) (lf 864783491727212584) (lf 3825655849) (lf 3825655849)) (node (lf 2023575) (lf 1004392886789505044) (lf 2023575) (lf 2023575)) (node (lf 2039929) (lf 936825693676175372) (lf 2039929) (lf 2039929))) (node (node (lf 1368103) (lf 1116976278524887064) (lf 936845484885475376) (lf 1368103)) (node (lf 1564735) (lf 13825065004) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764496) (lf 1071979318672736304) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440925) (lf 9002866869972572291086) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 6567779561946705330196) (lf 1335429)) (node (lf 57727649128487) (lf 1008889885857513496) (lf 8781695110963702595632) (lf 57727649128487)) (node (lf 105565935583390) (lf 12482723886) (lf 105565935583390) (lf 105565935583390)) (node (lf 1990851) (lf 1071979319612260414) (lf 1990851) (lf 1990851))) (node (node (lf 1138699) (lf 3359067) (lf 1044926383753330726) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 102258474074140) (lf 8781713156148537688168) (lf 90673421238057828838834188)) (node (lf 128107132035209) (lf 131953878499386) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579048063144) (lf 801715504221143048) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5704425491) (lf 13086851100) (lf 8707628904894762926116) (lf 5704425491)) (node (lf 8929061901273685835922) (lf 864777994169073694) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132506252353737) (lf 136354475212896) (lf 132506252353737) (lf 132506252353737)) (node (lf 7583965233) (lf 6936714439023520940044) (lf 7583965233) (lf 7583965233))) (node (node (lf 85837127663780156267462668) (lf 954870336271843392) (lf 7674638261661448142890) (lf 85837127663780156267462668)) (node (lf 34638710399027) (lf 7822320299542938452008) (lf 34638710399027) (lf 34638710399027)) (node (lf 16711885001) (lf 1004400584444756004) (lf 16711885001) (lf 16711885001)) (node (lf 16846332093) (lf 8781587004781436207116) (lf 16846332093) (lf 16846332093)))) (node (node (node (lf 4630585349) (lf 3408183) (lf 8707628896098669903892) (lf 4630585349)) (node (lf 128104447402149) (lf 837753098675372056) (lf 7674701316454277955634) (lf 128104447402149)) (node (lf 106115624304800) (lf 1080980466318344238) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638241477) (lf 720654014831771656) (lf 15638241477) (lf 15638241477))) (node (node (lf 5167620109) (lf 3228009) (lf 1044931881311469616) (lf 5167620109)) (node (lf 61027123585067) (lf 864793387331960860) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535388872717) (lf 113262583201856) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250155) (lf 8560145008904202862600) (lf 16846250155) (lf 16846250155))) (node (node (lf 1677910023) (lf 1008895937332641822) (lf 8781451909986754379812) (lf 1677910023)) (node (lf 7852204053) (lf 102265185058846) (lf 7852204053) (lf 7852204053)) (node (lf 102762974726248130400632900) (lf 950352989259120652) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085497268139327664) (lf 765688906225369100) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 8191210140627843104910) (lf 1597516) (lf 1062942977796014122) (lf 8191210140627843104910)) (node (lf 138001394393267) (lf 136350717116456) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827019) (lf 950356289538883622) (lf 1827019) (lf 1827019)) (node (lf 211114286514240) (lf 6567779558648170446862) (lf 211114286514240) (lf 211114286514240)))) (node (node (node (lf 1105927) (lf 3440961) (lf 846758097833099284) (lf 1105927)) (node (lf 25841543503883) (lf 7822347312344609701912) (lf 1098986069003108408) (lf 25841543503883)) (node (lf 954873085387358340) (lf 9150485880549023481910) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638257831) (lf 846764700003172360) (lf 15638257831) (lf 15638257831))) (node (node (lf 113810124955787) (lf 3449251) (lf 129753110380600) (lf 113810124955787)) (node (lf 62126769446959) (lf 1117002666804314140) (lf 62126769446959) (lf 62126769446959)) (node (lf 131405666967695) (lf 7822347338732888768584) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503521126143666995246) (lf 8707502790911056789516) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10330573028832560988180) (lf 13086851116) (lf 9002866882067200196644) (lf 10330573028832560988180)) (node (lf 105015642841255) (lf 9150512888952648220702) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827033) (lf 122606285078542) (lf 1827033) (lf 1827033)) (node (lf 16443547861) (lf 8707655913298387664908) (lf 16443547861) (lf 16443547861))) (node (node (lf 1351843) (lf 16107724912) (lf 9003074050948594499626) (lf 1351843)) (node (lf 4362575931) (lf 12885426220) (lf 4362575931) (lf 4362575931)) (node (lf 1843421) (lf 1071979318270083114) (lf 1843421) (lf 1843421)) (node (lf 3408145) (lf 846754799298215950) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4899151881) (lf 3391821) (lf 765702107344224292) (lf 4899151881)) (node (lf 24741897609229) (lf 92362064068636) (lf 8707800054874742849596) (lf 24741897609229)) (node (lf 57729259970569) (lf 105565599039546) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 7010510420318724866056) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5436219401) (lf 107212584878104) (lf 1099005863165591656) (lf 5436219401)) (node (lf 16107700401) (lf 16107044892) (lf 16107700401) (lf 16107700401)) (node (lf 62128917192783) (lf 15033172044) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946225) (lf 792721504743063564) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080612379) (lf 107214598144054) (lf 6936777503711955402790) (lf 2080612379)) (node (lf 35737953558553) (lf 1008898681950552104) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973385289) (lf 116008409301012) (lf 5973385289) (lf 5973385289)) (node (lf 8121032761) (lf 1098955282677432332) (lf 8121032761) (lf 8121032761))) (node (node (lf 88859811120682653817520134) (lf 7600770210677578252312) (lf 1098975073886732336) (lf 88859811120682653817520134)) (node (lf 35738356211759) (lf 1117015860944044076) (lf 35738356211759) (lf 35738356211759)) (node (lf 843877) (lf 1004407182454145074) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 8707908115977032499214) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3506477) (lf 7674584206371291693076) (lf 1335431)) (node (lf 31339370061861) (lf 837753097467314200) (lf 9003083061446384140336) (lf 31339370061861)) (node (lf 4362592317) (lf 954873077803057198) (lf 4362592317) (lf 4362592317)) (node (lf 1876069) (lf 5239505895649074839560) (lf 1876069) (lf 1876069))) (node (node (lf 10403029131) (lf 3375457) (lf 792727003643379754) (lf 10403029131)) (node (lf 26941189349391) (lf 113254932529180) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560226109437932765320) (lf 8265042170506912530496) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9150666052578913616040) (lf 936823494652919816) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5704491029) (lf 131954482479132) (lf 792723698129174564) (lf 5704491029)) (node (lf 7852204083) (lf 1116979577059917854) (lf 7852204083) (lf 7852204083)) (node (lf 131956429430990) (lf 1004380791356112904) (lf 131956429430990) (lf 131956429430990)) (node (lf 132507192074449) (lf 8560027917512914272268) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10551960982613777399830) (lf 13087801408) (lf 9002803834970951778346) (lf 10551960982613777399830)) (node (lf 33539064487963) (lf 1080956277062467624) (lf 33539064487963) (lf 33539064487963)) (node (lf 1007709) (lf 1004406082002976804) (lf 1007709) (lf 1007709)) (node (lf 16443482301) (lf 8781713105571002810380) (lf 16443482301) (lf 16443482301)))) (node (node (node (lf 4630814725) (lf 3227961) (lf 6936768486617095995412) (lf 4630814725)) (node (lf 97318121808009) (lf 102264782405656) (lf 9003056040948131495986) (lf 97318121808009)) (node (lf 581699) (lf 1117015860944044078) (lf 581699) (lf 581699)) (node (lf 15906676901) (lf 7010402333927667777544) (lf 15906676901) (lf 15906676901))) (node (node (lf 9463480452) (lf 3178861) (lf 97867272749106) (lf 9463480452)) (node (lf 61026049777679) (lf 1080966172666970140) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 116561118134336) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722466349) (lf 8707800026287440527368) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10268893319) (lf 878301994170105896) (lf 936838887815708708) (lf 10268893319)) (node (lf 7852040213) (lf 9150449838557864919070) (lf 7852040213) (lf 7852040213)) (node (lf 9003002018649834406084) (lf 116007872430092) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880243) (lf 7674611223571009454092) (lf 16577880243) (lf 16577880243))) (node (node (lf 123705863954585) (lf 1080980471888609364) (lf 7674692304856976687146) (lf 123705863954585)) (node (lf 105015911276699) (lf 116553870065708) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056395) (lf 1004399485335765034) (lf 2056395) (lf 2056395)) (node (lf 3162371) (lf 6936723447322287325198) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 1098959680723943444) (lf 9597689991)) (node (lf 90068884532267569981440010) (lf 8855446045267516456984) (lf 1071986461069115448) (lf 90068884532267569981440010)) (node (lf 1630279) (lf 7822347328837284118582) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1098966279136378888) (lf 16577781927) (lf 16577781927))) (node (node (lf 113260302033034) (lf 3383707) (lf 1062952876890751036) (lf 113260302033034)) (node (lf 62125695672361) (lf 123151745384476) (lf 62125695672361) (lf 62125695672361)) (node (lf 8191291231262545068174) (lf 116561655005256) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13503516619794991923246) (lf 6493920523659648335884) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 88520954929301) (lf 1597484) (lf 8707908128071660404772) (lf 88520954929301)) (node (lf 135801968418983) (lf 116558836432926) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728711) (lf 122605076414478) (lf 1728711) (lf 1728711)) (node (lf 8121147447) (lf 6936777489418304241676) (lf 8121147447) (lf 8121147447))) (node (node (lf 1351717) (lf 83565970948120) (lf 7010564485504485965872) (lf 1351717)) (node (lf 4094124061) (lf 1117002666804314156) (lf 4094124061) (lf 4094124061)) (node (lf 778271) (lf 116010288349232) (lf 778271) (lf 778271)) (node (lf 3358995) (lf 1098956382189060110) (lf 3358995) (lf 3358995)))) (node (node (node (lf 92919001325703) (lf 3539277) (lf 846766900637040676) (lf 92919001325703)) (node (lf 59926403964941) (lf 92364077334556) (lf 9003056046445689634876) (lf 59926403964941)) (node (lf 99135754527527676485877768) (lf 1116994970222952506) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108608430249) (lf 6494019600652427411464) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1225023082331226120) (lf 13087473688) (lf 6494001601647080685604) (lf 1225023082331226120)) (node (lf 3959873587) (lf 8264898036627138740254) (lf 3959873587) (lf 3959873587)) (node (lf 62127843418185) (lf 9150539936938691559502) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211025) (lf 855771899526365196) (lf 7584211025) (lf 7584211025))) (node (node (lf 3959676955) (lf 12215148598) (lf 7010609516003201613862) (lf 3959676955)) (node (lf 4362543145) (lf 819747496258879528) (lf 4362543145) (lf 4362543145)) (node (lf 8120967257) (lf 116009483894820) (lf 8120967257) (lf 8120967257)) (node (lf 136905708437736) (lf 8560136003903971360780) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 819747502366670982) (lf 6715371531134182948888) (lf 8560136023695180660784) (lf 819747502366670982)) (node (lf 34638576148511) (lf 837769590141796398) (lf 34638576148511) (lf 34638576148511)) (node (lf 106994141370981130044981282) (lf 116011093688376) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 765699907515662356) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597579) (lf 3244337) (lf 6494001592850987663380) (lf 1597579)) (node (lf 57728185999397) (lf 1008889885857529880) (lf 1044932977064607794) (lf 57728185999397)) (node (lf 4362575929) (lf 131948912148526) (lf 4362575929) (lf 4362575929)) (node (lf 7047258149) (lf 6272523563778688778248) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3490145) (lf 882798996190953514) (lf 11476787339)) (node (lf 61026184060967) (lf 136347495284764) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663051) (lf 927847081589702720) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 7010609499510527197192) (lf 7449960491) (lf 7449960491))) (node (node (lf 954846693886673028) (lf 107212987285534) (lf 8560081973902582349860) (lf 954846693886673028)) (node (lf 3422855189) (lf 7822239229252087496734) (lf 3422855189) (lf 3422855189)) (node (lf 942163) (lf 950373879711924232) (lf 942163) (lf 942163)) (node (lf 132507057856689) (lf 6272640659568023879692) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88521357615247) (lf 1008916280780783688) (lf 8560090984400371990570) (lf 88521357615247)) (node (lf 94905178124558541550665770) (lf 8855392010868080934952) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 614427) (lf 1004417077119418404) (lf 614427) (lf 614427)) (node (lf 137455329837244) (lf 747685508603494414) (lf 137455329837244) (lf 137455329837244)))) (node (node (node (lf 13221568645) (lf 3162431) (lf 8781442893991406600212) (lf 13221568645)) (node (lf 792726454291169416) (lf 9150449835259330035736) (lf 936852081955274808) (lf 792726454291169416)) (node (lf 1613893) (lf 16643981358) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 6051198663690790535176) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1155204) (lf 3211631) (lf 1044932980823097394) (lf 1155204)) (node (lf 1450033) (lf 105558217064476) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 9150666030031676768320) (lf 1695823) (lf 1695823)) (node (lf 13429720636300764741676) (lf 720654015100207116) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671546503) (lf 1080956277062172707) (lf 7010609514903689986084) (lf 10671546503)) (node (lf 1499191) (lf 8265042151815214858270) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 950363984375562252) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131123) (lf 9002776796880513089548) (lf 8121131123) (lf 8121131123))) (node (node (lf 123156108132504) (lf 1080987068958376032) (lf 9002857878166480322602) (lf 123156108132504)) (node (lf 138001260109995) (lf 954863182198259756) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 122606955462698) (lf 1810525) (lf 1810525)) (node (lf 3293443) (lf 6936741461720796839950) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134610055) (lf 3342661) (lf 9002857866071852417044) (lf 10134610055)) (node (lf 128654337392778) (lf 756691601501437980) (lf 8707718990081450033212) (lf 128654337392778)) (node (lf 15503794375) (lf 9150539923744552026166) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642313) (lf 6567779555349635563528) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3288457229) (lf 107212584484888) (lf 1098982773421408318) (lf 3288457229)) (node (lf 4362477609) (lf 1117005965339246620) (lf 4362477609) (lf 4362477609)) (node (lf 1712209) (lf 131954818023496) (lf 1712209) (lf 1712209)) (node (lf 131957436268774) (lf 7010429357724455305228) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 119307817394325) (lf 107214866432046) (lf 9003083054849314373668) (lf 119307817394325)) (node (lf 1107989974220161174) (lf 131951999451166) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023647) (lf 1071979316391034894) (lf 2023647) (lf 2023647)) (node (lf 16712130743) (lf 9002812825677532119052) (lf 16712130743) (lf 16712130743))) (node (node (lf 92370051022980) (lf 83567984214040) (lf 8781451916583824146480) (lf 92370051022980)) (node (lf 35738221912093) (lf 131948912148524) (lf 35738221912093) (lf 35738221912093)) (node (lf 1843297) (lf 1004407182319927344) (lf 1843297) (lf 1843297)) (node (lf 3473689) (lf 8560136005003482988558) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110511187370117) (lf 3539279) (lf 1062939682751217700) (lf 110511187370117)) (node (lf 33538393350157) (lf 3087368220) (lf 8560172060188781084734) (lf 33538393350157)) (node (lf 128107132035271) (lf 113262180548666) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899593) (lf 7674611221371986198536) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 82814444134824463330082835) (lf 10939121692) (lf 8707610890496253411364) (lf 82814444134824463330082835)) (node (lf 63225610002451) (lf 864777994169057310) (lf 63225610002451) (lf 63225610002451)) (node (lf 7583965261) (lf 9150666037728258162766) (lf 7583965261) (lf 7583965261)) (node (lf 62129722695761) (lf 1062937482385784844) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12550627475) (lf 107214866579514) (lf 8707709970787567370278) (lf 12550627475)) (node (lf 8120639529) (lf 9150422822457658785832) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 14966587448) (lf 8120901657) (lf 8120901657)) (node (lf 136905574121688) (lf 8560145011103226118156) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1035927981061849222) (lf 7822176175558769311768) (lf 8707718983484380266544) (lf 1035927981061849222)) (node (lf 11732417495893935570974) (lf 1116992771199516718) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1876163) (lf 129756532932664) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 846764700808478740) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 1106053) (lf 3326247) (lf 1098966279941685268) (lf 1106053)) (node (lf 57727112241189) (lf 900803493190008856) (lf 8781587024572645507120) (lf 57727112241189)) (node (lf 105015911309471) (lf 927843783054671918) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990891) (lf 1062972120223285308) (lf 1990891) (lf 1990891))) (node (node (lf 7379454317793297612932) (lf 3490133) (lf 801732003874881574) (lf 7379454317793297612932)) (node (lf 59926403915789) (lf 136347495268380) (lf 8707908152260916215888) (lf 59926403915789)) (node (lf 128107668906181) (lf 8855446063959214129210) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 7674638242969750470664) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 12013756563) (lf 107214866432028) (lf 7010528450110397169700) (lf 12013756563)) (node (lf 1089973376620322978) (lf 1116979577059901470) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123709085573321) (lf 131955623329876) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584161873) (lf 6493992581253686394892) (lf 7584161873) (lf 7584161873))) (node (node (lf 10478164980977407000588) (lf 900827140743299136) (lf 6936768498711723900970) (lf 10478164980977407000588)) (node (lf 66524279021593) (lf 8855301938875533361192) (lf 66524279021593) (lf 66524279021593)) (node (lf 15101272265) (lf 950356289404665892) (lf 15101272265) (lf 15101272265)) (node (lf 16846315707) (lf 8707745985290935238668) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 872488965) (lf 3506485) (lf 765693304271880212) (lf 872488965)) (node (lf 57728185999369) (lf 9150404799263056248856) (lf 8707709977384637136946) (lf 57728185999369)) (node (lf 106115691323553) (lf 1117005965339246638) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778560549) (lf 7674476113383164837896) (lf 6778560549) (lf 6778560549))) (node (node (lf 1946263563) (lf 3309923) (lf 96767761121328) (lf 1946263563)) (node (lf 25841409253391) (lf 1008906378532012060) (lf 25841409253391) (lf 25841409253391)) (node (lf 1053955576127045770) (lf 8265069192104676802624) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846282987) (lf 8781496930589865377800) (lf 16846282987) (lf 16846282987))) (node (node (lf 1237015) (lf 900827138461597726) (lf 7010564478907416199204) (lf 1237015)) (node (lf 7852236857) (lf 8264979101420431556638) (lf 7852236857) (lf 7852236857)) (node (lf 1728659) (lf 122606285062156) (lf 1728659) (lf 1728659)) (node (lf 8892402629997261095088) (lf 8781397853597086302220) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 105014031999119) (lf 116561319460940) (lf 882798990016839722) (lf 105014031999119)) (node (lf 105016045559979) (lf 123156577386536) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810635) (lf 1071979317867429924) (lf 1810635) (lf 1810635)) (node (lf 8121098305) (lf 1071944681774759950) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 7674647256766074994708) (lf 13221666949)) (node (lf 1044931881915941000) (lf 1008889885857775640) (lf 1062953972912341048) (lf 1044931881915941000)) (node (lf 125908377215173) (lf 8265006136212335362102) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040927463) (lf 765699906710355976) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301854223) (lf 3482023) (lf 107762877497400) (lf 5301854223)) (node (lf 35737416622121) (lf 1116998268757737500) (lf 35737416622121) (lf 35737416622121)) (node (lf 100949364644900102929432590) (lf 1080973869248512072) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 6936615359831718608908) (lf 1957999) (lf 1957999))) (node (node (lf 31337759285257) (lf 100066497314860) (lf 8781496945983028166692) (lf 31337759285257)) (node (lf 93694038668630720082395158) (lf 7822347315643144585246) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 581655) (lf 1062965519932293132) (lf 581655) (lf 581655)) (node (lf 16712114405) (lf 7231916387398939181068) (lf 16712114405) (lf 16712114405))) (node (node (lf 319523) (lf 16107044899) (lf 8707800044979138199594) (lf 319523)) (node (lf 9224218816401005428890) (lf 1008908577555300396) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241820701) (lf 1004417077522071594) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 6936768483318561112078) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3457353) (lf 8781713109969049321492) (lf 1122313)) (node (lf 26941055131661) (lf 1008893184392282140) (lf 8707746011679214305340) (lf 26941055131661)) (node (lf 1646665) (lf 7379562422871689527354) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487591464) (lf 6494001586253917896712) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3288440841) (lf 878304192119652376) (lf 1062963872007028816) (lf 3288440841)) (node (lf 132504104607913) (lf 14227767324) (lf 132504104607913) (lf 132504104607913)) (node (lf 53331750412361) (lf 13825065036) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946281) (lf 738678309214519308) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 972865490711134344) (lf 1597486) (lf 6936768496512700645414) (lf 972865490711134344)) (node (lf 3825655833) (lf 900812289283047464) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002143725928598) (lf 950352989795991572) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8121131113) (lf 1044912086343680012) (lf 8121131113) (lf 8121131113))) (node (node (lf 30239724216359) (lf 10200776728) (lf 1044931877552980016) (lf 30239724216359)) (node (lf 35738356244535) (lf 1008922871206674476) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013431976714764448) (lf 1099000916437008432) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473693) (lf 7674728318260832927758) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3260715) (lf 738671706507608084) (lf 1597573)) (node (lf 31338833174537) (lf 1116976278525018136) (lf 9003056039848619868208) (lf 31338833174537)) (node (lf 105565935550622) (lf 105558217064494) (lf 105565935550622) (lf 105565935550622)) (node (lf 1990819) (lf 1062972121565462608) (lf 1990819) (lf 1990819))) (node (node (lf 2885787659) (lf 3391835) (lf 1062940782262845478) (lf 2885787659)) (node (lf 90673421238059478307602444) (lf 105557411610652) (lf 9003074085033454960744) (lf 90673421238059478307602444)) (node (lf 128107668906121) (lf 136351925076026) (lf 128107668906121) (lf 128107668906121)) (node (lf 8855486620552901755048) (lf 6936777487219280986120) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1946361877) (lf 116559171977244) (lf 8781415881189735350308) (lf 1946361877)) (node (lf 4094107699) (lf 86866519244830) (lf 4094107699) (lf 4094107699)) (node (lf 1080987069898670280) (lf 136355548954736) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192107241) (lf 7010501415318493364236) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10478164998020038557708) (lf 1008913531800387648) (lf 8560081977201117233194) (lf 10478164998020038557708)) (node (lf 34638710399019) (lf 8265042157312772997160) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564270233) (lf 116009483042852) (lf 14564270233) (lf 14564270233)) (node (lf 16846266557) (lf 9002947933666353479692) (lf 16846266557) (lf 16846266557)))) (node (node (node (lf 2483134469) (lf 3424567) (lf 9002776801278559600660) (lf 2483134469)) (node (lf 97318121824393) (lf 7822257240352062128152) (lf 8707718984583891894322) (lf 97318121824393)) (node (lf 106115624206496) (lf 1117009263874179118) (lf 106115624206496) (lf 106115624206496)) (node (lf 15638241445) (lf 6272532570977943535624) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167751181) (lf 3260777) (lf 1062946279820984368) (lf 5167751181)) (node (lf 61026049810447) (lf 900822184887795740) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162573) (lf 8265096213702441074752) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 8781505937789120135176) (lf 15772246187) (lf 15772246187))) (node (node (lf 3691192343) (lf 1008913529518686238) (lf 9002812838871671652388) (lf 3691192343)) (node (lf 4093943829) (lf 7379562407478526738462) (lf 4093943829) (lf 4093943829)) (node (lf 102762089264516544363790356) (lf 1004396184787566604) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1990771) (lf 6936741460621285212172) (lf 1990771) (lf 1990771))) (node (node (lf 8191210140627843072142) (lf 1008919579315667022) (lf 1098971775351849002) (lf 8191210140627843072142)) (node (lf 103916399583387) (lf 102258474074156) (lf 103916399583387) (lf 103916399583387)) (node (lf 1728715) (lf 1004399485067329574) (lf 1728715) (lf 1728715)) (node (lf 211113749512256) (lf 6936714440123032567822) (lf 211113749512256) (lf 211113749512256)))) (node (node (node (lf 1006706695) (lf 3473729) (lf 855765297222058004) (lf 1006706695)) (node (lf 58827026571307) (lf 113259898847256) (lf 1098992666072973368) (lf 58827026571307)) (node (lf 1026930679425286276) (lf 109963377180726) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577847527) (lf 882793497022201864) (lf 16577847527) (lf 16577847527))) (node (node (lf 86871016292486) (lf 3187075) (lf 134151156957240) (lf 86871016292486)) (node (lf 7583703087) (lf 13422362652) (lf 7583703087) (lf 7583703087)) (node (lf 113813078204559) (lf 8265069196502723313736) (lf 113813078204559) (lf 113813078204559)) (node (lf 110620845065368920025317422) (lf 720657313635139596) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84628054252196339615170568) (lf 116559171977260) (lf 8707800041680603316260) (lf 84628054252196339615170568)) (node (lf 105015642841239) (lf 113260301500446) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777863) (lf 1004392886386851854) (lf 1777863) (lf 1777863)) (node (lf 1117027414004498644) (lf 8781442889593360089100) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1368227) (lf 16644333688) (lf 9003083058147849257002) (lf 1368227)) (node (lf 35738222026797) (lf 109956263641132) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810645) (lf 1098994318964588586) (lf 1810645) (lf 1810645)) (node (lf 3440913) (lf 855761998687174670) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4899282953) (lf 3440973) (lf 792723705108496420) (lf 4899282953)) (node (lf 59926403964965) (lf 819747494782369820) (lf 8781587031169715273788) (lf 59926403964965)) (node (lf 57729796874249) (lf 7822320309438543102010) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404841) (lf 7674593206973476683784) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1225005487863463944) (lf 954870333587488792) (lf 1071986464424575084) (lf 1225005487863463944)) (node (lf 131954281685160) (lf 16643981340) (lf 131954281685160) (lf 131954281685160)) (node (lf 6510223439) (lf 1117024657037197388) (lf 6510223439) (lf 6510223439)) (node (lf 7584211049) (lf 801728703997820940) (lf 7584211049) (lf 7584211049))) (node (node (lf 1946378259) (lf 954870335600754742) (lf 846767993437749286) (lf 1946378259)) (node (lf 31339772715033) (lf 1116985074618056744) (lf 31339772715033) (lf 31339772715033)) (node (lf 8120901717) (lf 950362885400789012) (lf 8120901717) (lf 8120901717)) (node (lf 136905775554793) (lf 7010609501709550452748) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100616656707719) (lf 7822131139562495524888) (lf 7010609521500759752752) (lf 100616656707719)) (node (lf 35738356211743) (lf 15033172012) (lf 35738356211743) (lf 35738356211743)) (node (lf 876645) (lf 1062965522482430002) (lf 876645) (lf 876645)) (node (lf 3408159) (lf 9003056021156922195982) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597575) (lf 3440943) (lf 8707601874500905631764) (lf 1597575)) (node (lf 26940786647049) (lf 900803493190025240) (lf 846774590507515954) (lf 26940786647049)) (node (lf 35738356228145) (lf 1117002666804314158) (lf 35738356228145) (lf 35738356228145)) (node (lf 7315726437) (lf 5460866824533992112136) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 3408225) (lf 801734202898137130) (lf 11476770955)) (node (lf 61026184060971) (lf 116553870065692) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262138234951729288) (lf 8855337980866691924032) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 1044909887320424456) (lf 1925227) (lf 1925227))) (node (node (lf 117108257235091) (lf 1335324) (lf 6936768495413189017636) (lf 117108257235091)) (node (lf 4094058533) (lf 10603577374) (lf 4094058533) (lf 4094058533)) (node (lf 1080987069898670280) (lf 950352988990685192) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192074417) (lf 8707601870102859120652) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10551960982613777399822) (lf 109964249628744) (lf 801734195918815274) (lf 10551960982613777399822)) (node (lf 67624059232307) (lf 1116985074618302504) (lf 67624059232307) (lf 67624059232307)) (node (lf 761883) (lf 950363985986175012) (lf 761883) (lf 761883)) (node (lf 15906611389) (lf 9003074034455920082956) (lf 15906611389) (lf 15906611389)))) (node (node (node (lf 9463472261) (lf 3277113) (lf 7010555462912068419604) (lf 9463472261)) (node (lf 128104984289445) (lf 7822284261949826400280) (lf 8781713126461723738162) (lf 128104984289445)) (node (lf 1614019) (lf 15033172014) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 7674485120582419595272) (lf 16443547845) (lf 16443547845))) (node (node (lf 9463480452) (lf 3195245) (lf 846774597218435122) (lf 9463480452)) (node (lf 61027123585039) (lf 1116994970222805020) (lf 61027123585039) (lf 61027123585039)) (node (lf 100344827885064449117683724) (lf 8855446067257749012544) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13429734148749317144652) (lf 8781587002582412951560) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 12282175639) (lf 878307491728326696) (lf 1044925280483213348) (lf 12282175639)) (node (lf 11363464596172407341076) (lf 105563719991326) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 8117540287063797563540) (lf 122604942196748) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846315699) (lf 8560054939110678544396) (lf 16846315699) (lf 16846315699))) (node (node (lf 123708011454623) (lf 14227767331) (lf 8560136020396645777450) (lf 123708011454623)) (node (lf 105015911211163) (lf 123151745138732) (lf 105015911211163) (lf 105015911211163)) (node (lf 1663131) (lf 950357389318963242) (lf 1663131) (lf 1663131)) (node (lf 3187075) (lf 7010510423617259749390) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10134560903) (lf 3195205) (lf 7010609506107596963860) (lf 10134560903)) (node (lf 129205167022219) (lf 123155503644696) (lf 1099008059235991608) (lf 129205167022219)) (node (lf 5302198343) (lf 9150512902146787754038) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 6125057697579801018376) (lf 15503777959) (lf 15503777959))) (node (node (lf 113260302033030) (lf 3178881) (lf 1071960076145508412) (lf 113260302033030)) (node (lf 4362477613) (lf 131948912148508) (lf 4362477613) (lf 4362477613)) (node (lf 8781650092566125297806) (lf 8855446071655795523656) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192090831) (lf 6567707499954620760076) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84122774184073) (lf 100066497314862) (lf 9003056033251550101540) (lf 84122774184073)) (node (lf 135802505322663) (lf 9150593953745941037086) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023635) (lf 1004407180038225934) (lf 2023635) (lf 2023635)) (node (lf 7986896951) (lf 7010564465713276665868) (lf 7986896951) (lf 7986896951))) (node (node (lf 3020234789) (lf 819738698689249304) (lf 7674647272159237783600) (lf 3020234789)) (node (lf 33539064438813) (lf 13422362668) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843423) (lf 122607358115888) (lf 1843423) (lf 1843423)) (node (lf 3375385) (lf 7010609502809062080526) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110511187370119) (lf 3359055) (lf 855774099891798052) (lf 110511187370119)) (node (lf 33538393350181) (lf 1008898681950502940) (lf 8781713131959281877052) (lf 33538393350181)) (node (lf 99135754527527676485861384) (lf 12482871354) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803301) (lf 765686707202113544) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1225023082331209736) (lf 107212987154460) (lf 747687701855387684) (lf 1225023082331209736)) (node (lf 3691405331) (lf 8855193846986918133790) (lf 3691405331) (lf 3691405331)) (node (lf 5436448841) (lf 116562057658446) (lf 5436448841) (lf 5436448841)) (node (lf 7584210993) (lf 882793497290637324) (lf 7584210993) (lf 7584210993))) (node (node (lf 10671579283) (lf 13087719478) (lf 7231970444888118886438) (lf 10671579283)) (node (lf 4362543129) (lf 8264961092519480180776) (lf 4362543129) (lf 4362543129)) (node (lf 6510288921) (lf 122606553661476) (lf 6510288921) (lf 6510288921)) (node (lf 136905708437720) (lf 8707709956493916209164) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1035927981128999074) (lf 7084306412609045069848) (lf 8707709976285125509168) (lf 1035927981128999074)) (node (lf 34638576082975) (lf 864791188308672558) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892581) (lf 122608163455032) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 792721505279934484) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335443) (lf 3195187) (lf 747678905762365460) (lf 1335443)) (node (lf 57727112224777) (lf 1116976278525034520) (lf 1062947375842525234) (lf 57727112224777)) (node (lf 4362543153) (lf 136347495530542) (lf 4362543153) (lf 4362543153)) (node (lf 7852630117) (lf 6493884492663606050824) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624270987) (lf 3514795) (lf 1044928582776586282) (lf 13624270987)) (node (lf 34637904994319) (lf 376860) (lf 34637904994319) (lf 34637904994319)) (node (lf 5302231115) (lf 1008911876090331200) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 7231970428395444469768) (lf 16040960235) (lf 16040960235))) (node (node (lf 116558434312338) (lf 819744752982736926) (lf 8707655926492527198244) (lf 116558434312338)) (node (lf 7852154917) (lf 9150404802561591132190) (lf 7852154917) (lf 7852154917)) (node (lf 679955) (lf 1004380791624548364) (lf 679955) (lf 679955)) (node (lf 132507057660081) (lf 747674507715854348) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 105014166282395) (lf 1080973874818842696) (lf 8707664936990316838954) (lf 105014166282395)) (node (lf 94905178124558541550665754) (lf 9150539916047970631720) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007643) (lf 1044951123033391140) (lf 1007643) (lf 1007643)) (node (lf 137454792966332) (lf 765699907113009166) (lf 137454792966332) (lf 137454792966332)))) (node (node (node (lf 10000375941) (lf 3211583) (lf 9002803822876323872788) (lf 10000375941)) (node (lf 1044931881915957412) (lf 105563317338136) (lf 1044938474622779448) (lf 1044931881915957412)) (node (lf 46734412161093) (lf 7084387493895012302902) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 6936642379230459625480) (lf 1892455) (lf 1892455))) (node (node (lf 1171471) (lf 3244399) (lf 1062947379332612146) (lf 1171471)) (node (lf 26941189365801) (lf 927847081589604380) (lf 26941189365801) (lf 26941189365801)) (node (lf 61028331806735) (lf 131954281152576) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429734148748914294828) (lf 6051171644292049518604) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 12282224791) (lf 1080956277062393896) (lf 7231970443788607258660) (lf 12282224791)) (node (lf 34638441930803) (lf 8855337962174994251806) (lf 34638441930803) (lf 34638441930803)) (node (lf 729159) (lf 1004407179904008204) (lf 729159) (lf 729159)) (node (lf 8121131093) (lf 6567833600744187363340) (lf 8121131093) (lf 8121131093))) (node (node (lf 1008911880453079192) (lf 1117015865977405536) (lf 8560145027595900534826) (lf 1008911880453079192)) (node (lf 7010609527555859234970) (lf 12214255660) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321749) (lf 950362886877184042) (lf 6510321749) (lf 6510321749)) (node (lf 3326211) (lf 7674611224670521081870) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 8707718968091217477652) (lf 11208351879)) (node (lf 1053944578863022218) (lf 86864505847836) (lf 8781505966376422457404) (lf 1053944578863022218)) (node (lf 13490512007) (lf 116560447045686) (lf 13490512007) (lf 13490512007)) (node (lf 66527500509225) (lf 6936714436824497684488) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5435940877) (lf 878288798956634136) (lf 936856485370658884) (lf 5435940877)) (node (lf 62126769446953) (lf 13825064988) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535523156041) (lf 136352864600136) (lf 44535523156041) (lf 44535523156041)) (node (lf 131957436268750) (lf 7231790286609372577804) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 119307817394313) (lf 13086851118) (lf 6494019617145101828134) (lf 119307817394313)) (node (lf 1107986125593821334) (lf 136350046027806) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826967) (lf 116009215361044) (lf 1826967) (lf 1826967)) (node (lf 16577880247) (lf 846753699786588172) (lf 16577880247) (lf 16577880247))) (node (node (lf 125355601207458) (lf 927825091356753944) (lf 9002812845468741419056) (lf 125355601207458)) (node (lf 4094009373) (lf 136347495530540) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 1004417077924724784) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522841) (lf 8707709957593427836942) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110512261243017) (lf 3375445) (lf 1071946882005975076) (lf 110512261243017)) (node (lf 59927477755949) (lf 102258474057756) (lf 8560226103384309628990) (lf 59927477755949)) (node (lf 128106595147913) (lf 8265096210403906191418) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899561) (lf 8781415865796572561416) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10134659219) (lf 13086605340) (lf 6494019616045590200356) (lf 10134659219)) (node (lf 92487031319406406267060242) (lf 900806791724892190) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 62128917192777) (lf 131955220676686) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695729) (lf 1071944681640542220) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12550627467) (lf 954870335869190202) (lf 8781496947082539794470) (lf 12550627467)) (node (lf 8120639513) (lf 102265856147496) (lf 8120639513) (lf 8120639513)) (node (lf 15101272277) (lf 116012436684880) (lf 15101272277) (lf 15101272277)) (node (lf 2056315) (lf 8707718963693170966540) (lf 2056315) (lf 2056315))) (node (node (lf 1384489) (lf 8855193843688383250456) (lf 9002866888664269963312) (lf 1384489)) (node (lf 11732412989545260630046) (lf 12214255662) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1876131) (lf 129757338239032) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 855771900063236116) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p38599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x97a991c3430c8a4c8a94bc64d252d4cf605085baa5e3074c97840bd8c621e7205cc0b9001202f299dc8431186203a99cc58d0acd4cde2c88164a603194c355930103f94cd6352825aa6671c74314864d04621a32401c1d310054cc6326823108894cbe081830583a60c12996c091054e094a995c6072653074c18553278b9614e2992c75d0b1a1a243bc5323838a080c15981e8a643027412e531f813202ea42dc89310b54c76219852b08854bce0e986010c0e07f4009830ca5e3004400c81fd0c060c32977c5810acd4ba6023853302454b4e03281fa8efb011c96947758eea15443be52e5869a4b9a456c8cb11594b760bf817d00454a5e02f81fc9d7318bc9884eb7901a1a549264eb38d3e1b123dac7b500093a5602f825d0c0207f2748c2a105c91ee63dc8004834f069c0674e878c8239f6379866091731ab42dd47df919622e23e0c1cd252d1e8e3e087de8f371e6c2d487a29c83191c3464453886e114a20bc6b905ca105c45b4d1d839a01040ee42518d36072404784b304a1111602f81f8882f234440d41df839a077a128d2e904a5078e22282510716073474a84171d222ec475c832d03c52ec60e692ee83c73904022810303c617ec1854809839a4b92401c1030d791ffe30386dc8f77233c3ff44459d2a072c74881c91cfa073475b8e41008a040c0f185fb0c720c2c75c83a9064e3a82128c25108891ede0e6863903bd1a563dd880284a309447488e95082f073418983151c823ae4022863903c5094668e8e87039a2ec4720804502064a640f185fb0c5e18d431c929506163acc75a8eb90dfe105c3db82510d2a097496e809d1d560a7c71b47b784d209fc9798e7c84a307fc17288190f6e20241288e7d07524bc475042518d36094220bcbb11c82073402281e30bf618e475c81030616347474392f11d420e9475584171d294c6e35086a30b751a5673e8e870d2a0a4c1a68eaaa62f1ffc4678818a5e30c9c74a52ed8c26008c0f9861300461d840a0836097632ec473e8eb7839a4bc2737c1cd0c721ccc0f1800b06112ec674a8325065a3a8475c8d1d1d0e073431c81e30016010435e8e27074a099c75582931d2a105c1f08bb09a3b073474a8d1d1c820c4c9768325065a11147488e7d1d423ae40ff8229046e1ccc0e486391cde3acc0f186430016010435e83091c4e0e2c1d2833d1d563adc0f493171002202e468880aa60708a40e68eb103c217dc2fc93029d63001c00481f90c020972222d2fb1d6207340ef844503b94c66352825ca62f023c12a869b0f263ad275bc2a51d6e39f298ac1cd0012078a75bc2b305623ada989c639261f07349875311839a078a987c04103c54b9e0e692e6a61b10dc024863b089d4c2e21b80490c761142984c437009218ec2295307839a18bc0ef5305919e202295ec6a50d89207e468881e9a3b011474a81cd1a3a078c31d86391d720c5474881030246046c2c285cf25794c0e0fc93018022097297fc55306c14bf62e785388d7b1ccc1854445808a39040208e27004a002421981cd0bf2185431a86391d6a3ae4259852b088a21643dd88b904ba39f434d82750d794bee0e680490c76078297cc041016d1fee45c88cb0ff54bde35780a304bd4bd6081873307520c2a976d2ed1c824bc69788e94a5e70ea475052f1864a0c4c1968ea11d223ae41d492ef8c721ccc185800b03c54bb602281e30bf618e474a8eb9064e0c547508e910752040c18548a58f7622942fa4eb79c6e3adc04e92eb8d560972974c6bb1012233c45a52e7874a4b961828307001617ec0f152e38966328a926c1c900a60a9c0f54eaf8f963a6e46a87ec81af18cc3cc40d581aa004406b4cfd96b6031c67e4e8b8e661d3a742ce851d16331c2728cd09d1713f42788cc29d0b140c27b84eb19c539fe74d846d0eda493273dc0510c8607aa736ce6d1cf63a141568e8a9cf70a5c1498eae9cdb39d473f82a11cf539967368e651cea0a6473d4e6da5c639b41498e66a5c70a941488e849d371db43b38e9aa5c3184c36c86c49c7315342a5809b013e16ea130c09d0d4a098271ace3525c238e41558e7ea5c30adc1568e2e9c6b39ec71a82af1d5d219e46388668d2b39bc74382911cf91a4e34a85f70d25398610682011cc14b7e2ec92ba890f025c059447b890e11ec2b34d3d9a7a34fc2b352dd83a60ecc185860704b54b6e356825ca5b30f1c96bc7890f0e184a96ad2b10362126e0bc8022892b126c2a78494a5a710dc299863708a527b606289eca5a31aa435385baa59f163c0b249ed93d203244f652cd8b1e059a965c8970cd3234c44046678cd217b433352c98b8e14bc0c392c7910623343f252c58b86061c2ef92c38fc6234c44b52c1893e12d295fc4a309b54af60e681e3024618e429a52bb88b613623d0c7850f414ae67338e8104223a22370c6ab04c11b7e37086010dbd4ade3f688d50fad4ad62c88166a56705cc1ea839e82d31abc2dd416182d2154c0b043c1875e028412f43bf878216e41df52b1827205dc0d852af85c613f405680f2a55b17540b692a0a55705ec0d552a986c60f9c953c2f506914a962b08551254701fc24b52a187de4a7294fd29f06ee0d9c624529f947a0d8c513529d8262065294dc5c109f612d204cc095013216ea94cc60b0bf24a5e02281e2a52b040c1845293838a0762948c03f0169) (ReplayFast.packedGroup 6 0x15ac5b082b9179a150c2a0857306952ed62c88776869716441ba834b177e1d7409b8bd717d214843a485cf0a6a1de45f0848308f61a0c6fc84f917e10d2e1ed83750b860fbc9ad834b02122ee45da5419a7ea164415c8bcd16c250643ae85c302da0f6c3bb873b0e924e6c5f454198b22170c0b685d506ea0f6c5df92a126b61fb4084811511aa2ee442493fb17691ef600288930f79505e3148612a82b04ac0a645398a42173c29c540d826e4b3294ec5d507f24a7215cc2b9281a2c22582c5c9015a03dc0c78b03a6c21f32433c8670fb920be2e4882e910f227c4434afd960e2bf42eb8b610b16179416e8b030f4e2c12581c4dd27b2142c57f8b03160201bca0080ad10d203dc3e9c8530fa550365b08bcd06ea5032a09c14928234edc3e7487791aa21daa06c5cd281a175c9b681b5179a2d8416e941105e202e4a078f40a8232d849ec808927f202e4710940f815a2f82a06cbcd16c20dd49ed8bcd0b9a0ba45b082dd281a2f769ec80b91e8202b45ee87a717bd50365b080891d024fe6035806f140d4c6604c93de82a7074498c414982a6150c0a453db8b9a20ae2eb81b527b50ae658482b910564fd21a5c1e727f60d2c9ee884897b7167c2ca8188905720ac5b08bcd06ea2edc1638bda90572f3441593830386101c3ae813f27de0d741b081d30b221eac3bd8bf10cd61112415cbcd16c20f2c415837514222efc5dd8577021e04bc9fd814d22d34edc426482b879620aa5dcc521177120ae09985c316c20dd40bd85db105606c49fe91688a7f13bc2e185d1093e501c3e587d111aa231c43b889b098614fc2ef516992a62efc9fc9168905717445b083e5177e4ff45dd842103ce212442888d5113e20ac44e940b0bbe150c2a0834aa81713ec5f054098a3615bc08a873f0b8e14c2a03c0ad09ca03caa00c65f0af201bc22b84eb08e94fee16383ed08414fd65e692e197de4aee3d48bf2905f02b40c748178aa615943bb47518eb619ac3b94347888e14d215cd3f517e62c24a0082b90577070c9c142b9979a2d845f79401142205ec2e18785177e1d441e183c505e609245dd812f0aee0e042e882c707da079c1a3882b105e235446687d7112a205c0a8935305720aec03884dd017e1b1c25f8bd725be2f923a8cbcd0b8650045088b6107022efc097888102f6176c3c283e517761eac9fd81e717e206843a848818e761d245f487db821e4dc23a8cbe1025e15dc2e185d112a625543cd879d0d861b042d285cf17d2146c088814d0fae1f643ed88d511a62334415888111320d2c1a3852f26a61d44179843f09ba138439c8bd717ca4b8495d53fb96c22efc5dd81e7179a0b1c508838112a6501c17493faa80f04f40fa9088a80305ec4a987850266500420393ef0eba0f0c1e283610602501a8b4cbcd16c22eec17483ed22d150065b08bcd27fa2f845b08bcd177e0dac1749400a7fb0b1c5dd52fd8f364ff43bb4bb98e924bf216fc2df058e2ee2a03c09d00be3ac42228605004545a60f39168a80b2124a01c3db08414d7e2b8935e97b70ba45ed9401817202b47a053ffa2fa12bc79052b9a2d6089c95c53fd8d861b049da53fb8bb606a484293f980be07d29fbc10f02994fd65e687a917dd4fce3618612a7e34e7c0a653ef8bb604fc0bd81b0a7db05cc1ea810f03114fae0568186a7d31d14309435b822a171c39f936a86b30d642b2835aa7cf04ac9b853e5826e4f8e2c28162a72316a42d583c2a707176c9c1483b8bae4f6a416c4cd01a9168e2d585a327210e7e1a4839f105a234c41d53e18a3610fc29653df806e02da9eec8d510554f6e2c585e68a73161429c53d98bae14342c385e4a7af0c5c839487b918e21ea9eac06d02a14f4e0368e80a6bf04440a652a78bae4d7a3aac75506d24a9a9e8c2f525654f3e29285baa79b193434753cb8eba1dda9e4c6772786184a9d9c3e127654f1e2a3814aa78b01b40a553c38d821e0c3cc53bf8bb64efa9e0c5730a02177a9dfc40325554c9e29093268fef214c3fb53bda18643641959074a777233441753b991324ede46687daa76b1d6c3ac8612a7671e143ce5395a72a1fb29d8c03f0236006405d53af855e47e29d6c5210a714eae2908534a753227c44e53a78d3e1c3c9a353a582e60f440c453a3829a4e860c4939fa6c21f6295bc16d02564d640ca408ba56e0532044c089000e022a9cec5cd0f394e6e08a936aa73304449b5c51b26d54e5e2c88162a72b235444a53938bb610149c8c13f03554d9e2c89366a71f176c0da935ea6e315c428d9370a71b22749c5c89f10a14e263ae93878b1a1a0c3bd538581b6061a9c1c407027e4aaa9c0c5d726d94dfe22d8498a6fb17541f5817503294dee056806d1c314de623b937791024dd64698862a6d316449b45373822a0622441c8cd11054dc6298814d26df220446987d8a6db16249af536b8a62220c46687e503114da60d9813302c54d9e09b8162a6cb1d0c3a38612a6c7227c3fa536191a61f8a9afc5cd0bcd4d763f688d510914d6e0b692ad26b306249abc7ed11aa1f829aac5830eed4d4e2bb85dea6a305e40d541d9806a0762975c09725d54d3e32b86550acd4d3635586dca5a7073c32b92d28617181c305810706154d2e305860100b207e29a4c6290d194d1e31486c4a67f074499f53458dde1b329a1c00701694d06352933f812e)) (q (ReplayFast.packedGroup 6 0x4cd245dc1d11d2922de0e893349167071c99648a783a24c02451c20b1cc1227e1098e7a90a70744758425b839e096a0cbc5d5032d0bfe0e582fe83d7071c0f541e9838e07a2129c1c904a509560e48254888310cc22044438866110a261c5d3098514c628d85308a5b146c296419b8baa066a0c9c5d5032506662ea8198898f174c26344c18ba61302262c5d3098920a642988288fd3227c3f44835919620d23dcc8d10f71224e46888c890af234442b47f991a21fe2448c8d1116d21c646388709027231c40947d1918e1f42412c8cd10491efe46987be90db234c436482391a6208a3eac8d50fa903f646a80fc9073235441c4847908e2312447c84711652176423885c88b3224c22c47c791261f1a446c8c311b5210e4618842906f230c41b45f5919e17d23dac8cf0f69222e46788ba907b233c41e45f5914617d242fc8a70be9168644885a08fab22342d047bf911e16822a4c88b0a91116642f845881fb1f5407e40058f7e0012a1dc64303db071c0f65439826206562ea8194a86f15dc2efc5d10bbd50d61d99433a856181c12c943180324ca2a17c13303554a862ea92a0868f173c1a3542d8b222f8a9a8c5db26a14a5e0e79296a64307449904445839e1112975c1d125d509860e882609d1718e474546bd83a61af296dc1d125b54afe2ec92be8dc30744370444b886e112a228c43708a11ce62928738878307441e041e1839a07820eec1cd03b907ee0e781fa83fb073c0fe425983a209622f4c5d70bd1179e2eb85e68bcb175c2f241f9839e07e20fbc1cf03ed07d60e781f48a7b148429e45378a4214da29dc5210a75129e21d84a6889b10dc226444f886e113a26ac5d909a917ae2eb85ea88cb10e4232542b83a2096a12fc1d104bd09760e8825c89af176426b44d38bb2134a26cc5d909b1136e2ec84da861b074c186430983a60c22183c1d3060d4a560e99294a85304dc95a41af8bb606ba0d4c5db03514aae2ed92aa8357176c0d541ad8bb606b29f7c40727dd4d060e89340a663073c99852f783a24bda958c5db2561509e32d8774a7931ddc3ba87510eb24f220d8c5db0361117622e8566a84b064c2ce84c28243004c0905423825e4d4e2bb85d102a24ee49a947738b1a1a0c3b954218c061a321a3c5210e9a0d1aa0fc6490d2150767118f2104263dd2a0cc32d066a44c2a02c47f0acd2166203813f06b91f7e35d87df10b121ce44f8872a8071cec3ba537588ae4b04239937510d9500609b8164a7fb4ddc23853fba74205229fcc1b5270522762ea812b03290e0e2e3811127490ae65e68b6106ea2d845e6838305722f2c1e882df05e222725eec10902c5197e3c187810c250e0e1c1865f0b22160c5e68b61057216345ee4865919a2192297c51b02224e94963852ea71701c41c08bde97bb2f741c08a1097bb4fec5e54bb98d86500232fc65f26e20e0c5e682b916c22f745dc8bee97bb0dd45b04bb98d062f2c1e885c317c62efc5dc83e7274a1fa49c593fd08412ee6084811517722fa232fc65f17ba2f341e88b61057202241f182dd27f20ba47414bdd85722f2a32fcbcd16c20dd45b082b9179a197c5e583d117de175c2e685e527b6137458483eb17b91fd63fa938b084122761f191e08cbf0dd45e5865f07d22eea32fcbd707a2170c2e88bbb058e1084428889f113a4f021c1cbcd05722d841c1865ea5774e9457ecbd308410e0e1c1858725c11fae42987ea87072bf495d8bcb17de15fc1c193fb94222f5c5f4807117bf171c0888149273e4e9257ec58b25c1197e5e693fb0cbd1f8e46987e327d9197e5e68afd0cbe4aec5f78a0f8b9a507232fcb61179a2bf495d85db07062fbc2e685e5011202e432f8bdf141e01ac0568e208cbf02e45088bd7281e01c432f82dd1c521c8470f4bdd85ba2f742104afd979a4fec57e54018d82184a9fdd2e126e317349ec4afd979a4aec5eb8b6105722f345e5817317de175c2e685e527b613742858afd0baa0faca00941e86d70dac9fd4821919620829b6c7e5276e05229b5c5c70ada4daa5f1c75d0ef52f560568ef897a30b240f390848fdb03cc11080f08a6b146c297434b815a062a15cc2b903220d2c2eb87ed26da2f42223c535088e1b125e8cb61179a1fb415c834b0b9a0644a0e857f070628445f98be90256043c2e3873f26e10e0e1c18381141d1fb65e6834b05722d845e8837516c21fb41f88bba8fdb175c2e68bd505be162c2f28be30a0e1fb25f1c2df280613745eec84f118e1f445eb940f00de03da5eac5d70b1617342f2850b05ba0dd405c87ed07de2efca07875d0ef61c847a047ed82da1754a0288d50fda065c5d9c0c5018e2eca5e9d36110952f465f9834b0b16175c2e685e517a20bc45b08bcd05be0e0c5ee8b6107060b7c34987a717a6197c8f34bd189ba0ae45e6834b0b9a17545b093d90a162f445ea8be317be0b740638457093e5064a034bd181720d2c2e693d905722f340c88b6105ba50045e88bcf018e02b417480d51d85500616e806f17ca031ca0080f510ca23343e7541f97c62f7c16e80c7032e3abca03536d83764db2a0ec5d70376179aa0dc45708e9506626193f590ee1f2a9f5c5c927d50d2e1a58beea747160c5dc434b86960ae45e68b61274615dc50853a387b60dd42e1816d142204ac08793a286970d2c5f74df98b8e4daa1a5d3f52832) (q (ReplayFast.packedGroup 6 0x1742583c07f281911de23b8be895ff53fc2484afb87c2546a440c10f2a0d11de23b8a108faf4d840c54477979a22040db8a890b8e11dc088857117e24dc457d93950fae2c1c57f806d0e7e14c444487a306fe0522580c6c70e491f5e9b885cd025615c40888bd7270a01b439d814b27661f5c74d950a95f74dc42b881b729763ac457d8b0715fe04bc1b992b716013ac67589384a97717340db858928a22c249c2873b0ea21dd433b871b12a62554a5d53958ae204442c495210eba1cec9c3877b0cb61a145b0938516022bfc03584f726f122064408a10a64b4e54a79412580d6052208fc1250016047a340c7750d0a1a025f3c4fb015a1742440ca8902222f9c2e3888117de2fcc39f85310cd2225ca824eb18e7e2fca440ca8908ee2f9c5f881110b8e2fbc440875d270e3ac45eb4881951211dc5f38bf10222171c5df8eb1025e2f5c3418775264a2202758c06d118a140475855258b1a1a0c24855238c9a07f223bc47717d12ece004808288ef2f3423b8a890b8e06dc5088b0902224e140b6812b17662fcc3b4935f0fb24d84a078186aa4316249e55385825605b42b881110b8e4f04298887f11123a6c3f593850325547e11882eaa84b1ceca1254ed887e28225d9c12b02da15c408885cd0b8e5144a078be1030e232421f87e117ae3a6c2838bb3032511de5f4847729da2fbaa8ec85d000953c604e80229177027445d44779512171c5f386e5179a53c40de847717de14142ef551b880210aaa78d4f117dd5466314879aa9e3171c5088bbf0a0a044409794f3112e226433493b70a624d7c0a5873b06de01b43ba8b610d122f5a992c367177d2f0627f8bd688ef171c44b93610cd211dc5e0873b022a14c25e0c13f0eba10141b085c70eea1ddca8c858d140a546c0b983cb26e511de44c93b710ca225c3349361027e1d7420283610b8e0444298873b0eea1ddc32d858d2a32546c1e5818902e653c45e0932508ed546e326879b085618a4118868eaa3310141f093ef266210aaa8bc2cf01e94c96035806d16c24c945e055158d121462a89c6ab04b9544638f85e4aa1f169c2f2550daa021e6aa85cbcb02ea22741fb8bba9d63225c7588898aa13044ca83c36702995416a0594f2aa07025c12e55018e3a1dd25e7c4fb0a022f3aa7fc03d08a553f621d85baa9f70b9c21554f98196064aa7bc88f000953d603780f4a9e716fc2ef54f1978214045e354ef9d36225446254ed8f4a2fcaa75c3f9018a0662a74c3f7032d1a061bd8b608ceb19d4340861290bf217c42d8440a90f031ca4384c4a9cf1a243bd54e5818e03c2a71c0c703252f9ea718a0b0aee2f9aa71c5710ad6283273dc06b1cf51ff642e87fca9bb15b4a6e54e1a75a4eac3cc811929bf18cc22754dd887e045446454db89fa127c06381930fde1fcc436887b09721ba426254d9817e0f940d754d782da0652a6ac0c728a9534e2969449097553462e292c1289214b2a67c7e11d3621dca46d48d032553367b2832b1e25532ea0386ed0971532674d8196a98f18dc22554c58d0e143424c4fa5818e3e92a61c6c3089d52b62e78749295953060848164a97f04dc0b354bd88b6134aa5dc65f0f3152e62cd84b8a96f05b40c454b580861132a59c591295652c62b28162a95f010c31b8450a95b16449e454ab8b2252a6342877aa94f1dac86654a5a72a177aa51c3030e7152860568f84a93f19fc309549d80fe4b3aa4dc1330381526627d85dea92f15940b354958266059aa48d4910a61524e29a94918cd2523e44b85dea91b151c261548b87ea05d4a1c54898eb20c1aa43c59d0325521602c823ea907161c28685eaa9031734a3b547fa6c2061aa3ec7850f3d51ee9dc932ca6f310fc2e293790a6951e6021844e8fe34edc3f8545d8a1251729e3c6850ee911d622b80c708ea1fc29e0d3c10a6111d6432847488ef11dc23a852b278d51de2c385e6a8eb10f4084853682a3151c0a8547390e21f9a9ccd399029151c6041946f8026046aa36c87b0fe551ae3cf879d0b7618c435186c4a8d34b5424b54678b3a12d2a32d36f0291518e25086d709a551860bd81b0a6ef00e404148d38032046a43cc47726ee14b23f8c7f110f2234aa2fc58327461d2408493ab029610f42a3847289a34b4426884a6a8bb116c26a545b8ea2516632f879ca8af04bc1b98150a8ab115c2615453807a113246ac093017505060a088d4a8a316242f2544f8a9e1792a26c12b02da064aa25c78f0b7551264388884a7fb171421f93fd0a69511e2bf92a6a88b10f429b54438c6e113a758c66910ca4edc298814b0e76151c75854418b9a17a2a1fc59d098550f630e9292a84f194c0fe54258d661e6a1cbc3970fa94ade2e4811126be10fc95b47bd8f7a217aa11c5cd0b0e17929fbc57d27ed5066316844ea7834dbc0a5539b8b9615fc2f253998ed214c29a2c0490c764c4299ac49f09814cb62e19436a603160c3ba93ab275a19fc96452d58ac21dea964c047089d4b162e793aaa56f4dbc29a4eb1a84e11d274ac45b092139ee1b794229cc300e401e853680b7016c2b348db88b6124a46ac13b0045234e2e99424888f148422348d18b8e4e6a467c5d5256d23362e393989197176c96a48c98a364b222e8c5d12589231e320934484a309d412842df86665062168c2d105bd23162e893c083b3189c0ec48c3839e) (ReplayFast.packedGroup 6 0x27402f80d8a42b16443bd51cf864a0ca48a44293852647fc8ca82ad24290a4e1499283052e470a149c2930542473a949c02b25255926032805f09a9591e3529320ac8b188cb2287fb0d7559160179292ac87121498645ed8bda17c435d5641ac8241041979122ac830c6418b900e934b269c4d28022a0a31ccc1845015a02a414489a831d243558fe01b88d499a3334466384e719c5411e19483132225405680a9047065244a280ac31106264052b1ed63d06520c4c895563da2720c7490f4cc389f2330ab1dc4e309d23312661c4ed09fe330a668c4e109e63342b1cc5830b9e1d249d556378db2118426954e589ca5392a69c56d29a558d6080809b004512267a19117050e47da227c03d0c5a122422756338d4a18d436256318b9e114ab17c00d003602caae4c0b32c45399e31986370f3511c627984709caf399c10c820d044a395a733d5c9043e081c73355c9ab92396ab16d12105063d42b15c00b016958a6b1491b72286098c8fa5629ac52099413b910aac534474135918eac4f589c8a18f7504f247d2b13d6271e9609dc78a5627850609f488e56258f4a2a9a5caca7917462e745ca84fb022a5242b11d6232c4a46641418f2aac4b09ac1368f54ac47440489282711e115886b10914104da3dcab10c27104d63c4ab0fd1b51e6a0a0c884561d8b9e1d3aaf6d61d2bda3cbc1378f0cabdb09d4af6561d9eee451413691b8ac37586c13882832219586e79c826b1e2d586613a926cac2f002400c811cac2b081c1069116ac27067404d80ceac2300745e1c00f017529fe53f80ad1785583eb079611238209c47bf561184e60a24798560fa4ba46c413a8f6eac1b056c040560b8c6a078235bc6fb0c2e1ada4d7c9bd133a13a44d754918ad65242b04c76d1ebd581e3b691a2a37f46fc1cc838d236d46fe92d8393237d58163e988a0ac0706cc0d553258ad64c92b00c3d511a157fe05680f69293251c17a8948abfb1c4c36255fb8622468aafcc3df120957de0dc92a6abdf02acaf748298e7e20a2afad5190d1957ce0889424abe33bac1358ee6abdf02bc5584aa5815e2a92af6c28722091f5e3eb87eeabd702ac55b55e98d564cfaaf3c2f51ea5579606e80eb294a064aaf1d133248e5786abe8f60abbf098c13482672246487cabe8f52abbb026494840d78b9e1d3406b93aaabb747fc1cc91deabb347448f183992309575e1bf857d021e505405587d92bab4d840c255d38bbe5746961818aa91f4d84a474829a8120454444882906750afe12582beab9f44448ad82692241573678d915b05024482ae5c2e7085d01d603d80750045572610990f4857f0afc87f55c7a18a0c4483b55c5846a0772ae1c6ab28555706ae095c304de09b47ad55c3a25609d478455c1a33e44041438f2aab7f04bcab7c5772add56eeadd95bf23b6098c89555bf84d209bc88955bd8032048aaddd19f230609ec88055b9813256deac080b2ab6b56d4adb912f065a4032adbc32b0652412aadad22120820cd489155b386563d7291ad5b3246a1da490e55b38eda1d9c9104f599ea61db47ac55afab5e3c241318f3eab6315bc1ad55af84da099c88955ad9e56460cad5c279220156a631a81deab4f00fc091418f8b9202c40c64185830a165c0c755a58c921d8aad1c5cf0d861d343cc55a18b26177aacfc6872729567602188d4ab3722c433155998e5a13343925597808a14f2acac045009214daa94d529112d51fe3f780ad0b9251faac9c57d029956369d5958d275956460bd81bcab1f4eb49d581032b1b011c08d45a98b5216ac1e2558ba69e07f2ac4c0ad09ee03c2ac3c4a3004556162db81b0a1230a6c84855838c021a2aac0c03f008614daabfc65f0f3d126e09c81af035a04f424d557d80825482abdc09301a551eea3d935ea6a714049a94471887e115c2df8470aaf3100c0bd83c2aaef181c3a7413982ee04e40d55575880606b2a12c56b0b8e13ec05685df0ba2225c2ce886d0cd212e4a128530904f502408a83d505ea209aab9c279050e40eaab8c7c7116155be08785c327e34fc49f6556d899a1452ab5c09727bd55a61618f4290631e9452c47558eaa20c4a4554c58b0e5312ab3c785078555960be8308aac71cdc184556180da0522aafc0ad1d9d022e088857102da022aaaec0ad29a111c696094d110de21943b384708fb7171c09787daaab715f403694568eab04c43aa53638c0e1b12418d3631061534e2e2843f29a51d561fa8754811704c40459438aab314c4413c8270671555eaa195559ea209b48ca55538496441c8c482791e6155461f9824b233555368ca8767231d552eaa5954f2a9a461c1418f28aa9f098c13c82771e5d5536135826d1e85552eaa291171e0e09c487f5545aa8a3c1413e9104aa93098c13d82772371551e135826f23ed551613382651e19550e13182791e7955068fd8f5104e24652090c007024154fe022953d8c724c42a9dcc652a72302c1fa8b14aa730fe41f98b2caa6f0fd485c53e78b7e4f9aa9ac12b01162272a99c7810f3d4d4e0369352aa631714298448b891611f42b3552f8b7e14c2a96c12b011554aea8c865eaa5321b425c55198c565462a93c7a516b9548631a9310aa1704bc0a65507887e14d2a82c3c325b60efaa5dc00904b9221e28585e8904f221c413540d85ca202c40d539588b6142424c4eb18aea)))) (q (q (ReplayFast.packedGroup 6 0x7e4031835c88bf117c97753638bf64d8ab96d2f70b7512ee352825e896f12dc2c984baae57322c1fa8c60ae53478418c91d0ae4f15442a9835ea833120ca0c5725818a0b3c07957238aa2154c1ae407988be01e424b572194a610fc521571fae3e4332b3fc6392cfd5c7e80281471ca55c761ac836102764ca292ad1e924a21bcc92a571b84960a2ab42c6372d095c6609594e286a30c44824434f86a20d3c2b357178a9a16eab8ac6310c6614f2b89c82506755c4631c81e0ae1f322c1fb8c36ab37176422d92ee886b10d4acd5485a90a091ab86c3f711395c2e21c843b09a626c2b84c55125fd5216a428082ae0f031416180f2ae0b0164042570389ae136c22d8518aaef17e4abb5701818a065a1d0c24b0741111e2c08446adff0fbc1f58c42ac1b583459656fd800e0024067537f8b0e141c9bf42d185a20b5c5b0546d893e031c0c9946d098552e62ca94b8adf7447ca759190adf35be48e0922f07264972b7cd6f923720e348cf56f987320e3c91356f784be17e498856f58872148c2b356f3a69218a4b3955cfab9e5bcc13d826323995bce909826f23294a3e907928f04d2472ab78cf510a563b528e2d6f10502099c8e256f1a40209d48c556efa3ca3f1425f91eaaddb17e43008690a9631544a5856ebab52077c31c8798add33b8c768827b1da95b9e0e981cf06bd5b96994835eac8b47c48fd852b206958361f5960cac771264249862d08a54de602a80370109243e28d85c50f7d240e48789110045240648189010045248627a865d26f1247e48f89210045541e2e29506ac1b0f9c590554f850e591253fd5ef14fd0d2e2e4834a910304bc44044d18b4e13429bcc56d26f14ff62b693fc99a3330c668554789da58eaaa2c0392c1952462df9490a39f0cb48e754eb84c6551aa5bd54f2a89515e09894ea8a3f15f4a2b44598b8652da07ec51f01f910d621a8458873b18dc1ce56038266580ab71c09725f1571601d95c483b3027412c41c5838a076297ac1d325e9524e2b585bf29255b7e09996de88a315fc22855f78b1657dab70c5cd28a10d1e2c08346ab0f136426b84632b0d5b7e0d993bea5df148497744d1813e1342b6ec17b0351545e0369516adb70fd41fb8958a2b7456cb6d8327066244e2b6dd24124f20cac8a2515ba4ae456c1919278adb315fc2e593aaadaf2444486890b015e534a944d28724061bb494456d5ab6a4154188901aada71b7426d56d1846a0782b67c71f0bd15ade2dc879e9caf1b244b348a39cae5adc45190fb042e39c2b10c4370872163c24b561fac42587ab66c2e70d0a0912b65c2e708615b260ea95ed050a586a1dbc3b70b755b1e3b6910aad8b0c44b61d6c1235a09ec8c256c184c609bc8f456bf8fd60632b5ec56d11a14a8e2c7843708721a1c95149a3a3e23f6414a91b293331374a9289a309c213cc4cc49a39346139c4cb55298b82138424f952929e55aee4ca87a913a15ae67a08f6904d23cb2b5bce571d124474102916aaa4b10dc21c9524ad5f08dcb4056a1ad421eac309969d2d5d5ad62c8852308721d7409b8566ad6304cc9cb56af8c26265421b89d1123258e42e189bb022a5abca79889726c25ac44c296b387aa05cc0c456b187c250944d656af89f226b2996d32d25864fb2b56c113021e2442992d32503295a961ed96a4ad5710dcb1c56a9ab2216eab53c58d29cd5a9608a85c726b55a8e11b8774ad43270c309569f858a4642b4ec7a513853a564d689a1087e26ea2cfc5091d2911462e58536873b14cc228439b873a167c1cd549f8ce6527a466c57111995a6e32386a70c255a6604e9512acdb056cb364d95ad3236546e082771b0936561328d94ad33376c6c4826b1b695a5e0039695802202dab48c0432a7318cc2294de58bb63794b48953907ee310ab49c23b05d5369e32682290c5e07846a7c00703f1347e6a782831a3d352e6a582831b4d5a462ed8de52a722c82b43c25928560024b435671ace234ec69582851a915a3e04b8152913f071c44f568d8c020972b45c1d104be18240114d9584c63652b44c0412c155a1e2fc81e0ad0b010c2295683812e0962b40c62f2cff01040f04e0b9b32156e2ad855d0abe15347058d3cacfb375c1408dfeacf759e46998d3b04ee34aab3cd6791b1209f46ca567984f20a0c6ed489d82ea2272238c57908e159de31782392ceb00ec0f05671ace20a1c1418e06ace7180436256719b2a0a246d24e0b850e382a178c23b0e420bc2b37c71d05e159b62eb85db0379597624680849a9b031c6a642518c420942b2dc69b04a54a0e32981f69ab730f46aacc3b0f4a30da68ac1ff1aaa353c10e821b1ab6357468a4e0d80be07d2612c5d90bb62c4c0638c249bcb176c58b965d17fd377602c81f89b9b01640fa4d5d80b2355e32681f89aa7191c0fc4d5195f20fe45bc4397872e354415b8dcc872f0ab41558d5c853f0a7c1cb82a11aa50e5e6ab8ddc853f3574706829f1bc90e561ca83969b630144b2d4d53856e0acc6a992831b5d355e151829d1aae4a0c6d8566b8ca607e2b34c34303d1599e02881ecaccb17642ed80d4acc7123428b56618bb21b7ab2fc053056a596ab2ec3f51819596e32281eaacb317642ed9657962e59560638c28aca71aac32986e2aca3027437054f38ad653cab27c6632c9b223c403564b8ca61112941c5d90bb6) (q (ReplayFast.packedGroup 6 0x37ee6fd87691c25512e3cb944ab0934eb4c23c733060d066e0ba813107ea066a9f4c5cf2b464fa43cc58458c2e190c23786fd0cc5610e30d889f0882215c400584181ce3932c1fd409022a22243f58184afe70154041800901a5122624497f2889316042245669841259a2c1ec6ad04bd4886c1e912f24560c8c910583db07a45241889244b07b0c3c18b913ab0770f4c1259198b073075c1b29072b06f15442b08bd70d06167c28484990eea60d601e86370e92114aaf3c307015a579abf2c75b0eb2184c9b297e4b0671a9435083c488c7134c26b8463019d60c600881f8b05f014c14d81eab05b01641158086b057445489b820d21ed60a6807832122751226c14848904ee09e47bb4489b0523d341418488b0530a14143827b1e855fcec1497f31e0e0a2424457f384fe5fcac14d11f1e2e09f48a2582788260de494f58258d5a50aac11c10f119d608609981b32599523643b8e9b2919607e9fa9406ae435c84525581d8202046abc9c4fb294a515a0ccc8950331532e24f84e5018e1724056816d03265e4c3f787f310da1f44a65581b826606d40d747b9874e0962054c4331002215c3dc80a908814cae005800907524cac12f5819804e185c259981788da1102c0ac3b30dc15f86bf08c950a0632dac09d04d20aa0cc48075811822a0f7c76d580f8b9e1d249d9560182e65802c06c6af04b9602e02c822f03f14bbe1ac86030ebe4bbac04c3e5032d5b9e09b875d2dcd601e1b18420b00b1a0ca1657d398fa0fac65656ff8f56341ab06c7ab191906660cc81970a865f4a263c8771d36131aa7ac2dd29e954beb7f960c89a316dc26855078ad654baa51c75f29454bce2b69506a5e30d341d992f125e6097aa2fc5cf28bd56e629095b8a9c3173ca7048798ada21e295bc571256d4f062b893c0a6eb137c9ba52ffa5fe1dea43dc5730a02031c43d58018b066002c01c689092d60063a493caa5ab153c96a4c27818e031461357ff8ca64d32bfec3ef18bd5e4e063979309895fee11882ee90f7115c43d46778cee1de2bfcc4ef287d5fde0899490afeb1a0c3ba57f385023c32704c75b0ef5352e6a58e08971b01b45c657f18c5e1f02bf7c6710ef55fb61d28360afd70c041ae57e980da2e4a7e4cec901ce3f22bdfc5270a4a0c22649cc932f7e325a649c4ff19255f9e00b801d0872033c26a57e58cee1dd2a1fc8771d36031c0cc81970a8e50fabf1c37f06d2288abb2c0c52ec919b633c866cab4315d4ad04c3f87ee30fa336c66d0c2553f629194fcafc314042828c96afbf0b5c16e8b60afbb1a1c24857db86e6310abecc8571155131e06384c6a90f07c4b8e44c7a90e151c2635517818a545aa74c17529d156861bf94148a5b1cfc296487b8fe63a6c43d88952b42130abebd64707895f5627785c10bbe225474d88772fa152662e09498a79f184c96b93ceafa7165c2ef57d1893e5236063948ca9d30314a7457cf8f3e1e74361874ea7cf044c9f34b75870e0dcc5ba57bf89fe5efa649c4ed192511862308566831f0f7c0c757cd8796063c5e657cba5861162a4bc551292d5f261eb8bccaf8f044429857c5801a007c08d57c387ae5e12be0d3ad0a7a160498657bf89ce32a2bdec00b0bf64ca2bddc1032f73011409157b7887e26a21cec04707395ed614390aeaf6704ac52557b1908e201aa21c53728864eb2bd7c04503b95eb644888bcae7b5cf451657ab87de2aaabd4c13107de0662bd3c27f09715e960b6810f2a695e8e3a294a2af43082c6d8579f82262b9abcec1d303a20efabcdce6708a55e660229710af2f115c26f8472af2b18cc31893aaaf2721f43fb8192af234e7ca0a578f8d4a0f02bc6c6b32d7209d41409184af170154011578997a6062abc3c0ad087e23222c9c59303155e162e480b1031517562ea8196af0717f401157818156062abbfc05f019d11262248e612b025654025577d82124f92bbdc3852a695326a648848aeb310f4bac54cf818e127ca67818aaef30b745364df98ade1cfc0b6811507b637e2296c43f0a595dde3e98888aeeb127cbb0452d8ade17142965773893e1efa22ec76108b95dc616e8ba2aedf39840b2576d8c66112aa4ec1372939286606280c714315dae285939a90eb13f405788750f7d2fae2c38beaaed321d425c57678d5e129a960c4e525815d9616580f2aec7498c2598f72aec3139426154d589ee127ca6a53278afe4c9a22dc58708b6141c249575f8a162f9243ac0f30fa621d2baec7cb01e95d6e21e84b6924301b4490575982121142babc57f2b025cba57fc50708b6161c57f937eaeab21b43df546d8f4621d23dfc4fd015e1ad425c45d59d5e03ca2a2c5d5093e031c272946d032615143df87ee97d7141c2f2468b8c521a2a5dbcbeb059a0b645db4beb98660b045f5575387e230da3a6c74d27592fee1f883ef17f55d4664583eb19755d3e922832f22755906b209131242e0c74826574d83fa118432984da8ec7181430687632de95d2e2fe86050d154a5e11e9297048d5b4e30284390c1210ecb695749882210b2ba3c0932e855d1609b8360ae870154067574186c20d643af9328ae7f01bc4fe573d887e28baa08d41101e95cee31892bcae730114a90569f84961ad4b4f57378126033ab9ac10326515cce2ff860b0d8902666ca8098ae63522c5bc572f8afe4c9ca218450a5df) (ReplayFast.packedGroup 6 0x645e05580af15b16456c8a9916b23b43ac23690e2b22f02bc2e797c10f8218ec1a393ab2c7233242c2806d14916456c8a990fb21e645ac8dd09f04e2434ac8cd09904e2430ac8bc7c10c5e18d4a53590f84ea428c3e0862f321d64562e797c0b2271dac84c54a7a1e2529c8755911b222428413890d4b2230a2413a909ab217642c867876d21d9642e3b487672195642605c90ab321a642401d990b04ce039c723590fa1321dac84f590b817242acc859907321e1e4c780590f817242acc8699070c6a1f04767832d1de16436c868eeb04c63b9ac86c27904ce41b2c85d90b04fa099c84d590b9de609947755909aa42641a855c0b9320e4254776827121521e5c776826d20de09c485487930c6a1f047fb95212166565c02490ab15a714ac05580af15a5641ec8180b92ef564161d687372651640ec81828104ea4252c81d0a104ce42bac80c0af13b95dee7768efd04d23baa1e7cadb079e2d14bbd8a4b0f521e9c6768cf10b9a162c2f2990109ba142c6738be10b27031c0b680ab05ae03cc3e587cd291a4d842c9590187ba2f82bbdc3cf168a05b42be810f2ef60fc461043cfb2022f84c818a4b15b6043c1ed8385015606143f293b7079e0522c81d3db32031ea467643cf80da1e9c1e754e7a2d210821e7cccb26e233c21d0c3cf074151a62c385072a1e52f23fec58d28d1189e2c6875d29cd071631384430ffa0712c7fd3310ee963f602f80d2ab2f0124acb58fb838607040999460b1f3171c08883eb07a2233ac7bc06d09d603c2c7ac7d301e5632e16198cab1e70f741608420b1e3044429a58ef8b9e4e8c3a496390f32011ca6f5529816254a2c76c5c72f8d63ae087936da6da0612c74c0ad2fa21f2ca7253bf836e4efc2a998e2830f171c0888186b1cf2c0c0c258e5815a06141e59424b1c706dc95354b5adb24c9c02385cb0afe52d42f258e189ba4e6ac6fc5c9015a4b02c6ec3db0309636e2e785bab1b3162c2e685e50e9258e49d18119296b50643ba50df9d36535a77cc467087e13dc77c94b521bd635e08a950682fb0efc0be83c4b1ab00ec0b0417d82fa4142bb2d7011d5e5d92a67c16d015a1394a6758d3afa21f82c68d4e909f65292c67c56b11a163361408ea4b19702ac07b570187e25c02c64c58d0d1d631e2c68498b18b133436f58c396fe0fdc57c5439826650e2c60c56708fe059ac5fc1d3039e0d62c5ec2b316e1605e30d98168003191434e82a9000162ee0f5964d0cc1607e24f981f09853fa67f48e3708da3f9ac5cc4f329e55efebdf85bab16f01fc9664071870204440389464b16b4bdc352933d04bd62ce1f783eb188162c624e87beb15f0c4491c58ad8a4a4ca2c55c23b02c162a61658c3885a30b445e682d305b62e1a09ac09f01a5016e09a805a97ef2fdc8374c0184ea43fa5fbd09504da3bb2586cc01161a0fd45fb44c987320a941a28bf4894f4b4426484a6b14f2d3c3648b5cb14b17342f258a38eba52aac50c4f71c4d627e2e6883aa6731a3c346875d267153aec4f954929d6461ac4fd117228a09a4882589d8b06173c32452758eda49d2c4dc21b041e43e2c09c6470d3e5a82ba7d1790406450216fd81305be5d3ac4cc3312245625e18d9220b12b625418a832b22496256898831f242d624e11b9306a4eb1da493a487989ee10fc43c53738b8e4dca874c1b521d162462c894e6b11f0f6c2e1935ab11b068406a588b906e22bac44c0290c3211b429584432fb35f64332588787524ca2c42c29d0d9d55d60db9574adbb04cc0da96dcb1071d741ae5881a6ce50a401c8122b0ff10041f0987d837a10b2c3dc2e708896146c2881aeb0f306dc9c0587782460592c3ac6d70a2161ce3ae8137176a4854a55836106ba19ac0fc80130d79618627c85deb03705cc1eb83a0a87306d42c594393035510e03281f8a87358d40d546498f3a1dd43bb86490cbd4fc6087837727e11fd61b187f5287139867309442ae5f172c730972eaf9318a43ba485f8866217a75bc3d12f9122ce75b88b2ae2b5c5429e93ad0b0251e2c2fc64d08895cfeb9f8ffd21b20cb4861573fae7e3fec1939006ae7f0c9419990ce971b5cfc0358b8cae7f5cfc52052d3895611ac22050ef8906112a874c58b0bd542c6c30985d30be1e9465d40638c9a4b4c0fd80630acd424638e93489f4f43a485890911f4d43a687482a3056a4212874cfa1053a3e72873d0e70dea1c0487750e7a1d21ba48734095816602540d4587180220024042561ba1520804845522bb0e248acb0d8331062e412ac38d87130e645241909124b0e70c64199912eb0e34034808831b2035586e9159043063e4172915c335065e0c7491555ed80220024040513fabda586c14482731e09094e8f8913f040245da000c1eb0002094aa85c36d2a154f562bd93d4b0df170427d9436b0db0154abd586b9ff64cbc85a5869837220eaa32d46525e55f4643b8e9b02da5f42c33c58d0b121462c32c4a109b5618e009801901a561866608d0f0f563432c2fccbf30bb1e9c3d48d0aad7f5afc444585b82020602b4ed69d13796156c2a8bac831b12e4a39818ca91f15d42e1948f08b161665d69857974e61563d28baaac0b58140795853848e08fc02c81fcb0a31644b1ac16702c6015401c9634af070734bc181e0b09f18bc0f0584d836610bac25c0ab2ba5384e29385210245))) (q (ReplayFast.packedGroup 6 0x13c13a854904523ba40858f9c8a934f3421a80fd03fe188402782750d363b9c7cd906b00be438cabd85490882216c458876d0cc9152625e8f9b0c4212ac35a90790cc61334454907f11161b2a21ac1ff086a013c13a93cd249a3ae42a482290b3302e4773454981723ba228ec4c51c8a08a472144c5845e08d483544358c422004a53880681fb07fc07e87c5009e09d413493cd069210d4254d06f1dda3e8401d88d481fb07fc02782750d3609a40e493cd049a0a9c15482a501fa0d248558435846a3b9cb1f8f9a8693390c70c8e2d0217010446a40fd8c4210cc0288349115222ac45887bb0bea1ed442b87c72cce14749699817088601cc09782fd0eae1ad42548571021603cc3e587d110ee03f42628599086a15221a4c0510c4210cc3328663308a1ad4c0b885f10aa21743a987bb0f6a1f24b338073025e0bf41b980f306924eec3e74615809e09a413993cd0d6643949a390a9008218540ff8235046e08a472690d321161f1415388d51f451f16321846d005a1884c21889f0d6a593a30ac6b3279a1854872404fa1324f3483686b3009e1f1485181dd008a0cb47fa46159a3a4d1a027c1ff0c2a4274310804f08ce4f3483686b31d721f14c4995c50452428c84f8e4721061dac32197d90cca622477588ab1fea0104c874eb98d66641a30fc033263918569e6934520d9013e9e6906d1d721acc9e6906d1f3e013c84a81ff046e427c30b82292106190c723846d087a42643e290a30c3e1dac02286150cca3bacc88c8ab321f215cc875095a79a41b4bd793cd20da1edcc92463b80a2190c10981ec8c3f648c7fa404fa79a41b435999032ef601040ee93cd20da1accc81977b00824254a9e90a30c3e3e7c72381ff009e1f04317863b213e427423686ff321e216c45899130ccd643e016846d088614a409180192521013e9e6906d1f3e391c7fa804f1d734c3484e404f805207fc9e6906d0d66640cbbd80411d7221743e49099028e013c236909f2da318bc9874eb980524f3483686b332065dec020953d2146187c98e846d1d72427a7cfd3cd20da1acc01d9677213e185cb689903212a5dec37f953d214664040ff822b21064264321876b0cc222a43dd982f1f3d640601d81dcada34f34ae2906ca79b09bc14380b91dd543c611893cc809f01cc0278f9f91aa3e7a871d07304de42623e2c7b72a7e18e4a9e930f03fe0094024803b0f8a640c878989304525b44850900521c66474875971f211e072404784330c86014403987c30f761ed4b3380fb067a39bc85f56d184ea3fd484e909f2132420c2369819028e014442e87c900e51f160ff8ecf2ef63bf477b8e19312608a43108efb1dd23bc4236864300a2051c03987c50f92529e42b888f08821ad43315347b2223bcc77582731df94396836907d04e641d2863c71d268d0c2e32198ba8307060c185826d148a0a1c850879321ca428a0c1c1833212431cae290f19ca609d472350c78306642431a8d7503be08dc86399090c6a35d40c18e4704e21e4c72650c79c9639443b690e09aeb00ecb68430b830664245228e4320da35d46bb827520fa431c83d871d0c5208ec362966f0f2e4c6c1f08423061657bc83b839920e1431e32d8275294e41f20c1d90903062914878827504da431c83e56f3804e12b4c0b50c7a18e41eca53c793294e4202863c06720e61e4c8408769218e645c40b96f301d241e2b79d3810e3a619c28c8167090658e408f50c7a0e6019c8638ff0aae30eac18550f1830641b414390a1148a1e4c87854a78ece4382878d0a3030641b4872c32b213143863ba9916948b2914836828321352916138826d20e9060e52299112e72060c1388a4500ce3ff4c8c90c782c264a2522c183218e645498499090c2a29143c998930ee9291613a87652612009c03390e3148a624c3db971f21d664740ff82290c36423c321805115a71994ab88072948b09d4802930921c62b4c8784183b22a4c24c8481830c2b54fc3e086150c6a643a0c1d09903066454984909d218e1d9403399091fea05840a390e10f26291485150e1a612427485099210c42624c3db81ff04525f620c1d9112e72646484d80671fea05840c150c7b22a019cc8494a7218e438484d90e5214654fc7fa81613232060e0c181473201439686390993212529c86396f3213e1dacc8b50e1a6124274b79909f0c6a019c3e087931fea058484c90a30a56051c3b58a50a18f6424a5396f30c6a6454984806704e2647cc9590e521c21f048008161218e051c3b5992cb23f6424b798793322e647c869592ba94e6454b9c992ab25f5934332592bb256401c7fd8769322d5bce38e82372de564b60578a48b257019c5698161219e64a60a39927815e02ac4ee4a458a5602bc522592180ce05848508ff52146426484e8147096614ac52254a7b2126454c909893324e185431d94a7321f624c0138045321e07740ff82292fb209d487590e3323a423c32186651156215c0578440afb3428484f909d2106606423686432fb1529e03394a6b24f624c03387c126220124a53d4a704ea64967fa90a332470cb484c54a782c2529c878971f21c640142958a50b24354fc745992104ea43348028313217d64867fa90990626425ac8ad909322a1d24c8b99213126648c13a909f0eda4262c91d0eb0eda4332c90c7933126646cc8fc76d3231) (q (ReplayFast.packedGroup 6 0x16449c386830ac21dd424898350931079e0f3940b17dd079e5f092e1179a2fbc2e081e707960f845448bf3179615d40b985df25860d2a0f3cbef25c22f340458bf30aea392c5df81e703662a247248b0883cf2fbc5f9857525c22f340f384309c972fbc9708bcd17762fcc2ba85c10116177c45087d3151202e40568e4b03662c2406298d101e62f2c15e8afa9c974b845e6964f1de60f545e54e49a53a2eea1b8c48d0a31079e19e8bef011639245f982e717762d840f38e7b06e25d24725806700de60845eb416982d20f227d0c35f046635725f6c13706be10044014a0d8e664a5243dd08d043a41aa0ccc0c710f65fe40cc466b8eb619ac3bd477d8aca4a9403f877d259d208ec1b93868f8b0b9ca5593c70d0a1d6ca9f98528a3b208c3ec408b81162f34508851d17d22a24088811f06ee1a060e18ffa8a3b4b84b1c843717de1eac4a995fd17e1022e2098681011611dc29085cf0a3a1e141f0980f0f3e392450886c11f422eec58487c507f22fb41b38a0c9f43176c201817b0b760f14051825c8f8b1a045088367177615dc58483f90f8914763408bef0a3a28422ccc5cf0a4258e43a493a30eea4d5421b862d008e5f142ae875b0eb26074309865f0b31022e5f78a1101160f84340851d95122f2c1b7c3672b7d022e340836f142210b41f2851d06ce3e84c07840317d22c240458a889f430d9c19e8bcb05ea61aa1b7c4310d020cf47248a1105ce2d841b78bbb00d6079c725ce4b1b9a4222340c681177d3916218842d2d9654342018b6120da611c1bd8a03a16a4f5c861468197de1a045848413080a04fc50184772c9e04e421781af2e824cc402f8bc903f20b9c72498830d7a1dd25e4c6030ec2281e994835c9407173c5018a1115122f2c2e18fa117c1280e202878527de0f840bd97d70f3d227601c94708d032fbc0c88bbf0d022fa4c008bbb113a61fc5e5489d87ee28445f9857703220dfc3e2ce4515111a0620985290b7e11dcb2786811c922f2c508889d07961f1450395070e764f2c2c68bc1265a2a2244ec42d07ca593c5e581750256227499287ef0cd2280c39d93cb0b1a2f065e08bf0940716fc2b593c08d03104c29484772c9e16fc2b586811422280c2188bbb17921cec5e585bf0ad65c343f7866927835f1c5444bc98f361c745f0990b31a22f22501c4130a5211dc1e58a89023e1f140b68ffb119a1da45f94681882614a423b8a030796047c50887c5140e541c39d8680940f22243f5845915111a063408ffa940b20e49594a03a712104c29484772c9e16fc21896cb2a1a2d8439d93c11406281450394ef29d14f062df812b00d6044c9e0564f87c2100421655fd8b9e160c3a493c8904f1cfc1b48826aa9f044c1b3986a950310fc54054e786ee3fea3e2c5290f8953261b390b4a94b1704bc9529d8b8605b4a52929ca94f0db4097945b87064e7c9af5411805a605a9e6c2cf015a17529ddd4e727a94e368b8821922c94c76c4d8e6aa5a7150c2ef524da2ce3f1c1539186a1db10fc9ba50e5825e4f52871c11328c942f6a618798a16716343419394a15b15dc44050abac721d242e78e6728b539ee5f085c12f2639ec58496df1421126e0fb8e0d03ea1814003849aa12b0074010818129f9424e28494bca10f0f541ad507f80de21e273dc4fb1cf521e62e28878a0db56a43db879a9f4313ec9964f9f80d64fea7cec1b716113e6ea6484209dd3170c087817307aa4fea0a7d36f029d3af6257954e9d731724a674e5580da63a2728c7a717e528365068a850afa3912724cbf317e21e945f74e45821e2c24721c16d2a6938b60dd9446941f10849c694f2873f15041cf485f8596032442dc457303d1f2603693d505960324a0847c58226043c54147578b82177a3a9c5c9304518562c48a0e8b334c6c3cc454989ce53ca28ec10902264e8c5f444638d3e57f2027c1a50136118c06a4025a79a013c13a80250b311316321821100a60a9cc5d4025804a013c13a934501723bda21ac147005201ca012d3cd086a131403380250c2a013c13a82690a3a42b477d80412a7a15243e085fb1a3a08a43a990cb217a0c54876475382064a54b9a811b074a525cba24549808254f487690cb065a400a28ec04f04ea1accb6898932ef51316012804f04ea09a42a484c51c923864b578e50898b59dc05c8efa895316149d54025a79a013c13a80250b3103f6a589214804b0094236804f04ea1accc8395c501723862012c04f04ea09a49e6802501fa41bc68e8eec81fb009430a804f0a9209d407e8d1d03ba57140ef80071c3217dc0fc8ee90693084c3e240fd84ea34741a480fd1de90d2615282ad05563ba477f964b1d7903f621182e8804b013c13a93cd01fa009401685990952147432181ff0c4209d411a953d1c960d2472a924d0ed664ba254c1ff0c4209d4134906f1c9254f411584a921664214853876b0c8664bc92640fd809e09d413493cd01fa190c262906f1dda4214020822b2a7a429c859832d062a4c3c7fb90a50bf6040c94a83530246046c2c28166898b03f4321804f04ea4f3426285490452422477480412a7a424c1968315261e3fcc84385fb02064a54091811b0b0a52fa2a4d3cd086b013c13a859881fb07fc310804f04ea09a49e6843501fa41bc77684a900820d24a9e90a721661dacc44866532223fda07ec43501fa) (ReplayFast.packedGroup 6 0x30f4b1c874926aa1dd42cc844f292d29b60a78c3b1862209c61b85050b7e15ac2018c0d080a2ffc1f285df112a225c41c9361153e28561ea93d1022a2f6a4abd91b1df5209ea408c1912ae209c61095f71442232454f4957a88e30c2413c4031819053e2018405104e06dca41944712ae2fd46018c05181229b450a812f00da29f42c48c0b06e6053a53ecc05288e30242e29483180610fc2b685eb151a142c0569375180d29b6602944718121714a418c03087e15b409990e90b162a342858167015a301c0339374829f29b42b6814f25e529b60888a8c942f024c9a1957a93e72a44549843f152d255e41395f712ad27567a08f0b04c63cb24abc827036e511ca41938131c6173444385690bd213744ab8a2092b721c425a4957953e30c40b98c19022201b4bc38c1f10c6306a464c1730af610fc46448fd91fa27cc0368b6691fb01ac0378a16904f30dc41381b3080610144ab4827880630344ad88fd0266100c2028bff153e30f41b4882705ea42d4618932f27c5256e201840512b330dc4abca2117fe256454f48fd986e2a7c47e89d512b6255c2028f9d14423ff41eb8e4493ab5b2c099859102ce5ac421880392a1a1d24091801302ee02140d4986312bb1424724495b82125ac40878a2092af23f4201895d12b62d8c604895702120444b588a1492af25744ad8b631812509460248fd88060f2c47e895d12b62a342e195fd18122ebc08a80ab030a1f949b08883112e541c462873b2fea300a47ec9570806101447e88ff151657f417a8a9714da553c4ea4a6d94fa10145458423026616440b396b10f8a00e40ee8a6d06ca3e6e0eb82d32229255e20184051f365ac44ab895914413e6e7cd8f9d8b32047a7cdc405080604cc2c8816700722ffc4b289672bfa4cbc0918bbb05ea006405580b31ddd3e3e342872496c7160c8554a138f4a30ea4acc12f06ce55bc6064957942615dc4ac89572bfa2a2c5fc811f021e58047fd873b06f64f1c5b14e8d8042048a73dc8830a61395660c8c2909ce30da728ce5f041643e2725d63d20a52fc6a82825d0c0e0c225f7c23d2a46091a5f4d3b7129d2f96a078a88978b02fc9574b0980da2f12541c20323cd282e0b6976494131d7443049558eba52a2490c75f06060d72430c589295120ee27298e88987571c85c41e790d612e2045c08b0b9a130c0f38bd70b0e4dc4a3b8be10bca2fc428387a717ca2f34afb8a111f3a2a243f8c12b2995130e544808b03ce1d943f88e5117e2130c5f2976b17d220ec1c2811100da51945f047f1811620ec3f88bcd1f3a04ac544816d021e21845f04869821e21869f5939f129d20ee261808b0b9a28440f387650116162cc3485e5179a3944baf8bf08fe3022c3f885cd011620ec50847f18116173404585e90116511c26181e715122fa45f281110a162f844908bf088eb01b42bc812b08ea1db43f844c388ae079c2bc886912aa13ac036847310c221dc5dd80c90986127c5f04955941221a40f38579011625540848a110b162a242e480ad31be4dd4435806710ee0594a6a8e4a92ab25545058a110116511c0da8b08941713ac504886908ae079c2bc8a8914162fa2540c5352892637a505d3fd015a1d9ca684a09941628224aac4eb151228440b68955141521a65f0808b087a21a4228810927361374a2385cb15122a045e681b730d22c2472a8a109503022c05685c903ce0de41ed94cf030a2c243f293db276e5584508486997de21a45408a8297df282c21f8be89417022c0f38a0b03720f3c5e64a0bb13e022a434c86929da282a434cbe9087e01b40f3886909ba2fbc1e7847697df5104045486983ce218e08885c70af2218ca0d876d0ece05249b797c690c7218c43486690f464e625ecc74929692f3e3a496390eea120c98041e783ce2fca5e5c16d11a12f161bb90e2977b0ddc089941492ab634c9f542b98b124f642868683270e172c3ba85610571254e28596e0929f15ec9e248c9822202b446447f1818e13ac22b812b0fe24f524a4c76d0ed23fba4a3d5952a791f2609787c88faf0de47cd46378b9202b40b687d72541079e54481e717c10ae624898c70c6e53fa0f3c08b2dc213740f382b912922fc49b893c71cf6142c5eb873b128d25260f38bcd05c613f40f382b9129228444a7859917d1253e0f38bcd129e2f5c34486270eea2efc39d895186da1f6a4a7c11100da4bccbbb95fe9293079c15c8bcd01164f6cc6c8b0917d205b405694dd2d4a2f5c3138bbe928f2f9421f856d2ab9208e0b680c52799079e0458413270257dc2cc8476811725244a381e70116208c5da875b0aba1dd4544859117de25544a98be917e2173cb1c93a30a0a18b4023865f262256e45f09419015a252ea668f8e92932fbc54489470b8615ac08a8bf10f5614145e685df112e4d844a496b3179525261f0942517c1251e544882303ce4f1c15c8b6101162ed43ac875d0b222f3c4a38bbd086e58e44a84947979e2a2441181e7278e0ae45b087750d06022c5da875d002a074c006894f1296251c042980f00de0d944a48e8c977b57f497e8bbd07c20d9405c8bd92bce2f1273dc95512a657f45f44bcf97de2a240f388230eea04543418bcf17ae524c21f8be090472a240f38bef0e761d245f4811529222f3c27785010a0a2f944118bf09c9704cc584419582da11649ab81949c93))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5404d9303187a377415b8fd11f62086c71b409b81363efa36ac2ad187919d65af93ef191d072e001875d0dea1bdc37486ef240a4a1c9988feb01370adc61e40038ebe1d7432a81cf0136072c00186d513a2343c37a86f70dde480c9a4868b0cea30f435282ad23191b5600181cb01361d7c3ae83570caa15440e798a50d8e42c42158afb0f261e3c3cb83cb0daa022c4058cf11a16323457685c30aea05cc1ad97851a0e4d8406b93ab275a225c30980470bbe1a8ca6f84e1297a33fa405c6f50dee48243b491e48007072c04d800306aa1d7c3ae83570caa073c4058cc113a2343c679842b0dee1bbc57783e1191e207c9a4868b045a19d461e86a5055a57648c1831121fd207e8ec8399231e4d0404580b11e95202e0e5809b00060d543af875d06ae19542ae85570aa2073c4058995197e42c437b86ef254e173441086310f161e4c309946b0d4a0efc636881f269246fc8ec481f83de207c6094821997e1bbc37b8995039e203c9a4868b0cea304c3528292901f479c3b4920e85271b1c15082ad05261da48c2480b83960d5c04d842b0daa10bc1e5875f0eba19542b0855d0aae15440e78afb0f261e5c40593490d1607bc33a8483116e4c6c9d5816b101e0a8440fc2b7055a584c7dc480f986256c454f480d969e31f41fb8c28901702e404587970f261b5417d86350f825f04a90861326120024005803b2636125c0c098e30a311b562fe86090d89072e04d86c70eba0d5c32a8551039e072c21586d513a2202c38d800f0f26022cb08952105f5202eb8584370d6626b43c9879701164eac2f28919137654a44e146d58ebe2ee22f9cf6d0eda3e4a1fdc5091a010bee17d87670ed2479c89b82791ecd0bee17d83fb0eda44ec13c8f6c87f7455c13c8f9285f7483c12ac76d23d9072e001875f0caa073c4ca8bb881f70fec99d8254813703ec3ae933300060d543af83570caa073c17d85f31016026c6478c3d056e072c1df84290daa0b9c68786ef213d1b562228ddd175a3f041138e2e83971d7461e86c70caa1584b2386a504ba004495f81f91a020b9c3648d0e8137073c32a875d0ebe4ccc07d876d0ed2026c352968f04ba004400e81f90c261b5411786311d76036c7c9409b81f61da43b681cf0caa0d5c3ae875f06aa000c99982fb0be6202c8e5809b1f820adc0e58c0c813718c41aa875f06ae19540e7809b0c261e4c1df898481370d5c2ae85570f261e44216931b033a026cbbf480b998226546098c6d0eda1da415b86d5077e1e4c8e546d5ac8e1a944a486310c2517ce1ab875d06aa000c99980fb05f60e2c46186d50be6330236ac3570eba0d54001933301f60bec15e86b30daa2bbc0b9808b19e60f5c058828b102a1fa4bc246d58716230c3ae933306aa0d5c3b6919d237e10a484f45f38eda1da48ce91cb0f2646fa17dc249055a304c61e876d039630341c78399152e48920e5c3e1077d03ee0e580fb055a1d74999800306aa0cf417d921d07321b541fd42fb8eba000c0e580fb055a30f434e933306aa0cf446388c110860fec1c78399152e485a0e5c75d2666000c3af86550ac215440e796470d4a5a3c12e8011003a07e4309822f0c6618c424b85f305f60b9c66081cb193517ce7e98f6701b63a5a17dc6ef1a1e33740e5c7671cfd03ee3ae933300061d7c32a81cf23561bbc07d81cb1a1e27343b386130c6246ba0e5c75d26661b1c32a85610e3e46a40e584451f76136417d40fb8eba4ccc8d580030caa158407d871f28c646a40e584451f760bee15b84bf1851072e8d491ab0ac2154411782e71cee12642378c9a81f71a5c377864106aa465c0e58655139632fc07d805f088a08a4881808b0c3a17cc25e86cb117e229418b82fb23460f8464645f3aaf63cb417fc0ab15d903ee3778fbb01f30adc61d40038caa1d743af800301f2154417f80fb08260ffe36082ec85ff4ccc20c91ab2c8e230c7e993ef05fd03ee32a875d0ebe000c07c8419082a15440e786ef01f61d9c1ff86310f26184c8d1801d04b90ffe20c91af2c8e230c9f78fd505ff0adc4208b1681f7343c4e893f281f3106c20c84150d8e073c8f091850d4a4c847e282b701f20bfc8f380fb18790bfe314871b0c265bbcb8540038eba0ab400180f881f71d9c3c991ec81f330f43d38c3a8007106420d8845055a2d8c3638561117a479c38d80032dde13646144003908a106c20c8b63214e22f48f3871b0dca0d548e8869d055a104c19e805f10161b3436885f3097a000c12a880d101e208442182ff07fe03e407d81912066034400481c12736048a001c08d0006034417f8191103e20fc1ff48bd8d3a0ab4463880b917a202c12a808f16cf02e47a04845855a2d8c20c83550eba0cf42a893330daa0ffc420cc3d0f4e1ea461d97530e3e629236ac69d055a210441f88451042202c4238255118e000c048808f243a0bfc7e98f670be6017cabd84bd0da92d8e20d8419082a0d543ae83e907d62ebc5b3839916c52ebe1aa875f0eba0d5c32a8565039e57648f0978f0d4a4c840d88b5f12661e9c30986c316b92d9e1c588c323464ccc8d58c3d0ece1e4c8d74b63a666485c61e8a978f2648d2548c2ad2391187e30c846d0c3d29f61d496f694db10ac21881a12e851b5634e86d492b3100c202814f036e06cc4ac4827942630ca0a7c82714da053c6aa4a6d94da) (q (ReplayFast.packedGroup 6 0x26c26e800306aa0d5c32a80bf2662017c2228c3d045e0ab41508cc105ce343c37486ef21d6472421496132642076435683c285430af42b28551082610541f883e916be323c04592ab0156070c07981650f9a0424aea42938396026c00183550eba0d5c32a829305411ac615b82ad107d0a865778aeb0f521e945648aed0e420b9c54f844503f20adc1568011107e4b6c36a825885271d7414982a108af2bbc3d38ac885432bb454f855115b6026c2858adf093e0a4c9b88acf08ae2b2495382b707e25d84535887d036a022c3e989e7015e63da149c1cb000615442e692a731c610a4535879f0f0a1ac20e5c00303961b9437b86e90dde482c8f4835523b619542b0855d0aae159418a92130c564ce41168311223d072e00186c70136072c39284dd0eba0d5c1498413085610bc57d83cb01160a842ee850d0a1606dc0dc87af1086235c44580ab07f61b442e48a4b168a332c23a8ce68da31b445968b4113e205cc036810f06fe4fea368c16d03161f843f38e9b0fa25c1c42285f18da217c4369484582da533cbd994e287f72d7c6798eb91a010a861e584dd0eba0fec0d988430542323c68688c114b50a8626e82a1260e20347cd8ba7140223045bf42a181560f2c26e8355045a211415082b716ce03cc82398e6908b303461b88c11441210e57789e706fe210c3438233153e2b3c15093d290874c1c7cd8a7a87f70fec53586b1957212961fb8a9e87f713743ae83fb16be2cb44218b5887f75c3c0b6875d0b865e0426e87e126c23a6c44b85df0a8615cc2ba819319be031c1fd429380061b1c04d81cb0e4a0a4c25286b10542304a358c0030136072c3638725052612945648b37108a1ac43ae8cc1166e2b2465d857502da13740e08ca50b86177c45087d30aca1544aff8be700ce051c0b38a3e908b13742858ca5195a5f4406387cb280d1ac60e090a6894b1d7c3ae85510832106c85384a50f0a022c35881c0908308b4bd746b1a3d2173405c87991e8218ac3a789470af30a1c88a44a5894a2cb41f48b16894b10541f588411572142c63b8eb92fa50a4e00186c70136072c392875d0526330420a84190836478425288448527000c363809b03961c9414984150832106c8f084a5083610641aa83570af257648c282ad181915e604d81cb06ae159445f805f117a027428580d2894b0d548e8835727de1e140bd83c92642617c04e881f045a1e5488a831f23d90a4e04d835506ae15742ab8ac905264fbc3c2817b00be0f241e1809d01a60f2c265808b0b7602ac2e7983f19690a4e4ca80030d8e026c0e587250ebe0d5c32a81cf18260a8415b82ad0af23ee4149805f0c56184c32f86b109961294069457986ae15942bc88bf8362028412c4579a5ee2b24636817309ba0d5c32a855d0aae15942a881cf088a1a1c33d8233193615e445f85ab033a52542f38a3f197623062e1932c917f265432f8ac9035616ec2f08ca5038632eca608be6917b1ea4452cc8b07d230da422ccc1191e0fa461e484187d65d443d48c8e904354ac3cf41cb86ae13743ae8d0f039632fc85889cd039e2084a1c8b5d07e230ea410c3570eba154426e8d0f039642c465f8aed0832106c95385e114b2043c819811f037632fc5768415083610648f08551011602ac1f18f4127de560446a41cb885610bc0e581b703722bb45ae8a590afa0f2c04580ab021e0dfc2ded7910309072e1e58d0b15f615d4646808b15da05cc2e1984a8137000c363875f0eba0d5c32a85610aa2073c04d81cb0e522084215842f108227341e5808b0b7a33fc26985b5094233c430980af01ae341cc1f8aec8b7b022c1e585bd1a162bec2778c8d15da210e0b980ab0b8615d4ae945bd8bca06dc2de8cf115da533c5ae48418dea1bdc3749204901b0df41bf8a008397000c363875d06ae19542b085650aa2072c998805f088a1c8c114822f10421264045880d10820354069957b02f206ac04e84292c3d21062a8875d26621c8c41083570ac2159426985a70b6a16dc251977f035610a43cf480d8dea3374299c4f719e1072e04d80030d8e15442998723101a072a07dc39901f5072e50981ca90436294858480d8aa20d5c3ae83550006026c36385330e46208415b82ad107e073c406825a90431e14410483f9f821db47dd480d8c121b1c2b084d90eba15942a886ad1042096400880091196629c40683f70d923232410d8a521621b561f08679a7221e7a299c6c70ac2026c00183550ebe1d741ab86550aca15440e78231104214cc15b82ad03f237740038011002e1b5433c866d0926197cb18879f27861edc40f8e350d623eec7d485b7043606c41e498c2903f15742ab86af04b20ebc2dd46d58d225bb4315825d1f761da47e145338aa21b54c5282310ac213643ae883f283e14cc32a85610aa207e46ee80072c7514ce3ae8231283e1d7c32a8551039e173c42085332b2a613a299c3550caa15842a8881f0a6630dc6148c2109c24052420c5cf27864eac21b8612907f08c42a886790c5e18b43159519258a304c1aa86550aca154421481f91bba39540b3812120292086118875d0caa15842ae85570aca154499c86930c5a207e6ee84928dab15443d481cbb14a30da04dc0030d8e1d7432a85610396343c3948723266208c426c8d010daa026a405cc3d0ceb0fc41f486748dab1394679409b975a) (ReplayFast.packedGroup 6 0x174c00e851b0b8a4e040db88f7016a05cc08884e5015a4fac77087e10bc21f543bf909490871624c7188de8fc705340a586d50b12638c49446d5924a262c1c587eb131a23a448481110b120a4c4b480210c1a0c34007811d003a02d405682f51dad05364d8814d0b9a05d40c885d7071642543bf88f50c4620fc2e485448c4705d42e28545825615120a6c4372c7205d44d8800f0042007400b88ed134a04aca71890d0fde171c3f1414b886e052c36a893302ea0534421884511c658e431188ef024e4df41e687ef26c24dcc46e4845908605342eb86d5126626c421b800f0042007400b96b52c7224044b783d10b8e533c4b6484393621b54499814d135a05d41c5849f0ba64a843f785d70b9a42543bf890f1179207e2e69094829b05344e146d5829a052c4d886d5103e15244e1481f91e223cc46587eb11ba23b447588ef07a205cc1a5843f0fce21c4c6f46d5829623d4304860d0c2218142fe96a10a9306d49c04381ac7224aa0a6c14d12660e041c583eb02ea1eac2a488bd001e183401085fd264a53cc098889712ee19a44e696b50eba52ac5da932903c2251439d83752a0e37ac18e8d908a9313bc4d84381829623d20a6c5db02961eac45e89cd123223d44cc96b529e625dc44a889707ce20e49b08a14829722fc42285db0296049c2a1812f123205344b982930daa16344d9899d0b8e5edc297414d917e211448c860d0c2217f430486052d4222f41c19361112e53cc4cc89cc8297052c41f814b117e211442185770b864fc20a5c60d0c2217f43048605136222fc42296a10ae20534149858d12320f440b988cd070604442e3945b0e761f949b0852f07024edc44b87750296207c34289bd0a92267a40fc93b127211aca79414d8ae214a430686110bfa182430288bf108a5a840078021003a005c40f8949122624041b6899929e622649db96ad029925261e88173119a516c39d836d07024f1c49a4845828a1fac4a488451375207e48a881f18c521162ee8919103e21124a4c5dd025e2112465c50d2a4922fe49988bd31f224623abc4e10ead22f621b96391375210e21b8842908b270c4bb813f0c45210eb1c89b2907f10dc0078021003a005cb1c8902903f0db4a2d47fb85ea0f9c90c47eb886e003c010811b08a1188e3ae86228d731e1435c46d58b061d74b7a46d180da389235cc5db02f653f2356d5b52daa0c4c18e913a8c47175c2c496f487935aac0078e8c85271d742ed813f2de9072e30686110bfa182430296a0836305b4a3f94d681f711141b0409b8d32188c35c87fb25250236046827904da4622046cf4504c63cc2001c1cb00060bb4001808b011a06c414981cb01361d7432a87210a1a142c05c80ab01f63b2c76283578eda106466040fbb0160adc04580ab0172304c60c8c290832031c7108ef1162e01b40da8a208007022c04681b10526072c04d875d06ae19542a880fb00061c8428582e7017202ac6ee83c9056e595a1e4cecb1d8a38543b682271759000e2a88357036203ec045808d0526072c15e809b09ba000c1e486ad0da22d740b680ab01e61f2c74d8193025657dc52c46d18dd21bbc7f646ad81160f241498003056e30ec37486ef015602e47c845e796ba031c67f43c9aa3e072a046c1b10526072c04d80030eba0d5c32a8551017e017c222808d187a0ab404580ab07920b9c07d8d0f019e1ba404e80931e710f2615e84dd05da14342858cf306b7337c42d8d00811b072c32a84450452026c02f933103620a4c001835506ae15441ad833d01160bb420980fb019e0274055808c81f706dc2d185e6811b02340498f5905421db479b82ad0d3a03ea1adc50b05ce02e4069808b013a02ac15084190eda304c1568f3685433c2c796826f1ed106c614981cb057a026c26e800306aa1d741ab8655039e0a840d880bf266211141ad86ad05ce022c3c2867907961b444e18cbb2ea602ac5ac983f02f634141e485cf27d2027440f46d18b8615d436a46b1ac0a177a1adc6b10116076436887a50b8615d41ad8c8c8da3342c61b86e90dde2a42358c2e7107e022c3d485c30aea31b40b987ea83630d5c3ae83550006026c0e5829305421b442b281b121621c84358883f914a32ea358c7a90d611fae05585df11421fac75b818a8d6331b460983f70d6222fc59b480b82f209620d8c65506ae0d54001809b03960a4c15086d109ba06c439082e7011607e400882590d6230dc60685c30aea0d6e0b983d7309506c61ab83550006026c0e5829305421b4426e856503620f2c21481af06b61b26b878b5886b71e942e18575191a2d740b9948f06b64cb40848d0727ca29620d8c35706aa000c04d829305421b442b085650d921e9464685ab03622d741fb8c3a8f5f0f5cbc045ab8b565ada364c6c71a16322c37496f925ee30dc26d86c919f51ab635690b08da34fbc3688b590cf20f84ba98cba8da31ea436846d58bbe02acb0246d18aea4fbc26e867907960f8459b816d291e0d6c084810f196a28fcc7d93e48cf31e1433c42a18eba0a8440586d08da7009486646d18526072c00183550eba0d5c32a8cc10d5a1b4468782e7187a022c0fc82b7055a001c00880ab0166096476046d18eba0d5c1aa800303961ab464785610dd21b44b7c8429217e0e6485046d18d8e4bdc61e84db0d923402356c7850da90a863ae82930396))) (q (ReplayFast.packedGroup 6 0x65a06cc3dd0b25032e4e880cb11fe10dcb1c96a512c1032e48c89b101960fbc2098017003a0e0406c89d1086e003c01096390246103c7cc81151179034606889c2870303441c089c28963075c787438182962614186c5cd0d7103464e88623061a005c00e80d10bba26c421b84390d5a14442c68683092e019c25884ef0db624a41c085c10ad623dc2ef80ad11421f4c07846db886e58e4277876329e61b6c450890d0fa603c4055894c8ec720fc41d89a68db720ec27794f311421f4ca7280af11f51ab621b84ef2a4a1ab40638fe7086e58e474a46ad886e003c00e89290702249c21f80b5294223da311c60d0042007400b85d302f6188c201878507c20f0c06993ef0611188e4ca89b10bba182430286230a2a1b6c007801d016a13bc4d689cd123202b472b8f8c8c47274421b9639136213bc21c88bd135a2464a798897114221b43e998df1d2a1634341849700ce57fc16589668ba7052c4c245378b1a125a258c0c711d5124e342940288e31594a5543958222542a1c8d3f90ec50d3e095816d29f1053e0bd95748297243c0a7814b061b1774304860d0c2218142fe819bad4227320a5c14f108a052c4d8819b2bee273448c87eb001e008408e85cd11ea26ec088830d28ee5d2c4d0865d20050c36088857d036e24cc9c286ad0ed254b20cdd69d029f053c24989c2829f053c4d8891911ea170c4d684e12659053e4d684931362007400b814f2546066c0c8817501a20c342ba97d4861b05d4007801d016a127c489893b015a1394063948d0f961fb4762419b829e163c249819b103e24ba0cdc19b029e163c007801d016a26c424f85d30c1a148c01084390aea17043ab8895112e4d8448c838b02e602b41a58d271a4a0e543ea8eef07220c341a78ef4833726c424988450366066c47b892f0aea1d5c44b936106960f5c48d414f892621144d8801d002e14440a781b30336034425888f7124e24bc05684710a6e24aa258c00f003a02d424f843709ca031ca468ec91fce225425880ad12162314489414f892614444d8801d002e210c3118529092614440a788f7124e02b477c414f936221142498511001e007405a80170266034c27281af029e032476480af0115188e24985110c4626c400e80171087064406884e51f49188e4d884930a2214dc007801d016a26cc48884e117a914de24989b1086e16142e785370212207c2728622903f21140a585db02661d8c20288428c47066c47b892f015a3ac2249c8452bee23d4249800f003a02d431188451362207c43181b711ee249c46487eb1255218e0078017010610dc010801d288e0474431890b120610fc0368e4e90c7218c9bd899a90c70444aaf481f921a24a44cb81b700da13aca238863134d188e2eb838b1362064424987eb103e1dfc47a89ad0c4624444cd806d1075247600e80b491df46d48c68277221123ae064891c908b243c4758995123e23ba249c437001e10e400b8587108a1434249491f8f524dc44e1490f829627420e5c1cb138a1ea44de48ef939a052c4e887a7132923ae4ca814b136223ac4d088ef1231240621f852e91df27444d685c902e60f4421b834b299e1f9c43898df12663a54228857f021223bc9c788f491df0e14470c06d27f505360a688e091d7052c465c9951196237e3d489c291975aec4df44938102124a45fc4512a7e5b62422c4370872161c28697dc829b01b40358938829726c40a6814b11ea270c27788c112311ab60ba97188b430d9c17a921e83331ab4ada8315063e60a20a5c14b033206cc1e496b083f758e40914199833205342d08017003a03444d88933026207ec0cd8845122613bc992883e908b24cc063800f003a02cc04580ab07ae3b1a3f1d6a112291f1604586d5ad9244fa2d0c5a1003a00841c58181029606640fd86d4811b023488c910704ce3c3a36ac437001e10ec2918021003a17f4b1c87930f2a1e349888123016616ec2af9397084a382c04545a1803a052c1c58021033210dc00786090bfa07ec40b963904be02cc9888123272e1094214808b011a554c78780af12bd15262ae87768a2f4884149989931290a4e9108327312907ee1fa89328297052c4ca41998b2205340a589b1003a005c0cc89692d6a0a4c49280d1038235320ccc591029a0e2c4d88609003a181400b81fb0a920664b5a875d052652ac068825f0dc61b5428b85a109de26ba36ac07f0d1258822d0ce111ab2371c72b82af18490666304860d0c2218142fe89730daa26c427783e5001e008400e8017254625ac0cc891f03661f14b584549871625dc30680210a9107ee1c5860d0042168442185490c0a005c49a81fb0fc5210e00e8017036604cc06981ae8fc705344b989b1001e008400e801701a2247cb6d80c709de3f3c7db97f9041e0824bae45a18b4225dc2c8800f0c0a005c09b875d27124f2c04281f917da05922d0c14d0716182430686110c0a17f42d086d5ad42318a2d0c60d0042181400b81370eba07e4b724549826e1d74503451b865242d21c0c4370701066e0ba817311ed05360a589b1029a1b540cd85491249066e2eb96b512d20e2c2e98437032205d4063819b0fee58e42e68909212a26343bf851b0b8e168424f898a8dab57dc0a6c5890296053436a87eb0fc6638c49547e3936205340a586d50fc6210c24f800f0fd6008408e85d70716) (q (ReplayFast.packedGroup 6 0xa740f44ad38682318a478c6ed0d3212cc35d48b183a2149429186a5282d1b861068cc68c331db46fd4299853259a224cc0110dc100f629085550a9654e4bb6803d09310d361a69426892f190430c82230ed639f20f6c22b1bb907a610483410c8a07a2014cc051b0600a4b3b8c051b06149429085570a9607b46e786390ef61d3a0f6c0291af22fdc6b3832d1b7500a66dd8c051b0607b46b380291a5a0104a9e832d1b9d00a60148db301ce345a0f6c5210a4e5ee2014cc051b06125c3db8b9f1a2e30146c184972a7e359c01481ff045208dc6d58dbb1b92014432188b11b8a11b447887c30f7607b419e83411cde36da458cc05268a360a24bcb9f180a360c2908dcf15a6125c0ff8229046e36ac6dd8dc90c321dac9848dc90c86345c0288dc5005a11b433288a911621eec3e381ed06ce01ca24bcc051b0601146e78d170aaa155c2a592fb03c237146dd862f1b921de424b876b044e2e42569cdbb173e345c6b38029180a360c29085590a96051c0b28ce703fe08a411b8dab1b92014432186190ed662246e2930b08ce2b4a673cb9f1a2e051c6028d830a424bec6e2852b13fa083c1138dab1b4e37225cfcc051b0608d4bd78d671b7630146c182350a42155c2a58d752cee4bec2fb86391b9237146e787790a561dac5cf82111bba36aa663c643305d331614e97a08b4b16942a59510980b30146dd4c2588da32625c8c46d1721306e1178d5c980b0c8c194832b1b7e359c6e78c07180a34b2603c03f1c2530163c9808b050e372a5fbc5210a4e00e45fb4485890a514a601c0370a46149c049978a97ef056c08e4bf59ade051c68d4bed9ad2051c68c4bdb8a965c5a5eac6452cbe2ebebd886ce975309947bb4b6784d21f047694b639c3a09a47154b0d961a2d8c79482731e852d8e1448275230d2c367a6919104e247da54bd78d2d72099c8d64a91af1a47a2541ca8304f20a04133910c950729f478b82631e7129f6134827b1e09285613c82811b45284e19598ae934f269c6524a078bee17e436e49d58a02141466349c5802e007406749af8342109cc4689af0382142c17649bf8ada4f824ddcc5d28ae2d4a4d9c4fd0a0a3312411c4fd104526c62d384d2935f068421389ae899f17642aa84cf0b75269e1e78cf285bf0b7c4d391cf20220cac82e45178a2e625491049af8faa07024d4c0130032033a28bd8970a2d269e16f91cf06460c9c80d43b787720eda4d2c2eb134a24ec17484d72126015404e81d901125b7c06749a5ad32544c49d945d30e123b611788ec93433de48a3828724ed2676b788f46933727544cd911504ce440a4cdc27904da46124ccd90d17ed265e2368eb487030b6c1c0498d88da110a4bfc093099a63f24bec15b2d2a4dda4bbc7192ad90716a978b0c806b00d40e249738ae263c24b7c57f2e5d0246134809092d74cac53e49698ae263b24b0c03b3059257e2e68886924f10ec493491f8f0e247a4a6d6d3019513462d784d09293028cbb3493b8146603249cc2cb05862f3249ac4450c024c82499c57b28bd24bec5f92ec92570f84be6487585b621d2494c58529c1249ebf380ca924b15dca0a491f8ebe5e8a48dc5cb2ead2446022811a921f04240ca490b84663772483c75b0c9a4852481c3dd2f0123fe098819491f71e1ca5148f78912022a47ac41b1d2123c60a3807291db0164b3548eb881225642084091852a0244b2d43ab8756041c35e48dfaae24b4245ed1370ece44ea431c27b05023b9a422d13905023c2a421c843108a4ae411182211ce121164218e6922ca08948b8484390862114105820d1d2d21164218e810426479a421c2090422083c744483f908620fcc15820904224472421c843271a085410e916a908743dc87a822321f520fe10082071505207e8058ed1202e0a0404541ad83b206b2405ced91dca0c5476b47edb0ae2ea20d6c80b0359146e18e851a8d5b04fcba045d385ca4c5c0f4439fa1b642fc85084c9211d0e462fd9420861b16440d9949482970c1485c40d987aa0bd41fa817502620d9cc118e430b2a0e7a065c919029605b406589b1061a03644e1430d8aea5f544d640d98296174c186808b26e21e142e680d9019626c41c88909121a0f84afb93b309ca1e7c3f5873b0d665b5a1c8c08b26e202ac1c8898b132e1ab4afb847511d90e46063849f0b921394be894cf0f9621acbd3940681b3052c0c889b108260e4448c87d509ba036404547d58b9a1d8e2f498a50b1606ea1c8c8df01950c364e6830d0f4e032a186c99501960c343d289cc870302ac079430d8ba60f843c2814b13861734afb89190f3a1fac47a873b270a26ea0a5c14b130a032c1c08391061a23c4499800f0042151408e8913136604442a289b31352244c3b2800f0c1a00742fe874f016a1cfc0568ee4861b0c3449946db801e005c041801d016a23a44c5890926f6261a1c8c9330bb6032c3b281330ba61b6c2c583908db7270c1c0c381126515162e786b88703032c3b296bb02962614b6f891911ea1ae41f089ad0b9e57cc4dd40d1abee1faa065c3811266032c4ca854501a2274448c95f70b9a4ecc45e88f50e764e12356c4e509d6265a2a2c0cb01a2175c1c0814b136225e4483816d2bee239c3f5897f0b8e173484a877f0a8a25f2065c9d101a2032c1c085d72d6a188e20986148197032c4bb419782da) (ReplayFast.packedGroup 6 0x17e43178e371fce2bbc1b085510a762b9c39f8477036652747e28a6b159e16fc3d288c50a022bb444a8fcf0e4a0f0436384c715bd3f461f08809268a168414f8ab9151210a421285fb0ebe1f040ef8fe706c2154c7e8853b15cd3f9e1168a9f0eea092c5778fe72a993f4614f8fd08b430f842d082590032621c303942a9fa304dc40b847715dd168614f83e1085209645448009057e4c442fc942a857f3f9c727429f87c22a2421484250f2a1e343c982bf0b423f4413d82631fd60a7c54f4fed8d7a006412c4feb83aa46b419483111fa6200cadd4fd19512075455c8429084a3f4454f829f2b760c44aec429fa5ee09640ec942b2b860284abb829f0a4216ea7e8c42910061af400c82591eb33534194902304de40ea6a6d6c12309168615f87930f1a1e54544842907c216844018bb10d7a00640058d4d1fa2447c97b90ff04ea02cc7834d4d9fce2a222d0c42508522bbc2d08a891a9a3d647f3c2c3153d3d6655c8f59223244546c38d8907320dfc18990ff13ce402c97b81b30b760284c2d4f5995722a24a9f953d0012010454f82591522092c18990229a9b0d645448d4d1eb20a0488991d10f6e08b43b691d89eb3487c895876d0f6e08b49184d4d86b22a246a695bb2d063c226a6c7b72a7a08b40208f588b432ae45448aab308e0da417a85a11faa3f9c140953d00823d4a15fc79307c22ae45448429084a1d243a38ae7057e2aacc2382f50b423f54140827b1fce1f049878ed71eae044c6a64fd585ea47547ea91d08b430bd491785a11a993f9e17a9123224e3f561b38d4d87ea279c0d98a6a857f1d2457387930f1a1e541f08ab9151210a42128fc31a9a29ec3db81d7057e4bdc1698fd1a22a361c8058d89208e35b61d585ba857f2a241f0842508521e543c687930e922b9c55c8fc31a9a29ec0eb87b7057e2a7a6a6c7430eba5c743a48ae712322ae454489171a9a2a7c1258d6d1fa20d745d88fd30226279c99b823328593f4e816902304f640227e8c137027e279c535811307ee40aa6b6d2f703b21aac12c829f0032028435e85bb0ab2620a6a6c7470e864d949da9486894b40cc8298269204d0f0629485d907c22ae43b284a5023e11dc4f3811306fe35348208d6d0f2a1e34abb83990782409a252c3e1157206cc2528a6a9f9f10a421283e101722b6c0578f451f061e4c5d88fb09f8b57dc57544778a52104c23b89e708520f84089837f1a9a40cc3c98bb120a609ec8074fc38852109429483e1023e06cc7e28a8914d612947e14fc58a52047cafb815502121094c418aeb15de1cfca4884fb15b53f0e08197350246181c004803f008a097c0464fc1a00e1e4c8024fbf815660fa2dec37f021e15f42de4fb7857a03b40708fc89f633dfc13d8f0e90f73ec443d90889f633ec4865820320f53ec6103821120e505e602a80d501a605e4b0195ec9df705ec1e24a03803258aa18dc31906360cc44018f9a86373bec18cc319063642dc7d88323064e41c4bcc90c086370c4418a830f0626436483a97991ff90c6686190b514060c6418d8ffb2f32433a7d8d0b5216e0c947fc4fa9af323e96b3b87748fff180c3ff4f9f877e558c1e24f9b9f36430c83a83291ff93e6e7cd9073065e3fea7cdc323064a3fc2198d3bd1f360cc419390729f37433c19190808fd31fa40c24f17a0f2432418890ba9df73becb9f86bd00165c4277dc0452e6a17ec0f04ef9a47644f477c832b0652498440190569df348ec89e831124453bbe08f81989d9304e409f81af0d5a2f242224ebbb1862dc275acb711d632dfc1f98b789aa335445b849fd93f610fc4fe4e97836604ccc28942e9d2b0c1cc238735176901d603a81609d2313eca798115112e4d84c724e8d82ca526c0b0489b8f961f4474d889b25a6064a744ca83223e46441368f4c9d0302b43f4887328ce0d2a73fd78908410f361ed83cd156d39f6c598b1f07ce2caa3fdc3630ff530fe12e893b285605fc2dd4b2382da56c21e0c3c12e590fe6c81977a838b54bc0e28c3f07e60fe45914c3f987e2c6a738ce711cfa441c13a8f0e9cfb0a1c1378f309ce33dfc8a5826d238139a61508275050e440a72bd1af0ece46aa727ce4f1cae477c18891209caf0cac18a91129cab3cfc18a8f509c9f47b488a831f23a139168eb91e5062a48223a6c5cf0e99390e2ab92d1276938dea4f87749c6b5b6496493269c5f0f6c08a937308e74b1c97941518af621949db815108e5110602a84cd1c2100c63108031088138961a1834123a9384604e80d29c1717dcb394dfb8e861ce26f5c08b0d1f009477e90a104da41f20d3c62f046e1a3a02ec05d034d1a3631782370d19373e8e38f8b04da453a6e5c57f2b1937263f0854321bd371e7ae8f8307323cf26e2d061205e0e648254dbf800e51ba6ddc10f06f63e7a6dbc17326b253a251bc115021e28da469c00911a536ce036936c9b57044c5604d4d86fe044c39f90548c5b35349e5462b8c5a18ac9d54da782125f2a6c1c329224d35e61bf95929adf05cc8434d69801602126b3c3f7104535662e188c49aab014c321829b31753536315877a96a7340c0da8b529a5b0114c274d258ef648542c481be9a370a9c157917e9a33552c0454d17a9d6022a67dc8391091339e741821323e9331e29398ac980b16449e54bf7834207025cfc62d21dd2e4620f8a7083d3)))) (q (q (ReplayFast.packedGroup 6 0x16149d6878d0f2631ec0558c7f88523fbc5418fed2c7a09ec78583131e1131ee08493ad140656e4ac086bd0166411cb1e809704d209ec6c24c7187c231c4645810f07c231ea638c3e118e2322c63dd5f7146931c65c9808b1402173c1f083cb028a166463f8c89165605b409595eb030a1f843f28e9b276e538c4a78c7b17d631c263fcb9301160f841e595d716592e4e1f081b7191628040d9859901fe10a41f083cb17ca2e4c0878a34972706143f29361276e225c51a8b9330de31d25c9c37f0f4a0524646806700da091c3438c729403022c1f08a01022a3212500c3e1079628046428fbf191d280621480ff1402047c0ad8247036657dc1f086850d122e4c63f8b2518de05b405585010ae617425c9c3e119160f842b58b61965a32340b680ab0a0a1742500ca0107c22d8469195f7191632142b58b9296c310a407f83e1079635ac40f80a5190a2d84c1f8c8e9ad7358c807842907c21e5c3c9878f203602e46b24d2387c228d2500c0ff08520f840a2810f023e32142b88b932016403c1bf8c8f16c21e4c50093c720321bdc6464b61a016405c5b087031f1e32325c9c42907c20f2c40682491fa64bdc5c98d6b208e41743ca878d1ad92e4e2e3827904f6061482987e5065639ea406c42907c21e5c3c9878f0332331c82e827904c620349a08d2331692d86805881f202e57a41349008940303fc3c98775278e19fc759480da04e0cac81740ff901a03fc1f08b7e901b4184406494587c229fa406c0ff08520f8404580b92bde3fba293c7932e2903fe82b813b02e60f2c07f852720d628040878b61128a0b6c5d59079101a0d9c5d68b790b324e245d08b9301122334036832b1c7941e605c8ed8a0d72d840b995f703662e9c57c89450b860b6c0c58bab0fc24d8474d8897291623145bc8b9327122eb42ba85df09f62e627f3c59112871cec9e54527a0c2415a07fd05720c2250c07f8103027610941e58fe7022e149c2cc880d17593f9e0b98ba1023e56c49b981b3175a1f8457c98831d365cc2293cb611286149c82b813b0b9e280c4a28fe69287415c09d8943128a4186169808a928b02ac5b049439faa415c09d8173017241845b082db17562e6483589431742047c74895f7174d250e4a18b61128a415c29085cf2bfa04645d6880d1fcf3c2c69b8fe704f63da2835c943128a0424091811b2bfa57dc5d68ba70aea13ec2e85061a0c23c2c10b8e20a0c308541108e1aa0af04ec21483e120ad4176819832b207d411e823905d20660c748e8505d86520c448185047a22a411c805505781723fbc5f2c0ab17c93fbe7838f4106220cac1948f3f1ea2200c76a48418f2e301c7f7474d8e9a210282ac0092b79412e04b9290a02b1e6421483e10f1e62d47f79556a0270c546c54fef8f1e57727f3c78f1fcd36f67f783e10f323f9c69b93411b793fbe6038d349fcf10a41f098b52bba266a7eac15b0072046a7e8c2811ba935b66638d6c849309241318f589f8b04dcc414fc394061af27d8c28122713596195832d2016359476898b51caf099c8044dc7866a40cc13190269b8b0ca481f827904f6098c7729069268240ba6cbc5f90bf650c412f474d9b2e1d3215fc2bf23c51d363a68dc5223236648a582812bba3ec26e2cdc5062247526e2c27b062248ba6c1d33d04b122568f1924701160a041348f612d064692420d1e3248e09ec899474d8e9a360c822474d86220c4c80945a1aa7e40aa15fd1ff062a475214fc29f057e16843b495da8b43098c13482670b420c541cc92811b8e55f48a645a1a46a1da489784c7845a4c1a15fc2bf0ed2468215fc311062a0c4c8888dc50f825ce43b6862f251d0a7eaec8755235e465c72b8321063e409c4209102827710a421283e115122ae414f85a102760afc4f384c715562254577837f0e9a576244ac81731051d3654484250e9a1d5613182692bbe099c1cc95e28e9b10941ac8a89085246bc8cb8321063e409c8818fe72f5d131e17a8fd506ce0f06aef9196857f04ec2d0829f07c22ae45448429084a0f045558359026e0d742a882bf033205947f39900878306cc5358fd50eaa0b6c1698aef15da4f1c53d42bf82760a7c1f08ab9151210a47e18ae70b9e4eac9a282be8277168414f83e115722a24214813b07825cd499781031f861cdc3af8ae70b9e60043cc8aef098e279cafb81b302aa057408c8aeb14d64eac0ba857529be2b6cacd8894898f05141bf811b007e266a1e0c4c702760f842d0829f151210a43a68ae707822bbc23b89e702263f142c4858d15d62b3c56d8fcf887e13cca494fc5a79652243bb4477980a3a521e0c42915120a7c2d0813b098e1d3457383e1157215bc39f847703663f1453581751f9e2b6c1e08895afaa2b7a3a6d3a30b9e2bbc29e93ad0b0a16044f3837f28f2266a263c13b0b422a2421483e10bf65cd499480190016131c57393a30e9a2bbc2c289e701760dfc4cd44c7912a0f842fd97350bf2168414f89191512245c21484c715de1dd45da8e370c52279c53d811306f61292263c3e10bf65cd42fb813b0b420a7c48c8a89122e10a4263489587c217ec18397350bee04ec2d0829f12322a2448b84290aa21d743a68aef15ce131e39f84772b9e3f143d28bb915d904ee2d0829f12320f8455c8a89122e10a4212934510123f44b9a9329001604eca90931103ba) (q (ReplayFast.packedGroup 6 0x35942c08a35190a0d9c3ed8829209e410439d8c8f068a1dd4263901e8b0307bc19e813b0a3a0f846b2811f011a202421282f5208a41041f98367144114760f7813b011a4d140ea83e1079622fc25285690b0a160428e8a35191631cc1b3812f0b864d4a28ec2f50e82295c1b3810f1102147419b474182e60dbc2e18a11148602acae88d58894b173c146d3450e8107be045808d268a10a41f083cb027607bc6218173051a54fcbf880452e7202e43ba8c652b62317c962858511a628a4b7b837f10650a360b9828d094a317cad8937318ca1f94441877f0e762334a838a292bee31823bfc775260e1a2462792f318a51296146934503aa173cb1c88bf08f6251c6328c610e7616142e18a292d660dfcb8987e4851b4d1408a810f18be28a42e78585128e11ea0f7c3e1011a07bc14681b3268a2ec461a847b057e04ec1e584a51f7e32145aa83f7186112961f08425011a11dc6b58c8e851b02349a283e103de2ec461a847b1126109423b813b0852359414685cd0f2e12945008c8f14b6343467983a389f62302146c13b011a4d141f081ef176230d423d8d6511260bcc212847703aa0f2c54b90271402323c684817326e61f843f3883910260e8c3bf87990d6602ac1464d6b96be0fdc61e4a97827602349a283e103de2ec461a847b1aca224c212847708522a5c29d8a0186fe294c2b78a00952f1294819957d04ce3b62500ca531ade28d229dcc8f049630f223dc5cf0a7907be09d808d085210941ac8a0103de2d8c54b972308f61e543c99313128e35942d0447b827602349a284290a76359423d8267206240fc18a90329acb04540878a52952f04dc54b816496c700ec11581dc83df04ec50083e1084a02345488359268a0734214953f008a1f04b9c97af0bfa07bc11580b9106635940d9815d258a415406780ab1caa09a45b180e11d99359608f88d30b9e4eac0a08a978aa20d72500c0b907c202345488429152e54fcb9c8a011066189418a919f18f70a048c14c019802409c8d78321232d3006600902f06264682600c32d062a409254bc13b01563cb476983131e5528065488f2b1066225618a86248e9b408c1408ed28c4b465479e8281239911ee04684290c4a09a43a6905320923b8c18a931308f51d363c9957d101516862d0826704ea40ea2d0ced504d23b8a23dd03f1dca09a4abe9068857f0234214842507c22a4450085a108f60afc3a6889518f60c4c9898f5694032a442148425176230d463d8a01152e3002500cd65140131ee548889518f635968e1832d205531ee54b874c986b1f042fd97349803099c13a90372e7247f254bca9704ce478c19691fe952f225419691ff1f0609a4abe9280912b578444a45a19402466c18a83130b42470a548d42b04b217e498a4a01912a22dc8d248939b2e4cac9884833952e2a42406d3c918c5189681990311daa0c54989903e857f54fcb9c82bf04d218923a6d0371dba09a4abe905e8e83251c9d54625a45e491c18a928088f7099c13a82bf0f2647f223bc477098e0d645d8835288ef1d743ba877b1762154cc4143538eba205c1b0429f9d120a7c1438c00853f3c1c1378f2881ff5b0c6b5408d811631ec214829f01fe02341a9899b1bae44544208dc686a7023407f829f027610a4195832d1b12402c42080ab1e0d023607f829f0f1e1e4c3cb83e1011a331c21491ed2242379c80a8dc481ff0a7c3c98c7b08520f8407f826306a646bc6e88dc51082550a1a9c0ff04f2098c14f878f0f261e5c19a832b1b7a203207fc0b918f604ec07f80ab1e0903fe1f0808d08520a7c3cb8cc718f6266c3c787930e6e359499780ff02063f5411e8353048e0cf4b9a875f0e5e180c3b4813b140207fc209824b04ce34ac70d874d071220cc44984770e821894788804708f6048ca6193550d1511de1f08529023e11dc61e474d828a047c2cc8dcb186a03b446047379e36099c888429f87c2023463d8429053e2a0c3a68d6b0e6e1d541968fc32b9d1cde40187369ad7440c13491388eab3f4c13490168e6f5cd408187372b4e173c3cc474d84c65b0c13d832b1fd6473214fc08d18f610a41f0829f2d863d6419588032b9d0a7e63d842907c2447c87f827501723fba046cc7b140210a4212808b1ad6023414f87550f2a1e34b62874d073200a46c29103062657747e947559c9e573c18a831f0eaa440a14fc4250852280463d808b1ad6023417a80ff0f260664420854d0abe1574b36835d0eee08f414f8c64811b266c0468311062a0e6487f91110f262a0a6b5c08b18f610a4add87930332393c6b588412b5e56ac7954d6b9b72098c6c64c7b87c20964a1580190c0e4ca46b58c7b011535ae3ca85cf18ff41540cc4c7b88520f8445b8259012e0064a158607265231c40508009304a4bdc3cc8c7f1c2616ea638cc7118f634aa63fc429208e31fc50a8c710b7531fe2148c7f2dd10d4613d963d06a2392a691c27b1eb60c447b44c7b98f609ec6f883111bfd31ee6eb83111ba531c6b3e8c711b4a0a046c44c7186220a1c6f84b938f0250c4c1e4b61aa4e2d7a500c13b01fe10a41f083cb01162e4c6388c7b140232249b088971ab231cc03f82470d121a1c647857516c132260558184940331ec6388b9314020f841e58599146a323c5968459273e568263dca01021231c42ee8b930116173c21483e1037a) (ReplayFast.packedGroup 6 0x152c2a78c3f2a963a2c80a85b709aa5bf4a90434f910e20ecc6587cb0f9e3a6c9db834f0a3e26ea4fec0b100da27f459d8109025606c2517cb8d0112387c16182d316d527f6033806d20320b0c60a483b962220ec611488789ca13dc66648698fe20e8c9df886914a5079e05685c9093e5f440f34869874633a46838b5509fa02b42e685c902da04ac44394db18462fac4348c14910f03144fe97248fe3294c67483a30fe228bc05685cd036e51dc66a83a30b9a06dc443944109ba33a467b849f18620324c7b93f528a928be64283a30fe206dc2e69477288213745178ce898df022c05c813b1813092c7754a2f99aa294c03680ad0b92341c61882cf01ee1f349b087af01151fc61d185cd19d22c743f89371015a302451789ef148213dc88c8a4d0a1631e44434c09990a302467487f1015a0e8c9b885cd18de2d1c59d850b110e13dc63cc08d011602e48894c6f87461fc49b88cd519d202b427b806d18621fcea7480c50fe61f440784c098fe20e8c9b88b1d19d23024592911918dd302667490f516a91fc61d185cd0fe2359c5178b25190231e45f58c6f1d5e30226b3cb551a0e33a46b38c308fe3294c3f88ce8a233031c41d8eb929aa2e341e5887d29f61fdcc0450f59d7231561eb808a8fe32d543f88d06963b05b40b98b2487472b9c1d18a529133100c3c283e102f60f149f7813f0eba43d2092c37b02490e8e1d18ce9163a02b468284fb30de226445093b70fa642b462f93ef017e2bec15e80f2963b33a4682857716aa2c7462f94a518612c76c3f83a290bb5c0c28a4005800a188442e8442869f2c745fc834f18a90e8e5738c850746294a889c3d71ee50e8e68283a319d144362d385b50f3943fe0b997c2a1f7256474b50f7880a10aa7d0c185160603da67dc1370b2250a43ae9367242a1ddc4018fa0874333ec1d050d986be436400981f8a1eb24d41b050ef90724f423d7c1730f5d438e1b698f2a1bf0fccc0d40fba9564fbc20380faa1b3164433594ab21991de631786390ef143360fc8ddd000e61da865c4db019543261e5808d031205ac9c950bf82560fc4a6b50bb8ab2518285ad3b5270d42be9cf8458a15732d43d48d08a1475bfc65a50a1827e10143ae836131064e4c0bb81af085e1af4c7f509f81560f7c0c5447589d611d284ac0ab1d9d423e9ae98f2a11b5facc404eaf8a060314a8b89fd9d5e51324fcc9fd13f14226844908d22860a2478a508d850a0a1c7ba50899f22455414192709d934e0c7645087929216ea267c06d06ee504c07b41358b8202bc27d976880c301842aa85bb099e04d283dc03b2c1536ae103916e946f28dc6d589d8a0f34d943cd506b89e6276a830c2751d312dce9b293c893eb2dcc1bb836313e92dce5b9836713ed417e81991ed0642474282ed05d175939a661b87a918790a8673491ad054209b489c505d8f522e9a7f5ca032b4d37066e08201040a407a7e9cfd31fd609dc13c8f7a9fd758b48fd4fd3a292448413e8f1a91df23bc7f5826b1fa53fae7f591409427417482b827b1425417618883152b99395e7688e572015415e7849113050244aa827d5af2b5940de4cd90371c9d41063619639276a011c3b994dea06f0c4418a8736a0573e5c1908f5aa04b5484a9e879aa03f3a0c1358e74a03746ec1518fbca0333b5470f81471e8140563c283c6a01f463c7a5827123e93fbe8f88f4704e2462a7f6c26704fa46da7f5c8ef04ca446a7e9d1b504c647ca7e1c4390876134c0654f8f81163e0ea758f831f1e099413f910c9f1f447c13990fe9f0753acaa482852df53d663aa808a9e7b3cf47ac8f4104fe3da27acc28904fa47a279ed1e11ebe0a049204f39812e4d04c1e879e978f5cac5ac4a85978e0f541e98a84978f2f1c1ef8ab29e230bd4a644e898f0a609273dc4d31c975a6449d84d49c7b52ec0f04dff87c251f24dfc5c5137d379eb9e8a2a9bb722dcc12879e9baf1ca4323872c8e8b173c3c087450f3937066e0916304c6459a6e0c27704d6457a6dad5411b6a3dec13391bc9b6b09f41328f3c975336d45d490329b6b5ca45d4cdb5064a2ea26dad035061e40c2697cf3f06263b525d4c31323a52c365868ddb1a6609c46da4b0d961a370413e8d2e961b099c1328d3a8eab2c343aa8dd704ce2ea26ebc755237209f479c475584fe0a041348f2e84933f4c12487552015374e14d91629b7b047cbe28dbc9ba30cb48404dcb8a42636a6e2c9990115036608780d89507003400f812281ff03fc5414dbd8cbe4fa26dcc5910cd64d94bf28bb49b1b0964a1580110032180430381f926520d622c0c24b0b0136160098007024535be01d95209adb16449e5813726ce200cc414d6b8fb6025c14f4d4d822a171cb5f9408952f4744891827b243d2a0e6a69114942300fc0208198940316142524947ae820d8408194b090c74ed43bb47db804a20a43ed90ae9053009485047db84c641f228ec3e1116e02341f0851c8b03009484c90a10ed21e4c851451d95220afeb41829f853e218c83e82791df90a7e83797b51dd907be046842e812b00dcb1f809483532a0c14f413b84b2076405081a8811b022c15f808d036657dc28e81ef02760f842c083f516aa1dfe5ac87419d222d122c0cc8519163a4463b4345807659dc0ead53d0ee9023628e811f03de0cf409d83e1011a20240ea84250796))) (q (ReplayFast.packedGroup 6 0x25a446688890cd205cc3d1889718ee0e0c3ab83770d06163463e814900ce4e52297c75d0ae204449e38773070605cc5f3841b97324e2c665438398ee3f3c63943818ae2171c1ed838102e6529c29788cd18a610fc39d97f5189d0e060888c43070631da180cc8b02e60f44a5388cd18c21cec3ae830085770aec0c9433b9daa106c76e42bb8576295c7488a4a8577104c15d833b1d220e021c1c12f072a0db45fc947b0fb212b4aea438198a60e549db884d18420fb48718be08677104c15d811518c225441ca873b0fb219a467692f32fea3362180c773278e340a0c9c38306020cec1c081932dc10e0619d862307050cee180838318760b2c50d43018706250c31196e108262bf41668301081a0f6c08a89030eba04dc602942d06ba0d8439d87432e6a5fec62c841920650c06b708afd0b12171c19d8c050e7604541ed8301149a13742e3808b1ace1f943f388830fa214c41c0856d01922d042838b4e8603301439d81370eba14a41f283f108320d741b082f30602241caac90cd0ada62445a0433b8f0a0b341ed833a95fb171c58b816d2d4a04541ed8bff031230143f0873b1d3623442a1856d29c630642838c2892870e0c4a182cd14374f6c08a8529023e104c04582ed015602e476a4943a7b6162451081150ae20f6c50d8c0d294e58044a18bfe94374f6c51090f517fe4fbc05f8c7918410e0e1c18d0b1d2233c21c1c38314362bf43d58b591c520f6c1f88fe71499286e1c1913b15fa1eac1ed82cd191622940b98a1b0eba4dcc9b0884b08420dd45da942d174e1cec34496010ada336250dcc8b1436318289dcafd0f5604541ed913b27de02fc63c8ceca27731841f683db059a44dec03884b26c206140568ceca23f0fc41f68b20a17f00440fe4383a17e0e0c3d58c1516b12bf63d58c368707447c85f87ab07b6322c61b88a507060ddc1668afca23f42fc3d58c37223e0f6c16683ed072a44ae8b49806a23f104c88ec2bb18c142fe3d58a568bcf6194289419396ba05b41ed96a526e6318c3f08c051d361cec46885430ada064c66e85070bcd316652685c7165a4e94b0093610ada212c5a084210c4e0dd457c4903aa5e13742e38903164242fc3f087e51d3650fc44194d718b2150c28385352227314c21f8c4e9207171c9ad8a1b16590cee04593db2dc2171c2c98903022a0d8c6b387e5104a220c889873b0a620cec2b681d716822be488cc6890efa6242889d6e109ba17343cc86b30172022c05585891ace3e843f380671026444c147459389ba2c840b6859318b2141c86f511386c61ddc40b8f6d02ca1d6418f92951ea52f7e5ef806b2fd143d60888395273e359a86fcc531c5e313a85fcc4302e64dca70cce1914ad423e5258e2f148542364f88b4519022d02757c3eb149938a65ac96a518c138665ac98f9191537262b3934f2885359e4308c890115340e6458a5719b24e2c5d34c1582da15c41ed8c14990704dc3ae908c872b15c41ca4c81825e0db495b4c79815a639c957490382da4ab49ab890298df15b4bc34c2b85c662a25e9cbd318820fb46054c15977a4e7c9b94bf98b8e4d7c9b7897297a70fa41f38bfc971b3f1c9d7918683cf13940f34b738c36355258ecb1d21852dae0d4808a963b107c854425185220942581c529023e104c0df8b0313d604541b18ffa96070444a734a4d82da2932528d42b1a2d29369b98dc911a129061a090a4945f45ec37d917c943705cc1e883e726e64d84425980693df0b1c42584208fe3342452987f113de0e146188b55217e0fc4847808a93df342452988110fe227bc50d81ab1375286e9b8808b07ba02ac16b8c3119aa01b450d8c5f27de02fc077810f31cd286e1f690e322d2556a4f7c7f1102206ac50d8a51190627bc8558d0293df0f440b98c2f26e2334c165806d13dd286e3f8881114a630c450d87a91a09286e9b882cb19aa01b467485c9015a13dcaff87cd26c221cc64249fd86ee5e924f7cce909ee57fc581834a937742ac682489baeca02b46744887904633a2439c17307a2062a434cbd3030920464088d0690c30f74045483b837651da408cd090f4e1fc60d58cb4836308048a041ab95ce1fc40d581b12dbe2d523f8cce90fe213ec056816d0b92022c61887f3ae0e031444d41b1990a06ac0d88ce9015a06cc0998c6f18611fc60d595f71a09147e0d983a3880a10bc1738ec8869f5ad474b41b1990a2d540d58ce90b9206c404587af0fc23a6ca7483a2836304dc1a78c3109f602b42e483f731a21fcc2b4854300ce53040d8434fabee2c74615834f29d10e8ea458bf8869f1fbc9b083d506950a2e05883d70d6a092c162828b1022205441c88732972437a0d5cae707461fc49df81ab074621a43f88ce9015a0d3c17380b90f0a0f842e693710f3e29045c680890e3e62821a7c1ab13de33a41d18869015a05b49b8808b148202e427b9119149a142c7a482c3143506ae1d188690fe233a41a7817b080606dc0a781ab2906154c09e85eb0a1602b4217957b2fe60b9c5c68e18869f0e8c43487f119d21e141f085cd26e2022c3cf80b901620d3c173871f0e3a2e3404496e11c5238843b68d08869f1e142e683e10f3e1b0404580b126e228bca7d8afb07ca27f41a788610d0a1624b70875b30a6142c0e680cb16e50d3e3c285cd0f3e1b043ce808b26e2175c1a7850b314a) (q (ReplayFast.packedGroup 6 0x24b4afe436b85b200cc03883db06d61d2c3ae938716aa341467485c3082633542b984f30bbe369c297474b96aa34141ed8a531aca0e0e857888286d7104c3a5886916aa0f6c62f92ad311e3a6c084884907062e841b58c3090d3170c5aa97fd10d2294a3a5cb5118b60f6c0b683ef12061fd216cc0710e960b62441c37712491d2ec00888285b301c401988832746042416c87ab18c6623c5ae42d9a746104c5ac82d908164cbc63087fb19150b665fd816d0e92173c3c2879d0796022c16c8c63176e1fd216ccbfb05b21fd463046778b061d2c33b497389be5152480c3bf2aca0f12434c3db304500ce038803317b25b8426e93db0b9a21a49ec8ce9011602b416b890090d31734434490194a633546b284ce90d3022c05582d709ba341c529810f099e359c66a87e717d621c46748cf70b925dca315c5cb27b2162471a862b0ee920360da94468a8733740568db28a8302b41ba8e7e8a7f022cbef80ab10d21082270cfcd056a490a07dc2e32ee100ce038803301f61d24b1c84370b32138429f87ab180a203229fc3db2746042429f8903088514feb1c8437130652b4b0644e181f616641ed9639086e4e8c08487491382322c6028c6108860b8ca568d0a88870d8c1f398070f4621242ca90ee81f7104c6748d05190a172405684fb10e61f849b090a309c24f7444b8a53118a177c66a85430a821a0ca1692a918bd00ce038803307b603ec9d185db0a421e140bd85cf0b761274b1c843d0212110c056929b28e60612221c54513560d6a07dc54513820d6a061c0c90a7d00ce1ed8ce91a0a104c441803318be4e0c07d81c2806713ec05685c9136e26e41b18c3105960fb42108e7f1096213c428859d02e205bc9b0886d0fa24ea474084b9030a03cc46286210066110c061951c91075bfc682480d8e92173c2c189751019138620990a306ee230477484f309c2019c66a90b319ed0d6e9d187490b9e14842ed817b0f0a0d6c3cc931b2082111a0bbc1772b19185626a80ca86b71e14c77407180e2104c4d380ad0c2a104c1ad80710faa13745af8a0b1879175661c8b5b018a05b42ea877f815a33ba239c82319e50d6e30a93db00e20d6c441861514b615c49b8877e86b7220c30a8071082630f44d382cb08e6296c0da90e92dba520c26e850b017e0d6a239c0710826269c05688830c2a04449b8886108e6337a441c61500e2104c2e693db1106323c6878a5b187a0f440888571134e31e43bf80c917d63402441c61500e24f6c2098d0f14b6269c08890f518ca4fbc05f83db18f11dfe03885c70826323c52d89a71202337a3abc1090309185603886151d2233ca30ac0711a19164e0b6817316550e06b70942d0e361734b73850b019636e43c1879f0e4228241c083a9011602e4b7581a88a5f07049b343818b2219ac09b875d21b10aee20790c4832702ac7a1407180e20aec0c9859307b614bc1c082b914123014a16873b0cb618540b98eaf168a38bc5a0452f8b2614bc15c8e950eae5a940b690de8eaf104c2058b2d0ff62c8230acb7f18e641fc63b45938f0a171c1c093712dc2173405c808b10c202ac30a816d03161f8474d92ad0b261d7409b942d14121c6c39093070f3e06a43a0c3a707520d7230acb4111062d121c0c52f0eba30149c3873b0efe05b430a856b07b60e04602461599b204541ed936a8a5f0f6c714874102da14bcb52937316f22ffc9b08375223e27ba297c16d0ad60e049e344718e361c8447b438388e207049cb407183260aec038852f070605b420986151c321d5c51a452f982a0e0e209861513e20e0c2978e1892a337241b04383965a27c4a538b2080e3064c15d83830eba4e1c038816d182a423a038c3830eba4e1c4a88070870725cc1c185dd1605254629484130d0a4f1c08f81150e7625443ae8d251ff6106420e8fff1ffa0e9c7e08025011525464a88973982a5a94514495193e22544590407193e22be45a2807116810e0e5ac8b210572423215dc19307060aea4b4c0ad08e52346342877c870725a49ed88d10eba30149c394ab0e765f7c4b9856b022a58041c149738b8e22946458ba7022a0dd43d1496981f623424a1c36306ea2dda481c2d705962eea07dc5910cd604cc07d48d1a7b623444b489032fbe25cc5bc83db06ea250a4b9c3632fbe23441ed8943941e137428084fb1c92332a481d3db11a2250c9ed88d107da240a4b4c8d1278e25a44b98a1b1d220d8c6294a1b8e760f6c210884b0cd2635a4b9c2cb120525a6468890307da250e7488c5292073a4461048d1986e318416583ed022a0f6c89b40fb8eba03ea444c4191ce1106e1438ef2872b02b494d433b85ba01ba180c96512ce008a15dc19305760c04b70850b26e2292c2e3852914865c8452781150ada2a02180c19305760c040c993710676282420d837716122f7c639433b82224dc419d80ad072a1f94c6e439582220e5219dcc77294e314a180c529023e022c05c886102224dc420983010156101c50482e9067501be27b806f2bfd106e20d8c7691070454239c47303090e569db8883072a4bcc62743018222171c18080ab030a1f949db8883072a444c4b94301977e2f5c6408be08577064c15d8300858f0b1c3d1c3d125750c061808a3514ae05cc3abc3d10ad60e040b997f5211d0e0639d88d086030c041c0852f87b615c4088852f0e76) (ReplayFast.packedGroup 6 0x1794bb58e2d0a42175c0bd87850b7602e404584a5129215023fac03712f91fbe2e098d08f931914c4243cd8b5e0f323abcfc32b0d1d2e9c190a0877b0ef45c94675850229f2316c75d0c5918de30d898c8bab084cc224031896600c22c9c7591bf5163e6fc803489a306ac56044bf8b5a1342253c7a9006900ce3b280328153009c054449b8b1e6302239c7493139110e04e8a6c87f7173c5e743d18c52604a1e6c5a7094d0e560e7849a866f4d8c3cd404f8b6e013a166d16d1f960ad491442c790be2c5a0c5c4bf056a2f5207bc0bf2ee901c69a288be806b01c4019803501ee1fc42c592a710c203dc0388033006a062c6748c5d0fe2177431b8b5281ef00d407b976b10c24dc42ea9447031600cc20982cd066e06d494f82c6866f00cc01a83fb01ed0b366208c51189a1d2c0b985c9036a289c94f82cc81ef175401a944700660cdc0da83cd01ee0b8c1ca8cee81ef03dc01a9447066e06d401985d50b260f340c58e7d273613742e5857f08e60cec5a140f78baa00d49cd84dd288e062c0198c4118c60f440b982e318a202b41a587e70fa24abc07b8675036a110a33ac5cb144e01b46268bfd17d6032462b42c78cea05cc019818b0baa2f4c01a939b09ba172c2bf8757058e0d2c16587e5182e287c9db90e48eaf33946648a490f92307a33ac033031617545e98035273613742e5857f146631d4605836d05960b1a2eac035288e17540da867487f75dac43083fa8e97314458f8eb918ad19d60c5803318ca2d7c67983db0c6d17563c28035288e4e6c2e5857f0a42062c2eb8033082606ec94f817b0b760cdcbb58949011656e4252854193361c7c1504337806a172c209818b00664a7c9cd84dd0afe3194679833718560f6c163c0ad0b920b1c21044738b9202b416398068887062c0198c5117fa318c58f874b104510266138b1501922d321cac18b0066318c31b8b5a870701b427580f6866f0fb461e42dd80da3a82166c10f11c10b1e425885126c23a04a3a8184831700d42ee803300e217340c588110fe230bc9b8858b0bca4a9c66984dd0a162d4c6748cf5184e0b2c42d418b882600d40c58e2d00660f6c6798033006a30f40c58a5b0afe00cc1bb810f058e343c16682dd0cea02fc63c42dd8b9200cc3d18421191e213c9f787d117890b1e01a85cd00664dc42f28cdf09ba0b2c0368b0483170b1c0198c3d03160fc45af418b80660b1c61e818b18560b74019847316bd0b76019803531c21752163d3db0069062e01a85cd2ed620ac430803307f500d60198d0d006601c420990ab031600cc64782c7070616140c580330b9e00d49d6984718ca104c20487fa806b0f4416385c3006601c42098109274a1f843f287e726c220e44128871112e2314632836305ea110c1f3833725660b5c16e89a7006a166c1ca42c7831600cc6478383058e5df41c1875702660b1c01984130b864e943f393610fa2225c4628cdf160e2eb44d3837505ba02b427d87a329b203ca163c033058e0fa473442c7806605cc16385410c570b2c73445418066104c1c1818b079a170c3158cdf293a269c2a08bac8c5700cc0c583cd0b86231444b9361069633ca163c0330c56104c1c185850212045c7ea89a71cd200cc2e193a526c2225c4628cdf05960b1c0618bad2b3e34023abc0330316323c0c580330eae39f41c183cd0b9e104c0e085850b86102c6328b5f05ea4d6c85c810930911d5e019818b191e00cc0c583cd0066104c0e085c3070639a45af977d1b6d0b1e2e18375058d062e1c1803308261fd4434887307b6022c05581c103162d5c0b68e692e021fbc9b0875727c9062e439841303821fd40198869011602ac1c18585094a0f6c2e18b5f02da062c9b088971ab2337c5838bad0172075c77344618bb21d8423048838ec22ee2439c86927de101c1c1817b0bb604dc3fa85850a4218ac01989d1139e173c3c2891f0b762fcc25295b900c224ec2b3876117722224150486987061fd42c2862b0066343463285c307b630f41f682cb300e213c42887d12752356466f8cf309f6030caff8e811a02019c21e850911b5212624f89728feb01c40198d08870700cc52d87f5006634345af83db021e0e0a3fac03314b600cc1ed8377021e1fd42e18849191e4e949b0884b1cd20fa41658420909300cc3fa8413021e0f6c04581c3270602ac6328185273e42b23fac0331a190e860b983a131e51d2e1f683f1163d18ae01984132161188e21c843b21950e0692191a3055e3f321b5cbc91bb90ce63a493a30b9e4f0c3c290410f310b663a490bd2c7101be39d8338806701c401982d906d601bc3a4862a86770fbc3fa406f8b121d2c4aa82b900de21840b68ce906963ae43f387d12dc2142c5cd833b199901be311874b057216244aa8ce9015a17245798b3b05ba01bc3e6936110e60e04592474b99d20f6c5aa863718bd19de3a48c0489e74b5c0b4861286d70b641b598d90b320dae16c803300e22d541b5816d2dc2137444d8c2c86d72d541b5888718610dae1f88c3085b300cc16c836b0b06173c3a493a32c724f0c3a88437008e13cc3ae8c050cee1dcca618dbc89e74e8c08484f30e96623c4ba852e8e9724c4297d639086e57f2279c749278e250c2798bfb07b614ba2b9d24922660c7c90c453fa1ba41dc18f90b88a5f1d249e393a3021214fa279d639086e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e4986887930be217a32dc925099626ac05c84bd0c5e073432d8437149f11cc984465b925a21e4c2f89430cb524964968925099626ac05c8a4f0e511f7e7118ea51d4e293474f80310d3212cc31087de949f293c241887930be196c0738f211ebe082c20f8b88949f18bc98686910c9a217e32d80e71e423d7c1058b908cb7388c7528e6b1d263a7c104841f09662e02265c0b9125a26ac11684cb0d0a1a24986865b085610c442f8a4f097a623443c485f83722b5c42f8a539c463a942598e9e949f14644a189cb9c4603ac0f1465b925a196c4a180ed01ce12f42898f728cb7388c7528e931d3e107c2598ca0899726ac11680b9125a132c4e58879124a10acc4684bd1536250c753829d1cd5132e4d5822d0c5e02e40e687290d0e19bc986865b085610c42d584cb0a161734065957e899724b428885d9097a21e426581a1138a197c6e589431d4e39ac74f829d13e5250e0738f791eee250c79048799492388c06e8e328cb702e44d58687261a293c20f866f0c5e196c0e68abd1576242456387690cbe1e7c2e784d1087e21e40738f70949f3d7c0738e92949b63347114a4981c2039c7634a4381ce3a9a413c827187119669b293b50ef6153c32c405b810a02242c8805a9467283c53c4a298b121dea513c76d24810896112820b22f5206640c8e6b143f0824749481984161a56110916e85cb03b486840019cf23a9c735829105ca207440c8695260a000250dc0e11c99283e5078ea3044248fa507c22504463a4a505ce9301c23f3214bd01b052e0a547f049fd9d4603847ee49ef841244c24eac2c91535274e7288217040239aa4e7c1a12efd272e2188b1d1589271e47b890b806e242a47ac8f522e9270627d8c329373110c49242a3853a0a8c7da49b78c8219148bd48b983b24c84bbf817b117126ae05c88f6931b12ac8f8497d81da03847ed497381da49b24b7c645175e36c24a1c69910e5247e48f90f892632494496c7030dee49da492ca9b05962b1248fd16704f645f248dd16701c23ed2485c4871a2d240e3cd8dcb0e9d23ee45b8785187d23869b288fa91b7191c48548c58ca61aac26686e2914b120c986489d89f629d244dc71b06e122263908370910f00dcb2e488389f62752439ccc52f621f22434c6351ae921864e9806d14e5217e565806d13c5216e2b88bbc85c3327c657843f192903ee07d8cb705c22e121f6c85b07da2a341f38a8a90b72ab454783f31545216656483e9953e0fa455c43ed87d20fb455044f5aa8e333c27a8ce090a301fc288484f818a031c54a483b95b610fc5674825815e2b6a264d1cd24724a042649180901b3b3c77b852b1e011fee7fb8ff104f640123f5c02520091f5e7af913104da468a20dd0d5083641d23eacf5f0f4744c414392408d9b00dca42459584f23ec22c7d90103ba01140b0454386223cfa034c0690fcd15068a28311244d14a664b843f194113ce8a38f7904da46ea253c4892a965e5495e445d811a4e021f8d635035d0f6eba08bc903f10e860629654870b6104779434f80d62e221a3c11112d10b063af830310b100d620298bf0bb60d3a002c4a7006a00140c89753068d01be8f08279226100d62538005186e0f6c04582c1006a01bc1c28005114a322c08787a30b2a0e821edc005186e022c160803507b601bc2be8145000a104c5ac810f223a542c1f6912a87430fa41d043dda1ae0aa484d4347806a01bc2be800513fa2d62037c4a700dd0bce0e08166858f3a0c8f9846b23e101be1ed806f000a0b1c1658c36858f001401a8b5902da30dc1f880c50fad04b6741812981b63f1a037c4a700dd049e0f597b10d990306b048f7480df001401a985d011601bc01a8379000a03044528c8b186e00d4c79884b26c243fc1e740c1806a00141bc817b1386270409985db0156030468285210b0a049c9f78785123e173c25295b90b76018449d856711060a82093c0050156030468285850a4200d41bc817b186e0b041ee85db18c20fb4c03884b26c2061408487850b9e1294adc85bb275a24ec7af87930541030601a83db307d01be253800514ad00ce28587d4800b001401983db00de05b42c788110fe2162c2e685e519d2137428580ad1d725d94611406f81820f6c01a806f0b1600140198ce910224dc49ed98a5167613742858b4710be2c42060c03507b6001401987f100df60fc05683ce800b00d43d38035079e00140b683db06961f8474d9701187600140b683db06961f8474d97011d725dac6144005806a1e9c002806f26e220345ae406f81825dac0378b5c818300142bf85cb101a179426e8b4f006a0f3c1638b4080df2034002406990e212da002c5430b96104c41d80350f4e150c2a087fb00de043c01a857d06f20f6c233857f0b9614a44e589c7079e32342e480ad02e64fb49f893fb0fc21f9c2a38129025a01a443b88710bca2fac26e8cff093e5dd496084b901820012037c7fb0b96150c2a087eb0afe175c0bd810f006a15f41bc83db068e14844e483cf015a06143f28825276e2204ac98c63024e1174203891f09e60bcc037958e8ff7150452c4543806a1e9c3fd854107b6043c01a83850a860f3a3fdc541006a1e9c52c4151aeb205422a0c03506f2104c2a085cb27b200d43fd83db079e02b41f18f5e904722744b747fb8afe172cac080b511a6246a2a0c57f0b96) (ReplayFast.packedGroup 6 0xf724c6c4ab24da26347bb4b4d895a3dda5a3d2730566496a5a1d273056a3f725a0d38925aa136c2884b3b96422cae213841a964b3f7c76382871f5d2c8689e925d163f0a1c7b741f783ea07dc008968c921b1fd4486828724ee0ad47ef4b15935e106a582c8f922f92c0e33581fc95c739e475382af1c650f761ee908a952b2b8c54a917f054a46ea571d1b124be0aa48ba4acba6f21424c364ac5a2f643e410e916e952b0acc156916293e7136c29bc5370a2126362569266921b451c15a8fae91f33c8414390f88feb3de415a8ec68dbf49b4353d141050e3dca255d763095e12ac7b842cb859645fc8b182af1f690b2e1658d1b05523f82165d1bb056a3ef2151d26f056a3f6a018c2cb054600c42e6879f0f3623e431c897d0d4e47dc3c0890d23ea1fd45f586de8feb1bec56b8acb261a47c421f846d09662b8c7418f43288e15fc3fa8e60921b5a6c00e890d178624c47a148f9854600c42e6879f0f0a2942353c0310b9a1e7c3c282cb05464dc447c872d0a16294498691f1017247dc7a18f590966594435348f985460b2c01885cd0f3e1e048fb897d0e2a5464b4d91f3086e263448646a795a22a4c0648fc680631a9c16591f7006247d437d8aec80631a9c15180310c8e4d3468b86a90d4e0a8c323934d1a2e3d6416580310d121e6c3a494af23e223e44f946a7854600c448c86a7151e1e6c3a3930f158a3d62547c6470d0a2bcc57c4a1bad4e142406593b48903190c3304031859647dc15180311436120253ecc632c4a2aa250dca9f15da1bec38091f523e6191c53e98c5269a286a240c2a3059600c468b91f715da12049a64a1b845a4932315c2051d051206323812d8df647d203cc12d1e8500c603c803105960a8c53d81291eb21aac24086e32ca6191c8b391f504224782240c03100f204a47ac82cb1e8647dc54791f3095e2b6a094d67f0f3501e668b88f7012e0b2c88b8031054629ec05a8007006e3a0c10f820523ea354c8b340318c561b9416591f7054602e47a18f590d56286c3968a8f0dc618fc8fa861703fe144423386631156215c01891f12c861204741807902512a3e15186ab0f3618e457e82cb12fa1b642848b03261a173c8f8883b0355286e15182cb0e2a08e48f980e91d0523e6020822d016a024c926462b85462bf43158d168d4f345c97588f685970b2c5398aed11f20b2c39685cd0f3e142c3c282a30d4e29443718653304a3d645478a9e91f30b2c5398aed152a2be450d8a95054623e41658ac58e5a117e57986d908bd2a5650d82a30596246454f872d152a1b64396845f88be144254ac97d20f22bcc36b8d171eb2144402086271589286e54f8a1b059229ea50dcafd05961e6c1518a1b0c722a54a7d4a1b94362c12588c9e700da2b3a582c0b91eb1282e4fe876d1415286e57e879b054618ac50d86032c3a2c12583c40303792c163cf8dff304905660af81590acd286e15192eb0d560b2c396897d0dc61424266930d10f2297c0f68b030b9e27cc50d8fcd1fbe3f74763876d09662b62581c79f1bfe197c00e825e95fb2b24540caeb0f522bba4bec1cd03a2345a354c6472d02613c7ac800f15e50b2e15182cb2cc25464323879b0b561ffc36e934d0d521a9c68b8f591b961e7c02085cd2e2208b4540874e85970b2c4be4af9a0da345a579c1d10d5641e247cc8f90592259a4beca7b05922a7a165c2cb05462bcc15187151a2e3d6411c804111aa25f2579c7150c5608e497589ca8c5723dc5288097016a001c01b94fb08022fba165c2a30e2a0b2c34295190f3618ac2e6939b0f3e1e043a7462b8c562b22528cd170d562942540ca81151e2a6a546c64726990b2e54682cb2ef12b1605a90bf151d2b0687b942d03792a5668b86ab14a210044a14a8f80824bac05a80930521272e4e789ca951b2a3c1648a7094db29b41224219843208041069142843343e410c917a951739a46094a818e061c34539951524d929f63178e4094e71c0c3849270905b5f7c49c82d316c9193e35592833062546c12f445f8b1a19aa03cc6ab1c2220b4371813d00f2176c327845f2611297e7b880dd1fb1293e008825c94671db49714291852a3ef41488fb49437037414d8f20852b0a546e949d59c660a5473c49cf81da039c7b949b98c8e18bc348497d92fa3a840728e32928708fc32998528fbf286c7d146cd8d9a091a151c7df054647dc8fc86e915d924c625984af23e222948f94925856a23c64278a5e8fbf0a8c4d587290e4a22948f891f70fbe23c43929681135523c64d58725054647dc343930d23e202e43efcf4309662b6a093c645024d107e4ac81a1052d0a8e496841f0e4a0a8c4ea8a78854702e420f87df0e4a3d6449689b9125a107c39289ab0fbe08ac1518a9a8fbf107c392892d1466107c05c8f590fbe0914215843110f2217e04e89ce90333de414e8f208fbf107c39289308f930274bbf441f935659dc20f405780ae02040ac8430899732846588c971f9e32da151c2a322fe0a6c7f0441f899626ac97d841e80bb027402e465b9286388c7528ea7149a3a7c73586990c421f24bd688f0883f107c26580b9085610c443c985f125a21e4c4684bd128620647118ea51d4e3a7c73584b3053a2da220fc4cb135602e4492865b0196217c34184670c5e0734527892d0fbe039c7af841f04422e1a42fc9ab0996)) (q (ReplayFast.packedGroup 6 0x24f47af4a8f9c4609d473c4a4d813602e43e28235149a29ce7ef8ea501b63dda526c09b01721f1411a808b05562eec37281ff0c2e04a40288a4906160b2c38c865094931db4b04893d84ea468a094cea31cf238cc0948e928557026c1558237011602e458242ab8556022a49bc93717850aae04d823701721f141558f7704763a9449e969901562a7c20d89af178527fe21390d4927f03a4936493d846e036c5924937935e4352155c2ab011505160a281c28d533bcc06d8fa28ca319447b980db1fb5194607480e31d8d17565b289af1c9914c654d800518210aae04d82ab046e02e43e285310dd22a344d04531846e1f141558a8d0a61174e89882871ebd14c611b823b02e201440ff89a1024e2c8458a8237121a30ea262d243024e48ea22fc2b31d390aae11d823703fe1b943908717011602e435389a10d32062c592829182e201440938215962a2c820b8ce5f050e388a0b7c2912499026e155809b0f362ff44e341298c2e131204dc2ab042a026c2e9812908be04b45d1893f127a00c43cd874914921cec5ce875b022a48544ff811f119a408471f905920b614c4a48817102de01442ea802729ed117e3f6812d94e604b48fb41298ba6026c155845f025114de8548fc717ee47ba22fc72d15f214dc614800f08bd14de3cd87490e5a23dc04b80b52d0a003c57986d90ca214da094cc310556085404d86a916ae10c4215812910f2247eacc988c8d5347d48f0876d1759174e04d821505561c945eb8937042a1fb204dc2150556174c8be91670e06026c52687ec81370aac2e98e6b22ce026c38a80ed22f1026e2e9917f055645f48b387031cd6085404d80e72d023c8204dd17d123e026c87c45d3842a0aac2e986a9149b24dc3238a4992fa1e6c3a1874715f21aac4a08af2926f23ac018892d8f361cec3a48ba30b862e52298c79b0e921cec2988b9c8d530aac10a85d3125a1aa468b86ab126e1c544be84310856294420181bd124e36e249bc031000a24dc547492d9862174c10a82ab125a0aac39486830dca1e6cb3f92fb0a2212f432d492d925a00c43cd87492f3206ac08a9034925b2e043cd45d3842a0aac2e987ed11d6191cafa48eb925a30ac8fb45d3973230c42e9871511d6272a2e9c5d317321b9410a82ab0e5223ac5ab842b086229240d0988d2dfa12f4a0c865a91d75a0461845d3973230c43728215055600c40028e930ba61c54b4089ca8ba73a9c14e86452d023d6452685d3067a0d0c1a08e9d1d1e0ecc4754b99855630c410a80b91e8647dc4988b98824f1a64159812698630aac4d5405b8ede1dc402d420d9862445a02dd40500b5082e673820d04163a8a615c6e923f11a568b386951cd5085610a8c2b186e39ac155916722de088cb3b917a986f0aac615869522cd30ae10a82ab185627ba50fce8323e603a47a149ef93de082c50f49ef9d06083c8f04215855627bc8b390f9042a45ba4f7c2ab186227bc88b4c31840608048f0462b93a618ac88b4941ad422502617c6390f3530ae01d8c29ae221e6a613cd752cee18e43ba4c2399e202b45764c219e423d7c1078e2285570aac1754c199c9a305677980e921a12ebe83a908b0406430a595c2b305622684b4c8b24855741b415544af868242da155c2ab011602e458284af0e321c844d08b2b16420accc5e8a9f01562eba257c0b90f8a0aac60a898d1cce12bca8995c3001258c46ff44af81720aac0458b05134212bcc5e8b3a982b0aac04580b9160a1f1460a9699164a2cac59082b118413056155808b01722c144d08c1516420acc6104c159656022a5c5ca9f000a304a155c2ef20da30545c582aa895f12bc3914b8b8e2e2b12155c0b91716308c0028c190e461a0c1558bd31996140464f4c2385562b6a5c5c0b9171630663908ac497172bf40028723194a12be4c6844f17164ffc60c8205228a12bc7864c199d4a12bc7114c17a2c6468c1078e78982b1e6c5ab8b818e922e02605c6d920f12ff601d971095d314443914a79996e0014574453194f22e8c08a85c70ad60614963853097f729ec5c4c00517112e0653d800517062e147488b8097f32d445454bf58eb6191cb5392150106090a5f9c90717cf1dec2c6808897c3489c7aa828722490aae5628bcf1112113c1558bd297bf5d0c1214bd797aa2f5a5eccbf51be92f5e93886e924e52f5637786fb24ed27064e08c1c97a75d3c91e4b8b97163a824d9c50313652f3e5e7931d22dd2f3e5e78205313644c25e7ce5f04063a4a380c70124da1bec93547018e021c1c9384bb780be38425b2ce79054a3a72255cbb709552b165628b65247e080c8a14b8ba28208148bc49fb971601b44fd4bc59d42388c06f8e32978749dc8be82b324b90a8e1519178898b1db42624bbf80be55ea153c2a7177b109c9a34bbba4e246dc13a8f74969b2edc93284ab88de3a7a155c4ab24ce12ac5a642a785560a9a5dbc46908d63a8a5d7cf0d040e3dd25d0c6170c3a4512155c2ab1f6a0a947de42ab85620aac8b14b9b97264494189901097270c441949042854f3f5c8ba82a723612e469c38db901112d965b28ac4970f2e1c8a18e5f044e44c25c3cb87043608747514b87a47e087c7494b7fa4e646dc1578fdc96cb0844103913096af41745c447f58fea3c825aac4452dfa17dc0f04b539ef23c841548f2e96a30b2c1eeca95135e) (q (ReplayFast.packedGroup 6 0x14a68f091f51e861db43bf45119eb207fc8fb91e123ea3f1c321876d0c2e014c33088a90f7650ec19e834123a660541d980190609117e026845e85fb04a405c8f59009a1c94396809b05fa110412242fd809a04a439680b911ee00c404d81ff048a590c17e84e1015a03740558fdd1fbe3f34321876d0c2e1afa17ec1ff23ee47848fa8f4323e2190c3b686170966645c35f404d825202e447b8127013608e4218842b009a23dc03c988d097a029c4e588a52ada196a053cc231e85013609480b91eb2144404e812711ee026c218842b0342033c026988d097a26a4343823900624c3405389cb0e2a196a053c68711ee4c3411c81c703fe47dc7418f4323e224c4013843301d218848f9871523f2191434c80a701561aec45a87bb0f6a17d4b33872f05fa0cf418491d28a23026c09480b911ee08e403cc87900f10c2e0498a6c856b04a4185809a824f04a4018809b024e02e447b90b1056a08e4096879b14f20014262cca10e923a4465842b5824e02e485881291eb225f404d84c511d604b435586470cfe0ad2262c127017242c4094809b048a00c40028ca111ee3d644be86730d124c344c68a530a1e12f4018800513221e6c3a48af320f232c434b852923e221cc934430b8472242a15ad6a10c1a41e2093c1290172026c093830b11ee07fc26293c70c721c947ac872d08821aac3728031000a25f4b21851109c20ad49da80ad13150ad69c394ab05691446018800523ee3d0c8f884b313164ed485494ab038513163928f590e5a110437284c489c33dd47bb8ec72c12185c6aa44c591ee00c40029643098a297c27080dd015a3f747e6876d194513867ba8ec72c122dca262d1f723c247d47a18a3323e10c2e094812706150ad60e18f590e4a1aac3968031000a25f428886db1815049e09480b901361a1c47b8239098a1c5437281ff261a144425e865b23ee3a0c8fc80510d3225bc09382b50a6d131647b84af9396287a22fc1290617091404d42cd825208fc04d42ab8fbe42a2153d3370aca4852094c12922fa0aac8bd8617145e026c0ff808b017223e4790823504ea39ac8b791630eda036c7da969922fe26dc33088ab10ae60649a29176842b46d4b0c8f7282530aac04d82150252022c2ea82cd17ae5a64a89801100120c2c11a82a712790c2e5eb809b21121bec9a68f7717ea289cc8b42cd81360aac10a81290d9e175404582cd2d320764380830b24823ddc49b8bc307661004270430b846a0764b4c808b03fe0c2c49f86430c2e12bc22f8051098a1db433088a90f7650ec19e834306822e5491144af846a5a640ec81ff084e0ecc2008c6312ee12bc5e2497797023a4a49fd23f168e0ecc2008ad324490c2e49b8f750c2e0c2a380c1d9013a022c61d8b2b1642100c5ef42cd81360aac10a81290d9e175404582cd1eee3f7c49b82b5056249dc92e95c30766100492084e195a6489a166c09b0556085409486cf0baa022c0ff8701046a24f43218617059a570c18584e100a224fc4bb80db1f9a3f5c3b683430cc25934a1d4977884e1aa249fcec71ebe0ac47b78b9908022b4a270ce931c660ac474e83b308022b4c747430b926e0c2c0288e22859b185c321808b16ca014418584e10eda198445487bb059a50ea185c9372c120c2a49ecfdd1eea036c7514701949a022a2eac097090e4be401b824288bf393475389af08bd14c65768005197904a615581290e02026c05c87c5046a085415581ff0a62022c2ea91b91eee24dc15289ff24b924de0558a9a8bab2eec3218a8f149224f430b866111521eecb338343177a583a298c2150252026c05c87c5046a14c41ee85d5126e26bc4bb893f054a3cbc07491b4927f49640748f6e926f25dc60a4129813602e43e282350556022c5dd8129054f1bec5394129813602e43e2823514e602e4155809b0d9e022c5dd87c5046a07fc0948a490c2e0144153830a8d7f198445588910d7d1c06380897717ad04a675186fb02511b3e17682158556026c05c893f042a49c47bb86cf2d3224dc57c808a8d9f3ddc7ef86cf046a243606d8ea48d9f1b940ff890d24810a4638c926c842b026c49f80b901161b9415581ff160a5a6499081d90d2e085411a86cf00a22d0c321861717462f143b68661115622441484bc580a213144d790c29747185c3218f791ebe58240938661173222a41a087bb28752d0e0289273024e496c4d790d28d9f4c8434b86e51d46388c74986430c2e1db433088ab1122022c148c0af0d6d0856b4c808b03fe42244d082911742190c045969913424c8434b809d03fe01542e980d30eda12f433088a911161b3c5958214960b24fc05c809b05562c1411a8b430e322e763288bc497333d541d98f6e97030d047474b4381360aac05c893f160a08d417386e503fe2d945c08b430c86185c270876d0cc222a43dd9667059b0cf41a082cd172b39bc3cd4b818d521e6c0e181c12a7e04cc99b8a8a96cb3a8c7198e931d4e185c029876d162b0ad41854b0581161b94526c1ff2112174c486c08b164a014c5d086430eda0c2c3308b2b121a22a459095c30f760ecca1d834117c124fe05c809b01161f1411a8a4d23723a947bb8b0524ee1c6449f4b0585522be60558a9e949b293405c809b01160aac5dd86430f8a08d437281ff0c2e292433088a90f762a3cb33893d0686583c4d79346927b) (ReplayFast.packedGroup 6 0xe14854403180ca02e447b8f5900a600c402697ff11d6026c09680650062014c02680b91eb25ffc47580a7125a23dc61480070076355c05a40a780ca00c4029804d01723d64bff88eb013623dc053812d845601e4218885f0855029e0298065009a02e47ac97ff11d6209c3f682c9014d03e614b8b8c81e3193432a89072d4e1b3204dc005196e026c85840c380be0684b9b40b5941e47d48f082271d05026e262879a80a701340298065016a026c21580b90456030c218891f00f1030e05a804d01f2194c0298065045a193c0328f59018602d602680f900a6019447b8a510ca610ac20080f080a70194096872d009a03e402988c5013602d411596e300f102d604d812d00ca271c1234053809a0194096872d01f23d644bf809b1a2e01041158653006200140e7879b123a18e405a865f00a65a5c3cf81fd0b9e41540a290790c4e61d20a2cd17151655dc74589a317521b8c4fe8a0b13aa1424612409b809a03e4b2580650ca6026c6ee80788137013404d80f8825b03e438a812d0d0a19ec032804d045a345c52886ab0466194c0e796531196208430985a72c9207f41608065009a07043e482aa825b03e4032804d2c9604b446d8078825b03e438a804d0ca6073c09696531aae592400b85a7104104b603296811a2d03e603287250172013403288f7045a30a40038d5681870104026822d2d2a355a032c04d025a0194bff804d052a08c45eb8065045e07fc0969303011602e44d0908917421904061914524823a947bb802b0eda198445588570656456c194831120b6489c08192e924ce5bcc31b94911a15030e026812d26060a54061808b046202e44d090890c822e845eb81ff0ba61a643b686611152222c07c8bb7097a1b2a07cc04d025a019405c808b260603e459240c385da019614a804d025a4c0c173808b00ca4bac45396992b864fbc0614065852a0b9c372804d046207fc096930300ca45149389241059a49dc5d086410eda064433088a9107a456c1888329244e416c9788733141a5cd492e833d071610641fe4065809a0a54118808b05ce04b49818065028a07643e49383080e070c05c942d2112174c1ab8b20828b0134096829500ca0cf4118808b05ce1b9411781ff260602e44d090890ba605c430b86410eda19844578837028a50b414d414595fa00141c481450d51030e0e0841a80cb0a54096804d117624ec04586e5045e08c40ff930305fa07f4003801100ca5a5c12e92db09b6268484485d30bf21a5c30b86410eda198445588af11222234061872300a627ca17ec12d009a0a5449d808b05ce1b9411881ff2606180431f86570caa540c26d89a12112174c34c86170eda198445588af1122223406194ab0537070c20d40c3852a022c0268231025a4c0c84485d30eda0b9c37282bd15162bf400286b71956030c3d9429585d60a54026812d05364bac476964b14e50a6e14a804d025a214c243829b126a306c39086511d490b360e090d4852b0a5417540f981f22cea14ac04d025a0a5432998312a250a5614a829a856b17dc2fc8a4f03f10a6e026812d05d21c8c0fb893b126a1e6c14d81f90022096412e82fd168255da14dc79b0e4624ec2fb86010c06096c17e8b410e9d0a56096804d126a022c98187211aae0a54b4b8b2501c61a9a14ac04d025a306c04593032d2e05c20f6cd750bee07b2096c0b9009a1f14114812d03f2001c0ee412d8f8a17dc0ef412980764092093c21d248103c6b4b81fc8137194cb4b81f8812350b448381fc809b026c0948031000a01348be916701220d0412280f11eb20a5479040f1847e459c38181ff059902460788765009a45f409491670e06026c0ff80911eb223dc7908281024e45ec09680eb01ba45e47da80e71cd6422c2208bf711ea45fa096c617082d049e02680911e4204a447b80f122fa459c3818031000a026c3428689025a3282048c04d22fa04a48b387030062001404d81ff0536049c11f96e32c7e0242078c04d0252459c07882b51eb23c84185829588860a5220bc81d103622b444886670cc2119c09685ec8617013404d8129056a09148b38f2111ee08e40738e6a856b03c4026917d0252459c3818031000a026c0ff829b056a0b36b71830b01210ad6166829b856a049a048d16722c609a47da816f281a0242078c129009a459c04d829b01e23d6447b8f21216208e4396872508820a5606e8fb481e342c4052829b00ce01348be812922ce1c0c0188005013607fc1a0917b0e5a185c26e82cd2dc645bc8b1876d04d21a6c65c908b038601fc64c8d5911421f4c0788295082d0d06094809b053608e44e3429b809a39ac0949167024e039c790412d89664c348bb4127813601347358129047a010446a804d0252246a029d6310f3d013609480b91eb204b40938129013601342158431017223dc7ac897d03fe117c01d823908862b043ba80530c72138414d8c6301ba3f341a08fcb0766611a14dc4311582110c21580310e5a1c943558a1b093206f420894ab07664ed44b3829b015a3f347e5834112d912660d984030932020a026c12901723d64026812d8dca23ac546812c809b04a405c8f59024e0134221845e85fb173c6ff404d85fa013409480b9013607fc294405383fe47dc8f091f51f8e14443b6861700a62c548fc4529806214a427080dd015a3f747e6876d19dd)))) (q (q (ReplayFast.packedGroup 6 0xb1c11284ab236a099c7b94225a36e099c7ba420b800200c43898711041508360579568840310e421d86148363269c045956b015e015e02b8ec6828b3f1c06f91f281f71a9447d40579e8603947b94001800200c4b23862300ae1a940e881450062000435295030116591c07d8d5b0fea02bc00080312c8e03ec02b80bd19e20d0415141458432051207dc031000203ec0c9c635262a054a0b7c011176503ee02b80fb047e03ec02b80b9011605c453d80ab1e8620645b840fb80621b0c02b80010d4a074438f8fc301f6051632c877481f7591c04586a501f60b9ca818a8b05fa1fd207dd64701161a94a818ac516e21fd4032c0ab015e29d202bc0310002015c0c996332dc659dc38d806480af00c400080570709017607580dd1fb5015e018871b1f861c740a2805d00021a940e880570cde1a1c221825d0022002400c875708ca00c4352871d04ba0024008808b2d1e59ec0e886290c2622c4218808302b21cc439a851680fb10ac03bc4012855015e018871b1f86051402e80010d4a07441008db900621c7404586a52ad60754b3d844f0e360744106847f091e19b403e80770e8a015c2b387311fa603ec0d58a7b01560ff4aa28ef281f7094c0b781b1322e12b467487690a5603ec0ad904c841b61c412e42018d4a57b412e4145828a00c431492bd000105160a2805d000200c435281d10c521c6c7e193b50d0a00c435281d11721051602e8031000242c438d844f028a19bc34390b103a200c44658bb90e8a022cab58afd05fa00147b98f71194a13ec1704145806242c438e814500b905be7a18f2104023c320a2cb57000255ac169405d832608f4112820d032605140b7803100025a3c02e8064870b18a495e41d59b26376413c8d3880bb00c4b4786290d4a074403c85190a2a619c338847d0bb222c40ea856700ba10aa185c60d033508960c98145047a2fea106c19300621c6c105c0b900c905be0b78193028a08f4c2c41938062000435290c682df00c438e823d02dd0196032819323e6273c750419381d203ac741416f80621c740a2871b011602e453d80ab00cb3d0c4e78e2280a7064c112400180a600c46b7816f000200c40298635039a0c2c105957d0eea4b549888743000e0024007804900ca1ff4351851909a6034c5ce420b861600043448053046e05bc05c83fe83ab1d644a093b482df00c4029816f00025b34ad441cb8d0a1a0c042416f8002014c106816f007607520b7c20d039605bc1228bfa82df082c0b79166841b00040e58053070a08341ee82390d12105a1eec0532cee0f7220bc10b07ff146425743dd83960f745fd43858002072c01880530d0a1c6cb44829bacee12ba14ac0050f562baa0e5c00100a60c2c11b8775006218d40e69025001e0ffc32c4129ad42072c4c8400180a604a40004225a3f21bbc8fa41938dee1c24939416f84160892000c41703fe064c14d805302de042c2578295070a1bdc000438594863de2000d0b10826145425e838501ce0bfc00042958536064c14a8d5a882f064c14d83dd30ae1fb45b782cf052908961128e6a87fb3b6c7b8852b1ef50f764f786948327014c094819286af03741338fbc853b1db4c8b4193853a064c14d8244853b064c1ee829b0062014c11c871b095d064e0c9803100a60a6c1ee86350116078414e803b16e2082ca0e835722c50e167bc8f211e5e388c34e8872832700c438d805305360f740459677070a29ec4e58192870b0e1404543dd806255f4029429d852a2d4c133829c870b27bc60b8c2106af099c8b342d381160bf41698f4285fb2bf400280b119490a6e14d82fd0617014cad4803085fb0b9c5fc416f82de356a14ed163053a46ea165c2cb0dea1c348fc42cba3e61bdc937405380a6026a032ce37293e1962029c03100a60bf405c808b09e60b2c1ab8219017e0af4b9986c50c1211cc18583dd00c90c2e37786f52c3e1464344812c80cb270460e8c3300ca30b2165c08b09e600c41658d5b0432022c185961f0dea27021abc3dd1ab50d0638386f524e502f642e830b0b4e16d405e43378e860cda185c6c50d46217217ec30b07ba00c402982e70172022c38f830b06823f0c17e434187ba2a2a185c05300621c7c05c8fc305ce0b2c54582cb0116014c01882fd92ca1b0436193b529560b360e182c885570b0c045405380a6026a10cc6312f91014e02982ea825b450c7ba826d236d021e89e91b104da3dba032c0af0431014e04580310e3e014c5a88b6d0172587c27d8b6880a7021c1558d19028a05c40298031086210ac032812d083e1bdcba3816f113627040d842c9948a3bca155cac5010e014c1558bcf0eca104c5d78427152a01944448bd30dea342c3d688d7111617c425e84ef2cc62f4a155c05305372d446ad42979062296a07dd61b20e9014e0188053013702e468c408797f6026c68c8087028a03ec02a820d82de2e2a07dc171028a221c0d8812d01f61c3427d8cf0825b08348b340878136021c5b889390529021e018809b02e21c6c0a286c1025a022c0b7954b006e3f0c4b28a8b0d065a5c6dc8086852b459c8c382a923f108662e0856b0d6106c68f981b122f105c610c91672c2a47d20a2c62b13a6459a096c08b2a96024c9ef862b1b8243e204dc09b07ba2e2a053d36528b1026e1658b8a80cb45fc8a382032485014e38e8ac4809b) (q (ReplayFast.packedGroup 6 0x5ec290857f01ae129441180a71c6a1e4c01e4151800a2bbc3d38151000a0b344f2853115ba142c9cd82a3000a2b649b88b0915990b360a880050b9a0f3c4f38adf15da2facbb58acf05972c245734151800a2bbc3d38005059613ac04582d7059a279456c991700da0ddc5848383099e2b940a887ce859b0b5c2758467000a0de41e789e716220b340578b090f9e133c0a88ae6859b0b5c00283cf13ce02bc1c142cb800a2b3c2e6800527b22bb2163c75d026e0d7a151c7f115c90a76433814884c30234a23423f9f7e022a119c36d025e0f9c9dd420d8f4e0b4a105c7a715d907b60028ace836347a42bc8f4083372cbc0028a6282bf060c77e4159afc64a7a09ac37f166903c61bf8cbc818717e4ac140bd9bc228546a340b5825605b42e3811127424d7a053c3b1210d027e2e290ec813703940758e1480bf03a476140539c42418473b404d8fe2134201ece1b1c5609bc70e4031804a394a000c001009a014c11782e900020134029822f007a377432b8dcd006221a4476964726620af405f86b300ae017c38f809101161014b1f8179025a58dc24e87d70eda343409a8cf281230354bbf809f09a5014e018809b01160134389871f0122014c01e9647014e2a2c4d380af017213cc60c8f2f135e0ab404340a78136013400080310e261c7c7e186c1039e0244029803d2c8e36e405c82cd0115026e02682ed0123014c01e8031009a591c000933100be1c7c1738e0d011602e40a2812d2c3e11bc048812d170e1f5c3b68ba509f62e5a048d389285a2e1c5c784fb13f5017e02682eb00a600f4018804d2c8e0004998808b00be113c04880b90fae04b4279876d0dde343a048c44f2c8e4cc4313821925aa146405c86c52c3e1a8c2698e8480bf000401e803100be0e12029c001009a00c411495a8809b000401e804d00a6026c02f8d572c960244395893515963462048c001009a00f4018805301221114302934b00be355c1a090b0813711142fb9674812341ec05340538002013401e805f1aae014c02680b517f5014e026803d000224d470680b91a3243dc5aa404d807a00c4026964701350136026810b00790136026803d0116014c545820d134d014e218842b03425bf4812404d8062000401e8053009a4f1c02f809104561e2c3c896471c724f7c68c409192aa2c0a030cb4d047d01360298685048e000401e805f01220184026803080c3014c3428001007a017c218809100b310ac0d081bc80a7000401e806104661dd40e7803100a6599401b8c0300b1014e0008061046600c423f8053007a08ac05389cd0eea1d2410c805f0122073c68c86a5276a0a8a053c42b088610c40618d1880c300f40ac92970c4e1d7400081f1048e00c4078821900be073c0af93a7171602f468c8e6d2af614641658fc308e6197cb488061163a0b941638c9680c30864b0980610f222ed40e140618bb2018405386a309a5057e01e8159252e189c00081f1048e00c40788219039e4e9c05e8d1901861464a148b1d05965f8464b82dd14750566000803d00be08b4048803101e20136abe81c3009903c602f842b0862217c06181a11a3208b404881bc817b1a94130819b0616238202cc78b0f224c7a02bcddd0caa01646ab809117cd00f600080bd00b200c402b822f11da21a46ee934b1b9a355c31186570caa03c438f808b05d20d0405c81b11186214cb2797050102057c248803d02b2380c69d829d1bed06c6045812d0fae1db461e81ed175903c600080bd00ae08bc1754057800202f401880f100ae3774329808b041637742fb9675269602e468c84650855015e0788031011606c402b820b934e2a2c07c968f0419015e00080bd0466015c0d8872b00621b042158431017208ac02c8d19116e01dc49d84032e9a21440de41b18062015c36086c3017a0004115823301e2073c32989430e2208045dc865f069a022c0d880b904150d363af852501160164215834d00ee1ce468c8d950f224c6202bc0f1216202f4218842b08be03c40188d5b01f25a3c02b885d0a324bdc03f8b0681e3000405e8059006203c46ee934b1aae18141a040f1800202f402c81cf006208cc115809108fe188c07886c12fca11f41c0816f06ad03c600080bd00b208cc048822b091e03c4366862703f9123e05e8001006211fc31182190456073c68c80570d4a14649da96a688ff016411980910eea08ac0e7869f0ca6250c9b28627001e020a1abc1531a3102f605c8031017a01e438f8b9c817b02e40008031173a25341ab80bc88fb086485a4341839e08641a093b517e50e06a5593870d990abe1698cbe83db2dfc1c08227043a2b8c0f684f31f5e0abc88242a38ef61634151446580ee07da22fc0310002113e329844e828b0514711444f8d3e1b7220fc0051501105e72f8e3f063a3a3a1ffc02d0c6d0f7695881be870b382c0fe4357839e1a7c3298a070ffe184a1a0d3650ee90b866688cd719d6137c67c4105820a0c12151c2a305a7001457642a3946e132a053c9c9139a029a129d36510c5066e0cd949e82e35aa4c5a400182e200c4000805d8d3e017211fd26b1d4211b4931423d998613d20a2ce7904da397a02ece0b0db9015e02b805d0289082e02b8357028905c601881711ade082a0b8c03100021c4c04580b92a961c3c0b8823f00621c44b4c808b0e2629ec0558056844b) (ReplayFast.packedGroup 6 0x4cc2ed9603027206bc9a885b3055601541c8839530aa21ec01d978287230e4434942ab847e06cc0998139031200d42ee816702c24b342c28693024601141ca887b30b1062601a823f2dbe06cc9b4830d031225649978fa909220aac242449188460c6a242d06f214e0c448524189847e0c340339369021206cc09985c32c0606bc0b580bf085a10bc1e582bd03121f9c3e88be501dd0e461c895a509350fc63739206806b08fc0d98133080a06bc09c96df17921ab401a987b085d00d6202823f2dbe06cc0999351035e00d42ee833b1ab6022c0ec82a30156302211fc005047e12142bb810f07e2312c44087d926c2117c5e6448f823e06121f8c5dd047e070c9c183f0890b001411f8a3e8843318c3d28c64847f1084087823f0aee022c22f87e526c24edc44b888130de314a11fc23f080a177404583df00020234ae585dd01160f7c000808d080a3b2211fc5dd08aa10842ee8485047e0004246c3d506770cec646423f821e04fc20285770b8617741e5808d2192022c9c987e7015605ac40985d10a0a3234217823f0917356c15e971a890b17743a5808d088511fea7d82e703dd11d62c690f088cb4f1c34282e730a618e49888345000e07f4b66445f87be3222210c42108bb177422ac3e108870004212c3df0115108651a84210b8616640458a5b0f5e15d49b088972932292a210c1ab08423a4451644218bba0f5400081ab022a047c046818487e300145e683e307d30f7c00043e797e23e7a1e7c5dd0001031e27180c6869f0a041a7409f800a027a170c3792fc50566c138158847b08f417043cd86462e4a1c2c00507d10e0e2d683cc87031e042c9436d857a284a0b4c78902d10d6e2ae8e4286af0cac6e3434f96ce19d21a6c00512550b662e782d8869715141ad4341aa861cda19dc7a5191d0c2eaa584bb091104f670681f5027a5182172c8130fcd0b8e00287ab15d90b7609983f1285d0b4e4898005131d0b365358005166d0b2e4cc84bb053d0a8e09980952522058214ecb31000a299a130c09502a108fe0d781d9004908ce81d92010a56484a106c42508461f6a079c16d26e64d5c0cb40c785b602bc063849f01e621d43e5859729190526003803b284e091201ec5c901620522019c03d08ba00ca105c7750eee1234a4b418d910a16744ad418581724254045415181560b0c776403d807a00140a88b3702da329401993810b9a0f2c0dd80ad1d7263646568cb517d6537464d4151807a001465280332dc213741e593db147e029c41787e10fca1f9c43b8865276e21c40a88c9b00da25a44998cb482a3001405685c92dc213742e6858926e22fac65f8cad093e637c25c843d0e061ba47d0933500ce0d3c22a980282931ad40c6409f86ee0d8c4eb406b8ada027a01ec03315b600f45648aed00d64f6cc6c8a6b15ce17140a48aab2f560b8c1e5808b0676601c2ce975510950526019806b31b22b9c01e8aed2dc22b6ca168c050eba04dc39d879309ba175c05c808b015e1ad46a394d309162b3a035cac9007a2bb41718917123200cc9c096e115b60f2c4f381bb00d62aac0a48adf0a0e2b3c1198ab906b60b2a0a4cac913ce0f2c0198adb007a2bb49c081bb00d62aac24f80f107c6245c48c835b01162b9c2b885c52a1651b43df406b93ce0b8cb7084dd06ee03c403581490fba4edc3e8884d01ea108405f93ef07d101ae4f38b1100d6189c53d40f182124e8cbcf40a782124e8c51b403d80665b8456d850b15922b7c05389e727b600f453540a780665b842858adf26e22b3c5648adb00da15ec1bb8b0915ce1d24078403d89ca031c15c8acf29aa21f43fb87d32f5253d45558a0914f500ce0198261006657dc019803d014e06ac08f808d0172022cc8b81151d9d029eafb8ad90b9a0234a2080b9150e06ac4f2811f28ee645c0898acd00da10fc70b84851dbd00f601995f700660f2c01e83e10b9a02349539441023e02e404581ab28ee15a426e80af0b8a1cfc053815128123534442859d02e621c46f384b482a3276c21f94d329a21ad44ef895f13c5029e1bf81131db100f61e58ce9047e2b6a019c033198204d4019c03d0b160f2c0538ca5159202b49ed98a5166e137475c816d195a0d2c01987e7197e1f44b928c12814f00f405380052736511c0da8a6b02a22b3c1e784dd15120b5c05787a715da5dac56f94d5018e63d443e4151800a143410540a7800a00f405383cf15ce2b3c41d93db09ee15bc54480af0e7e534ca6886b515be00cc5764135800a2bba07bc00513cd00f601e83e281e35b64993843d02120a74bcb40a7a6e2083201ec151007a28f46518ac7015a17241e585cd179a043c0c287e710e2029c64c93d917d614c4bb98caa814f02b408781850fce1f443f293b70af601b44a79589110263ac09580bf18924fbc09a403d82a228fc0a885d7079617343c28bcd134e02bc01e8ac90b92029c0878fbf0b7a06140268b370fce05ec43898b11b95029e2be80f1021e63ac2de818500da2ccc3f087e5192e21dc9db8beb110235e46548c630a8e03dc9f7403d82a20f2c5e689a7015e02e43c285cd0bae4dc4151983f009a14842bf80d7094a5dac71688231c6a05ec3c980a7007a01b464d42a3a6e22aec1bf806d05462afcbb5804d146e5192151cabb00da2f3405780b90f0a17342be85d7097a11d404f8a61009a))) (q (ReplayFast.packedGroup 6 0xb0415f83a308ee280c34742c18f2622dc05c81831dce3bc41958f0083b7022c2c78a9102a100c6160808b06a60f2c04681db00620cecc0080f30356047c4f381130fd64014b418a911d9e0a1c7f8403183b60d4c04682c1011600c41ea8405027e06b409c84778d1e1f6cb4b82e707b50f5615f83a3004a1f6c83e90db05ce12f21d1c2bf2d060a7c1738d8c857f108c15f820c8063023454883a30062108cc8440319522009486d86d308fe64049838ebb0062089c87543a3880a4e4c2d185b908fe5baa0edc353011a0b0404588b7074656a40a883a32a420d4c3cb87932b2e06ac07995a903b64c3cb9c9345058222dc045808d07960cec4f384770226108c4068ff504ce3fda1d1c0b9058222dc1a987930d66023404583d509220e8c45b990908460b9c38e990b03063bd47788a5b06f63aea248c7750e3a64221eac2c106a602341e5833b300203cc0d5811f13ce044c7e0817982f23fea19dc5dd04c20aac07785c3021e0cec4678b6086a70d4c2ee800107aa0b0405c849120da2a441738f588923177400080b906a60b043e2825928560064469860726520f321a9c2c1116e132c05c8d190bba00041ea80b9058222dc265808b05ce1c7438f961f0922110c04580b906a6279a248c3d50582022cc00938901e606ac24e83d3022612421eac2c1011617741ea980101e60f4c55c44cb8bba0004160906d204a002c26582e7046e08a41ea833717c64ca4b9344cb8bba43dc0de8430896b0994769852b1e650e1e13e8271204614ac8c543538bba0004b0f889d06a611741419917070e440a22ecf051e5a087479b435384e209ac785838715dd0b0626582c10f0a0f8420084cb02f60f149f7813f08ba17743ae980115f60d840d584b506a624d44f3873b0c4e0d2cbfb44cb8bba61fa262c42f045e126a1b5c13706d6126a25ec1d71d7512d620083e129f6593c0de88990581061609b840107c253ec3ae980f0b2219ac0c283611b0a07e2160c78507c210042ed817b27de0b041e293212c8e24ec2fc8902895b09c48c441198b0a0462255c489090e3e0a164ca452be20b2208cc1192edd127683589dc893704dc4a3835889330d941be8aa889232ac47e78aae891f2aac1fa8a6a891b28c4c118b26879b59041e68325061e40321b8d6a101e626f2197c5fd0c0a184430487e2859f0b3ca488109065e0c940b2967706e244d21fbc8f1109e0324532433b9ab60b7436483f706750956407876704a912168f0876d23e911d62e6944128ee144a22ac56b0fde2b62208c575153e2ae43f78ada87ab098424683d519150fce48c80f313850d4e3ba83532796546423a40578eba164409b8c051f8a0d843a1973500ad0f264eb80ef144900d6630803515550e5652b803513cd0e46b278cfa8697220c4d98cd709ee33aa18dc6731c110c363ad858d2fdd082e2c8820a85bb2d845ac42d995562a7c1f98ab8859f13ec2828ad685570a5c52b42a38bf60c22130caef15d61e94576423f938a25320fdc30325dd004e40186bd002605920b3d071062641ca079c45d0116098405581fb02da059c0d585c3047e03143f980f30545098613081aa81e70fdc1e980f2854713ec63a426181560f7cc1f423f9d22307a0fac1ab1d2207d43d28cf083eb06ac7488cf302cf177422a8166830b1644200875d026e25541b0805780ae05920b3c5dd0886059c0fa85910cd606ac08a808d19f6119474a858f07020614045905515060f2412c929117721a3a009c0131ad1059e22e816683f706ac74880ef1689059e0d580ef0bba07d42c881fb0e76301440b87750822022c1ef8001011a059cb49842e83f704542b596012922141464641f58356045407785dd037a123a0d7d8b9259626fa0c4c3d5032905e61958ff081df03bc0bd823f02f216140c480350bb6001466085750b9e1e146e5849d179a02ac6529499112e4d84436845f0212511494d418982f203bc01a800513260d2a0bcc035000a32d47488ca481df03bc01a800518d9052e30286090dba3f0a07ad89111a24f1a077c5dd006a0e2c1f18eb700010256010843703f500d607a80ef006a08fcb6f81b302661774045813b012a02ac1ef800102963034c1f8c431306261416181ab06d21614853842305b9052e620814b02a30b9cc84414b8b1e60e45be4095adbe06cc04a96cb063503d607785dd047e06ccb6f8173006a04cc045813b07ae000404a80f505ea0544ad883690295054629d909701560c145018eea81eb31942c08bfe812b5b7c0d981330276164418683450cd602544cc8465084603d20a5c1ab0b0a2f74c3540f583660c349b480390266580c09c81af0b72048c0bc895d05b103be11f96df036604cc2ee80ef01ea108c09d808b000202ac1eb833b061a309c04a95f081eb03bc4ac823f036604cc07a8261011503d60778959047e06cc099816702c2161482a82a302a2022a077c23f026606240d998b70b86580c0d7816b017e07d415e814b00ce03bc3e69361213e022a077c0ef01ea02ac5e0414b847e06cc09c80352dbe04cc2ee92b508420cec6ad82f507e6052a0fad84d047d062611f96df03660aac24882ab12b2062401a823f2dbe06cc09985dd03ea37341678bd130b10b3e01a842083eb059c0b092cd0b0a4cbc3498d8503ea210c5d582cf16f2429c52090848557062401a823f0366) (q (ReplayFast.packedGroup 6 0x5b3a00bc08b03a2073400681d3002a0efc065801701a226049b895f712f6239404197c5120a01b41ef841681a307440e9808b039a58bc0689622802f022c2ee801703a2074c1df808b2bf20f3a065c0cb03a2074c1df89828197022c0e881cd03a60f4c06580d1224a09bcb9996f881a3032c04583d303a2074c1df81cd07323be2065c08b07a607440e681d3233257ec8824095801e0744a784081ab5207740208f5880b30a0c8854035801e1e6c10c85cd0b121922010c5dd036609842ee8031001e5b7c9b4932f0266022c01a8ab915da245c17a8e9721f60b14125813b2306108cc1d401d83821a3a007c081001e274200bc3d30001003e00782d301a20472007c6090c1a184430285fd2d4227340a5811d0b9e003c00e85fd0116584400b809500b21c4449386b900424c441854059823a188c02c8545138901663118fc3012a5844045811d00420dc450080590861008608e85cf0196176421b800f0876148c3c9944b0952607429e4017ac22022c08e85cf001e008400e86050bfa005c6ff968b03960b9c4b3812903f207841ea8e710d5a0a841be8eb0836b17345f5411d823a0fcc0a541a588063bea08ec11d0102032c28585cd12be4dc4c52858b047e069402681b70d720804484898b130e23244bc41a58196142c493414b8102232a094c0cb087610e40d2411d935a17f430286110c1a182409496a105a6032c2e68beb0066003c3048021003a17f400b808b2bee1b1405b86b5010604743cf85ab1bfe0e8cc1e81e1039606d40db939312ce052cb8f88e309ba237414588e6825304a40658437001e007400b89bd136a17345f5899f087e24540028991011657dc05b80b101061b4447941298102182430686110c0a17f42ee96a1025207d448a408181020b4a11fc00512310806474800511b902ce2348eac810310dcb1c8081047e61e41974081801e007405980cb0876182421c825d0102069649389c5072e136a040c609003a097400780b3011617f40d2808103960b9c0f083a3029b10a434740818102025638f87131f850206304801d04ba025400786050bfa4c44040868508ca189ca42408192ce0254065800f0c0a005c04081f91cca0804284871b0299080600b860503f2003c04a80811f8654949d3814d914605320d2c609003a097400780b30116025430285fd002e10140fe81a5072e0804a9281a101065b340f083d50e2626621eac1cb08460e8a1cbc7110e32072a0d2c403001e0074059808b012a032c2ec843b0a4617f400b8fc30c46424c0d280832d9a07841b88423289606a21b8c01d06161c7c1d141cb8116003c2fe9311035106d6173823e812b06d49c082d3086e58e40da800f002e0254a588161242a072c197c32f0c12183430886050bfa0dc2169c919000a26520dac397036a06cc16980ef12310e5e1cb81b901961764b5a800f0c1a00842fe808d06124c4404a83cd00010e5e1cb81c08747182400e825d0f890e5e065843b0c1210e400e8605002e033c49384db0a161b72197c60d065d04a6304860d0c2218142fe812886d731ac633843f18d104be0979508857b10dc733847282330af408c819686a729e435a82be859f084424042bf993e001456a42b7800a2b4215ac3df07a60f6455641fb95e2001452e41f383e6480c90586eb241907ce0f986fd0de248420f9c3f12409065e94486f90e0a4a3208cc6f30e164a2a08bc44315f9015e6bb8d27050e3602018c5dd011600c402b811907960f84046839104c203cc0778a010b0a4f945b094bf0212045c22c87e11d36065c05c81db084608bc1b541db859635ac45b8998832f161450085cf011a0e441f0808b09360f9421182bf032e356cbca80bf1d663e9a08cc057006204dc2ee8001023203cc0d582610b2250b4602873b059d046602b85dd30020246221826080af00c409b808b0bba147c0ed808d000207ec36180b906a6015c200878515f62484bce847f030a1c7c389892717721d841ae83610cae07cc04884d9023224ec0a9885307760ad41cb8dcb1a96347c15b9658872f02343a7905505bd0ad604582b501e606ac3a7905508a629ac4278fe51fc614ac7cc42b58b0a372c69e82831b310466bce8785078a16a496e81192f9d015e1a981fb017217740ed808d000200c428f8137011622dc68c82e7084e1c7c38998bf00ae249c15a85210e8a16145dc876108c20d8406a86571b920e5c69e82711b850e5e75d83972cb234521a9c1db011a00c428f8a0106a653ec20098a3056b03cc15a435383b6023483642b594d610440d580f3156e115454e41fb83b60234018808b0f3607ec05c906d2a7e53ec17384010eaa2ec4ae187252cee08b4b93940083f702e40ed808d0062022c24482e7084e07ec0c2805683f7076c045808d0912109c17380310daa24ecb38879b0b561774000851f026e0e8c3c281fb1b9603ccabb874f14d6097499095191cce0ad4008800920aa5c240b280850b3e0d4a1d1c1db01160234244842705ce1b542ee80010062147c09b8ddb04b20764ae1942b0b9e004430080f303f229ac1b08561257e0d4e42782c185823afc1448fb285830a141418ecc83b700c404585dd2c9e076c000843105ce0b0445b96832d0e0cee19d828505063bf219dcee7051241f2160c43105ce02e40c18eeb04d6163c77341db8062593c09b808b03b6) (ReplayFast.packedGroup 6 0x868949153062a44d2001c3e10f1e1e5c3c980030d4a58ccbc792f709761b145ed8d9701ae31fa001c02101b202343c983e10d6600cc001803d180a01d40838129033209840b98c8a8253041c211808d000600f403a8793011630149b183e101b200cc9949735140614e40b081ab04c2131408a80b130b2075c7684107811a000c01e80750f26022c602936307c20084019810726525cd4501899b016e322c6ad832d0656092c804403d87c24d8c183800300420364046808b0f261e5c3c7803300ea06640838423027604a401e814a8253003c3c9800307c24d8c183808d00ea041c21181990212008406c86b3002a00cc74b82610252322a0a5c033178e02bc7ab8f6106223c3a09dc54d0bb6052c5e380b1017234fa083c08b0172072a03ad73931aa548201ecc072bb9000e01e80750006008406c879307c2382c019813b0d92041a09dc775043263249e5410780660f2c0c7403d80ea56a4001802101b2022c3c983e126c600cc1838bc7033204ec01e811f2762108c05885990962616203ac003004203643c9879707c24d8c00a8033079601d46639329060e041c3648177031f098416e8753055505de0078e372796153498d40758042022c3c983e1006605dc5598a9904963004b9c807504c105de01983e10006008404586c901b21e4c3cb86b3079602c42e48195091a01d40cc813b02e70424094c08b016205cc09482e5031d00f6019808b14ce2acc4f08aa705ea0fd41b39219232e108caef91d080070084046808b0f260f849b18e0b006600f40018ab313c209843a58775060e2a9c344807505ea0d9c0d383c123a1000e9b183e1004203640468033011602c40bb8405027e1d2c09c8c8b0d5a356c994844f04960d7405c8f3b00063cc20bbc0d9011602c43c9879707c24d8c1838177032b55f4b9c819503560454405417787c24d8c18380d9011602c401087930d6600cc03a82ab1916043c0b9818f0fce204c094813b811606649d881ca825300cc1e5848b011501d67ce8198807b4d8c1f0802101b200f42e48129060e01d2094c08d00660f2c9c9874b30b205ac6dd82aa80eb036404583e1004200f405886b300660f2c03a8c8714622dec08781d705aa0a3c3f4881480eb036404580212b5200f405885db0f2e1e3c359803302e601d417a8395174e043c0eb900d1b1657747844075816200cc1e58c6307922ddc08781d705aa063c172828e807b00cc5754021801e02343c983e126c600540188307007a04a40d580210c6a58ccabe97392b5254843628eb30012002c6008075027600cc045826113ce1dd40899893098e202c217826712b24074154903c82771a8c3c987970f1e00cc0c08bdb02964c6c2ab813a8297157409dc77704c10086094803d07c24d8c01883070f261e5c0198eef0042066482a985b04c208645da86c50aae157498d412981721e5c3c9878f0116052c49484470d4a14e4084812903220654290803d07c24d8c018830701b205dc55a8c6305ea0fd482784232336449c136813a82ef00c427c808b039605dc55c41cba06e413a0bbc08d0066108c555848f04c20bd4105922c829700f41f0936300620c1c046803302961e942cc8a7d13ca3c4455b414b80622ad46318f1113c504a6094803d006658e41304129807a18cc3628129004229aa094c6a30f261e5c3c78a6b0066176c1308dcb0b0605da01ec03101b2022c3c9879707c21acc1e580b101e603bc01e8c6309f204a458c8173118227ac29c84a9021210f4034818e825302c42e0816d2f0a1f9c9b08871112e12dc2ef843d0ad24b1201ec7970f2603cc0ca80d9011602c41f0936300620c1c04686b3079604a427c803d029605b4bc2853f0fca1f9c1fa93b710e242b425b8a35087a12a20a5c79301e6052c084810f0a724e8c14b414b87c21e4c06c936300620c1c3cb80f3032a04a427c80ef011602c4359814b02e60dbc0c789f10fce12a4438975a82970f840778b2c82773d5c6f695dd208900f627c80ef01160f2c1f284231c9e0664162810911fe2c2c0b982f5031e00f43f0859b140904a6077808d079604a41f28199021204ec47f8b28827703bc045817305ea063c3f08e9b1072522c1cd824b162504a664680ef05ea54dc5ae40d987c22b6c09d87930796052c07980ef168a31dc06c8128832b5ce4be0414b806633b209dc03319da00c4629412981de2d14525813107ea243c29c411d8252047427284ef19d504a627884fd0a0a338208eccf909f6338a068c0332739032e8e28f32816f0d04aaa912080db1c7c3e24015802a264c0028916803f176c2dd401b879a2e6a00bc1d1039a346200ac015002e02341f0808b00662604036800f0066022c307860b03a2007c006801b0bfe074c211892f12e20bd4aa88962802b00c400a897480db073400d962f0595005600b808d011607440e681d3002a10bc03682f52c5e413a036c3e5011a0f841e5808b03a2073400d890501de03cc49185cf0262065410682cb0212149a00ac3e11306022c21181d1003e003400d81d3002a0bd4aa88300802f005c0e681d300da109c28b80b70c1e17fc9c094470e9d01b6036808b03a20734b998f8280db01b405bc001011607440e6800d0036032c1878317220609c405b8f0a8197022c0e881cd001a006c0e995c880db022c0e881cd0b9a58bc3e2954b084e))))) (q (q (q (ReplayFast.packedGroup 6 0x9c48c1427f84fe092e125827d04ca387213fc28f04fa09c413f428fa032099479681471da509fe8c281472045096e7a58271231d092e70f82711ce908ce0458079046609f41389917324e02bc5ba9184846708cc161826511fa3872119d01913f23d1a0edd2410ed649c20d6c0f320d9069618e81a504fa09fc7c38f970a563b8a0c7cdb5031e59141fe8267205214ac8d941a584660a244ce418f870e12d44ce41778f0a0692079c3e1011a032c079808b2b523474b4383f881e7023404583e10172076a065c0cb011a0f84019842302ee063c07980310d92130a079c18f02ee02e421180cb011a0f84045803309862f1c0d6824b03ae41c4839833f062a42043a480f3091e2a82125c3e1011a108c0bb818f1d6a130a0d6c4c301163ad40eb8ee720e602ac24c418f82ee02341f081ad0e66063c9978178831f06b439986070c0605dc05c8423011a0f840198031031e126c6b6825b1bd64244c858d0c831f06b43998177084602341f08179023e173c0c741ad82ee02e404683e101164ca4b9a801902f21e4c12c868e82ef02e41f081df03ba5ef40bb418fa65e047c6df81032b1e154c1ed4139916e60943cc40cb817202341f080cb084606b4065808d07c2108c09c8177031e1e4c125828b851e440488883152205092e065808d07c2108c09c808b02ee063c3c9828b060a09b48978f090ed2251412582eb0f26022c38e80af0eea307a136c26d05a90c167a9826d22450a2e065808d07c2108c09c8177031e1e4c18285730732000c1458a7f05a90c16065808d07c2108c09c8177031e1e4c18883152101063e065808d07c2108c09c808b0d1e05de046808b07c24bec3db8a912b525ebc2c7847b180205340d582751016045408989e681970f84045830525f656a40ef81dd2f5e1edcb43847b0bf6002c0d59329019608cc0c7817720560c841338624860b0f840468305011622dc14f4305811a371209cc1391d920c1218ed64507fa0a0482d92670a5649e206bc31d02520a1c06b41418eba05041b0400f801e11f2129c00f04a50ce600783388783003c6dc43a3801e4ed21cfc00f1d2d0d6e007835a8737003c5dc4397801e19221cac00f0cd90e4600793ce8283003c0a0437d801e197a1b8c00f26c90dbe00792d88663003c3094023801e008a10dc319066228347cd420f851244e487e820f1cc5080e142821b1d32080c739421b843608148b9435d86ba0a14715821b1ed10d7670d8f03041e3c2a1abc635185d0d461088f02840f08741038f1e869f0d3c10e8daa869f43e410891308683022c13882832216367c07d420d841a1b7a19ad26b05123e22106c20d050a0a24789432f84ca396208dc11b023e011c9624317850a0a24785430b93ea0d941ba837b14450c066498c95194e13a465b42f5a5624fbc828417982f20bd41948dd085eb433c19a907282cf0bd428d816685eb3fe47fd83111fe105e60bc900685cb0b94538836515450b961ba836314dd0b761698d8f1c020c7c6f442d385a6404c6d442d386220cac6f94249933602dc0e5832d06564a54169824920150b5616a8f6d063e3d4a16ac3112b650b4e94a8309204e40bc005832b2a424022165d355176a047a14bc54d0a910a3e14791af06224682147c32b063e465a145c71d011602e4785827122621e4c45e90e084c306a44cd8793016e0d5c1968e568493099c768423fa21e0a0c79d420da29e0a0c7c5420b8676106a0fac833017609a413a8e54819707d431280cb0a561d320fac26904ea267201ec03d01760c4c1a79022817731ec795403d8b4209a413a83131e7d000e046803d00060f840458a910049000e1f0808d007a02eca9f87b72626000c5d881f5084608a41ac8a91073d07d60458a91034d02ee046803d000602ec0fa8033085e5714c4981612e3e1dd415541f587c202ec01e9345000600cc045814d1012224c23d8031035607d46458d5b04c2092c08a902c83eb0f8401e80bb000605344048033011a00c4449842301160d141c8971f143a28c452a969f148d02ee1f08003007a011410080bb186a4a6404581f504ba0652100d0551402234a0cac195106507d60078003007a30d4bd787c10bf6005494c8e370066022c211822904c20d6454880b9015613247b483151eb5069e419818f062605da0a6c14d034e487c1909256834f05341968313247106560c7831524263e5c13391cc831f476c7ad8267233d05de2d0902c829b41a4824831520a504a682b91db04f23d6a01ec3e1017200f207fc2492b9e0cb407f403d807a50cc094414baae65ba209dd67d1a6d04a60018129011500f6001808b007a02e4094c14d035100f601e878d25ee04ec0a5808b000604a40ec95c32d0605dc214803d00660964a1580a10f2a16ec2aa986510ba04746bf41778abe15741ae8003011637942ad414ba5ee000c019808b03b2570cb41814a82e7366c6ce85ba82975c0c42e811d1e26453c8a886e905fd04ee01e80030116108c3ca878d025204ec0a596830116041e82b8107103d052e045842302524bdc8258c7101b2360a09dd2f71b0e36246c141298252412c09d814b050e150c7a0414ba3b60c448f4413b84f2348a094c351208d041e189884481b3361c50a8d2881af09ec79f403d800600f42e78e890f3101d6727836d152e16547b6831f1e1500f60cc905504b1) (q (ReplayFast.packedGroup 6 0xde41b4803307960d640f782e104c62a8c5008b1b1646311209fc6b302764c4ca9f8639007a2ec473783a52e1202942528e8a814b54fc39986392a7a002c5d883a51cde5c2405287b700760914989876f0d0a1a241f785590ac604fc1f084a50576094212fc1e50d6604eca9e80090f6e00cc31c873b12d609b43ca825f04ba096449d87b90c0e0ebc1f08bdb06b212943a78383055e0d4c16286b51c4a33a43d58263057d097ea9e800912d604ec0f286b300660f2c1c082f104be0f841d3835902b228041b18ac71972312465983a3022a0d0c47f8b3486c700141b18aa887472b1c0778cb885e31e54a9e800904da002c98986af2aee28042528bdb075e0bc40c0895903dd0e06a9e80090d661edc1c18003024a1ad4607800515250bce6888d130b7504ee98987932a7a0024419826d02760e8c1798380874734d47e88dfc87071a14a89872487031e5449d85ba84a700cc31c81cd21621e343ca831b0b761abc1294375aa260fc4392812486db1cb41c1872481373edc04d42f38f2654f400482f3075e0962179d31310650bc60bd803307c606fc1d783f885bb045465a417b82f60f8a0d4c2dd1e0e06a47a0831106523cfc97a8ed485bb54fc76a82dd0e663cfc1898f4085bb3d343ca953d0076387ca9f8ed500161edc0ff8639268a3d1c7a0901906263cfc5d88e6f07c20e9419e8f4508320b747a584c72e120a340528a3685bb1db423686fb0712622c33342d3aa7e59dc80c4293826e1d742c8895084c7311c0778aa2839700141bc837713c9046e05c82f105e60b7408d808b04c60a4c019819905a6072c82b836d074e41c4b2383dd1fa90db6bc7836c85e7098c08d82f303310db697b944a85e7056c83842dd84c60a4c16e82f286570dd41b28b1a85e7046c1318293033241c401983da8237098c08d80211cba02e4074828a82d30ebc0b442f184c641c404682928237098c72e811b1f5a02e406d828a852f0864362426d876260f208dc26d04c60a5c727808b0236591c1b642978116098c08d809d05260664948828b052e1c843ba9235322d0a5e16e82ec82370a5c13682932b821c7c08d82dd885241c214bc1cb04db284446a426381160c44195826d14220a5c7278263090e468214bc29306220cac14b842921810a5e149819904da0f8c3c2829705971e642e78fea852f0664420829284db0c4419582d305260a2c1368287234248e4352878f0f2e30fa145c2d507d5046e0cc851705ba0fec3148797011600cc00a83e32162049414b82cb0702205c1e8855107461a9498d8841051604040bd826d02360f9437a802105e20bca1fdc7750a2e00cc85843f5af322ff40b242cd81e20b321f9cd771afa0c446bd4251a6160fcc51b90051fee3b3c8008ff31fea1c0c12843f3806600140788a670f5629a215dc033037e04dc2b385d9024a0aec2878ddf0e06383a1f8c3f107e647a48ed831320750fce1f983f5062640f4373903887eb479c37391ea87e7477437391d887e30fc437686ff20ca48cc189925287e349541f8831320c61bcc83343f1a4621bcc91b43eb9e120c5478d43e5a25a0c548ae43db82b6070a1eac0e501be387a1e6c0e30799017e7e480ed00bd0e2e52e80f114e104bea1b93b9025d0c7e90d9135063e493a180c0f115850b8e0198af501e22e1215dc033060203c415d8d0b167e139c5a542bb80660b8c15d84e916790b8e27f84ed16710aee0198b4901e2329a0f9d1ab24a209d47b340f1857607cc1ea817507d60e2c0c88005082600cc20682e3083e61cc4f3857706ee03c4a9a43d583e60f5415d83e5000a1ea409a8c050e760b8c1ed980515ce2b3c0d782fe87df5fb41af42bb8576001455543d587aa0f960028ab887ab0f540f983db802a00cc1718339083d07ce01981f287ab0f540c88005082600cc0df89e115c2047c1bb81131ff50f5615d80051556001457385bf0ad61eac4f3812506ee4f9c42d81130e761f643348535000a00cc20f883b0eba1dca15dc36307de0cf40c884130066070415d43cf8c2e190c1098662879b3edc7e480db1e91027e04f89d906ce2a8a0b4c169187d0e1e0bd8793202a0f14203905083e7001457541978c4a484c13a8f50823307cc08c86ff032d0d868f78f6f04ce46c2182cdf504ca375215fc03307960afc2b58b4505fe2f2c55e42ff800a2b6a092caed01160f7c157810f0bba000400182ae808f172c01993a30e9258e4068879b008e1e0c22394de821f342c045803315da0bfc05c95f714b20d8477981b7060a043c22f8edb0fca047c9db939b024a2bdc1fd8f5f06fe2d6a182c36115da57dc52c80b90066022c17f8ef3036e57dc08785bd08be3b6c3f0811f1d3651342cc8305036a33f21b0c42515d90c1609580ab021e0f7c22f85bd0fca2fa466d40a5a6220c2401d940080fb00a403e826504c6364a03ecdd904d6361a032c065011603cc0d680a52a961224352807d035a0c1441f80f3011606b405281f72a950c160458305050606b413e80f3014a12241b0871b070e446a1e4c08b073302ac412438781160c14141827d01e606b4052954b09121a9412e809d01be3eaa1b0c08b035a03cc05284890c524af4aa5433f8842318218ec861016227ea182c0f3014a022c0d6954b091200040ea96790587173407d406580ca022a147c28f1e7e0994795428f84fa) (ReplayFast.packedGroup 6 0x35405c839904aa0e845a780c9162d09567608ebf04d63b1a122c0f901720134019824b2e760912125c08b04961db4096424b8116092c1ae425184d63c52125c08b050609c4b63424581f202e42e680330bae0bc40b5879d0b6203ec18e418f8d46063a0bac0f9017201342e68e0b0eca00cca3b92a708ea0174345854f02ea136cc32818fa21a18c436241758b9a022c01985d72c8e1db409683411e2a09ac1b140f981f205be01985cd058903e60198120809b01340198431011602e407c816f32161c74105416f81f20134019843102de1c74c85416f809a00cc21880f9011602e4a4182e70eca642cb76862f1c7a4d1a0b5c16b1f261da47b3416b8ece17ca07cc04d006610c417381ad009a03e20a2c36d06d1050e97d844b2eda11342fc94bb024302e43e240f98066510405c80f900db01b468c40f9a54e257c2e6803306a6252415e81530f1602845ed40c19e5a3d041328f5e809f18c417d404d828a0944019842b009a013c09f894902a622dc05083b90b9a2f6cc52404f809a051405c8033009e3464045829b0105013e04580b90066051468c80832cee0944387804d273618d421581b70372092c060804f04ca03b479a404f80663464b3b824b2612005c3b28f291fde3d047a4846b0ed236d474582d3051e0e4c0718ec3311a013cb7e845b03c228ac337836e818309f413880e92319020e041824504fa09c412d876d2309020e24280c104ce581c8db404d8eca051412880330856022c05c81b70372104c2f0850d0a161c6c388988d02de346498688bf009a020c090873b2a7e050c07c80c12bde0de40578175161d050e05c82450686649c4b0827e82430bc412a827d0489020e0198145011602e40dc842b04a21784286850b0e3605bc68c8401010616c42d98029078e0c147378618810700cc0a2842b080206e43b28413011602e412885e10a1a142c38d816f1a324c3445f804d311a1c442f181b7028600ec4b080830242063c39d8e6f202a05ac1a180f901820de6c9380af119a2a4a1a1c0b9048a09f4138992722be408c7dc919302222492122c2451e820994796424586c61db4119c2651e95050e2eb80b9006634642158401261a22fc1a18007001601140a1958b048a210c11943438066548468c416f817200cc2eb894902a622dc0b783b70a42585c1a183791a6a1db46a2437984fa649c5f68dd4868702e469c8bd9324d094601980b91eb20944392872d0d5617846ff942a84a302e401988f70c5e3d6409f8949002e175c1a185e104a218bc12e942b1c7a0284337839086871ca46eb86ab0dc505161a1814486eb0b9c0d6436da1121db418bc3171ed20a0c89c4369a11258243b687a286c71db479b414585ce022c05c81b90066175c2e69371035a0d4c3e28145063a0d541aec76d1e2a09ac79b43559e5a09ac785431d81160d0414182710eda440a0a2c08901722e1c0968145063a58221a9c5cd0066175c6ed8dff0b4a03ea1a1c2e7017200cc38e85cd035a1e7c6ff98250f890bc693a923f0ece4912170c93b304a360a02cc0591e6d0b061608b24854707740ef800b0545083e3c880fa84070d74101820e858b3a243cf40818102346215fc7852f7e559a15ecdff1e7223da128c60104a1094e3ce82530f350946303825082fb1e140be80d0828362fc0a042bb857a58e20e9c1d30e660cc2136c09d1171097e00a85890066097a131c88510e221fc43b843f0b8a4b0406d884884bf173412c87430e8e19ac12842598b1200cc068879b0ea2094e3c0839a84a30e6c116c37d0f3d07c680f8e5a83df010401d84ae83cb1a1c11a93450929069e7ac97392a9505664f68a1913d104fe285893b1cf6153cc52409b80be078c04d83d51c61017e1e6805e8277136426b854f2a1d02960778a708137026c7db81e2807b00f4989953f0f2604ec052893b034d029609d85b70b5a16bc0f283e1027e1d0c3ca87932a7a002c00487b7006618e40e68e6f310e0294313822d03e20cc446f84a106da096209dc1e5027e1d0c3ca878d0f2600f409d953d00164c4c3db953f02b239bc1d59887014a1d745ed822d0ef505660d38159075e16ec6f883131ae507963c9813f007a54f400493130f6e54fc5d883e3034e0e0c00141599bde0c4c6b8413f807a04eca9e8009262600cc1e5953f0e761e4c09f81a704c609440ac87b903dd05661b1815919720e8c5638b35140205b4c678cb2827f1e543c687932a7a00243db8033176239bc1d583a51d160f84252970917b608b41b690b0807b04eca9e800b26261edc019953f0c72073435981e5007a04fc3998e6f0756641411681f10662094c13687951d161484252844904bd09b612986390d6604eca9f931303ca00f439981cd027e1edc73781f1066208b4a9e800b320a0d541d5803b268a00cc3ca87fd0ef6152c12fc54d17b6237c250872504b3143c08c82ae84a7079409f86390d6604eca9f9313007a4b940f741e584da54f4004896b0d661edca9f838303ca08b4a8983f10249079612f81ef04da54f400487b70d660e0c0f2803b048a1dc41c08259075e04941628daf1b5a094a136d53d00121ee409d82630d6609440f783631981098ea9e800912d6097cb91825d094a55da12fd53d00121ee2128d53d001225ac3db953f04a208b41ba41e583ca04fc12f8251aa7a00244b5813b0f72))) (q (ReplayFast.packedGroup 6 0x2e4008808b00ba012c09680c100de0734026872b0cde1b042e6825303a60356187828e809b01bc02685dd0282033c05c80110116035409681ff0dca012c209871b0a1a04e4986864102e205f67f782651e6505c630d817081ab035479d417182e219820a0c0cf01720044045812d03fe01bc372804b08263d0c7bc80010bba01340a0871b0a1a04e49868f710c363a1c0b8c8af111a1eca0a0c29b0e5504e679b82331ee904b60d6804a81ab03547a740cf80de0dd4025406f8096017403b80b900061b1475981ad00de4d140968869046e1ff496a93112e72001c00480cf0a320d2c7708f65064a0002067c1b72dc2033c2f3412d8116012c02e8eb3024a000c3628011017210ac09681411e8501be02581cd00ba022c705837d1d661b14001801100ee02e40378427268a04e40008125028303040a08151864e36d20a0c12d1a622c3406087912a7e34bc98d83b5176104e604584270182034445f953f1d160494697812d8dee3cec37b80d584ca3de2037c04b039a01740458e0b06fa06b47598003002201dc05c812500de06dc0dc80d1268a1cec21588bf045208dc0d58e8b05920efc1ac80d5025a1bbc7be412d855a0b645109385162d035612d8f791f020e3c128406f8116049402e804b035a3acc0018011017201bc09680d504520b2409c8f811e4e0a946ad413982723df41568d5a82731bbc092412d825a09947ba86f31ef104b679d86f31e6d035605c806f024a01747598f4b0dde3d3a051c36105c23d12037ce0b00961a34001842a8097017400880770172022c35980a30852109c231823f023a03541738e0b024a1bbc02c823100961a2c0378d5b055a0acc78e406f836e005ca34806e8097028c06a808b00ee10a400880b900ba118c11f842705ce04943778059046208ec37a961f2e66382c1be86c526c6047415d868903562e7c28c81b901a2047c3b7804b025a05f4c19817f028104b6b8e981105b1035605180d50dca0baa06ac08b0172004403b80a308520174231823f084e04741698413024a1c7402c824b0c821eb446c88ad025a03542f7869d08ba1982096c08b0bba00c4000812d14f603bc6a8412d840e3734113411d810e3cc41358f0e81ab1ec446b888b118e0ab478283231e5d028e05c80770022023468c405d8c5218d400880770172022c04686c300b20494377805d047d019614582d51e150046008815100ee0234215807701461a940328011036e02e4863816b0eea0212051c01102a2176c3c89647116e42ec07d408595de03bc686406580ee004435280b9011602340329917010a58cc36286290c6204b2042c0770022022c0329917017202340a881b3036e176c045842b127622dcb238e8905ce1c74a3081ad0ab204b43c8817080cb02340a881b3036e176c05194fb00ca591ca80893b116e1e44ac893ef057d004600886a5010a028c2c481d104b219ac1b840a38d4a0a5a042c01104aa00442e680d50d4a004435986310d8a04fc037cd0115de33cc0f38b5e802301dc04681930116047400886a500ee0b9cb23871d0e261c7c49d84d702a63a240de81d10782028405c800100be04b43c8806f050602143b68da1068102166c88d8f0b7501be03780851e161db478a408583ae022a037c08b07d229ea02fd91708123b2c75f8ec5043a2eb2008c18f0172022c037967b023a1a940e881390eda054cb1380110012027405180a10e361e2c3c885bb0a4a22c41ca866f010a019402f82f2831f02e4045967b023a01dc0de86a503a200040a980a3014204e41e0878b0f22645c2dd81839a6209dc6944139811602e4000806f064e3f4a08ec6a50116049436286310c5258cc70580b92c8e063c10c812d322e4d3442e811d1f1a1bbc7c4412d85e205ac14188bd0ed21db48ab406f825a01bc141827d222904b67a08f5f04ee3c2a03bc12d0d4a04e436280032c664d8c21686310d4a01dc0a98019061222dc9d985cf20aa48aa0a8c403116d04e609681510f261e5c1f0813882a304b4b65842d116e0ecc18c412d8306022c0a882fb017204b404542fb83060bec065c2e701950bee17d80b91b890bee045818302a256a211fc23f09e50b2679d86ef1e6d060e0018431024a022c16486351d6606b400180b9046e060c77f86ef12ad0b26001808b01720b2211fc23f04e209ac78c41f183e209dc1978e5a85c309f41328f30844f089c10e826b0589089e170827105a6089c70d42e1858a089c72c42d386aa3d7a15ed14b1efe0a0c92e4251aa765f6c51a4211a18642641388ef0823b137408e92df0695081e1a78207050609c4162821121e5081e1aa820706a106d67c58271238d04b60d682c8809f013c79b82892391013e13982711f21005e05c804f011600cc00b80c9862e1f5200bc017009a1d9404580331c160af434590c70b0e06d435298e301910166096805904e2094215ec255009e022c01982bd058b440c796828323450af6019808b009e095402685dd021e0af4377805d04b50af609682711ecd096e92182711ed5095602685cd2e7603569d988b6802f013404580330172005a027c0b901aa01340458033002f005c47b8d191c164d8c35283310c52013a122cf9524ee0a0c8ac41759c0a351c1418da281f3175c29085cb05c103560268765011600cc07c8e0b02ea06dc122868b274e431ca3486a50193) (q (ReplayFast.packedGroup 6 0x11c019807f00f603049e387750472064428c8020818315742ab801500661dbc3a4879506e21e4c091810125a21c9428c8118803f62442c88777073a58e482a92910b221ddc3c68793008e00541b8879531220e74b1c94ab006604e403d80c10a32384c0918b6b00060d2c08081030d5e007c0c74139b12216443bb839d2c72361409c8155011a022c3c9803d07c62dac3a08bee82733614a14808b007a2fba059c0b31d5649ec236927e816702cc754846f24f902ce23580b2814704e47f6900e80630d8401880a2800f00f40a681b3000d065e01983010539033e30d80ce832b01145b540bb832a07d401380bb062a0a040cb40f1833603c455d41b38752224a0c6c59102660fd20b1c9d901de28e208dc033083e2bf40778cba80430d2c08d8311004104160b181370209062614f8d6b252105360a6815d0502063482f4007807a20cc0038188820f041c823415d82ba202a0c8c0330a320d2c18f418f8066070478b41298f2a01a2083c10704f209ec7b48311025106360c6832d0626477a0c6d03f062a40c20c4c197065a168481140bb9066065472a8269112a02ea0aec15d1eba0c4c7b6415d865a0c847a94007807a001c0c485a104d205747cb4189807a001c3128ed302bb0cb4419400784ce0a0400340539b9e06241438052819f11b432180cf0cc9001e8e6818d205a5fc48e48007062a467c0818829008a4d14488812302ba4b120c6c32d235906267898f8b04de3cd20c3c09d01262daa0c1c03d26263d6208cc119024905a60928131852a00345644115a1ce0492084cb85000a29da063d6831d1201a61d383a902d1011e2c8831a801b00340638047000a03bc59b40478dca00140618047022a170c85185830e9258e42e793a3132604240348a3f0aee04c42ef84f9030504c644b936108b20f2c733839680d31b940618047022a428c9d181092c7210f42e7874902da06440028677189604c40c184f900d207140c48c6c80d31e143ce879901160d3435980b100d1045600680c7800a32ea023c00d000a32ec0c18047000a030c27c856b29e628fc44b8669018e3014625929d1715031e39d81152a61011e0c1816d008e4d840c380b10115011e2b885c7001a001444b986119750036023800d022a001465a400d801a030cb708047018e060e0028ca4818f13740028c9b000a32d402cc0ad0b9231bc979843f0319010e00280a6801b02e40618047001a010c02c83450ff9016634493068087173401980c30dca010c33e86890ce20054063837d06e21e7c352966f1a31010e061830d0b9a00cc00a87750e8e0dc4045837d0f3e1a9434f8058801b173401993092f360024021800d0f3e4b6c3e2400d8dca00cc733979b001a031c3a180432dc2120c984830d01160cc475986a500b308fc3778058818f00cc068879b1c160df2023c0c30dca011a061c0c308ae001466040c38f4e2b243b286e521621e9c061865d1936269c2e68beb195a127c3b687070dde1bec0f385c9015a2cdc25c93db10d621bc51f8877276e13042a393f68187022c3b289a70d6a02e40c1873b0dca42c401985cd0f4e2b2405884fd031e162c4158b37018e32b45f58c9b29a6204450084a707be3dd47bb80c3218d063e3d38a3f0eca269c56480b101721b94858803307be0dfc7af418381721b943d38765216203443c28c6d0f0600cc3cd86c5134e546456483d701623dd2043d5770e9e1b14a99406f80de021a0bfc5650aa24f7c948816482fb13ec55e405d80ba05f20afc0ab02bd05c696d879e82bf02bc55e41518eba28a20a4d0510035050627d84f719b104b615e812d05120a14787412d963e44f208ec1c30415043627d8cb88107020c3eb40d587520f8a052c0a5170902a600a833907c5023e012815e80a7442413a8f12804f0a840f98833004e57140294027800e20cc1508027011e09d48b0822903be17dc22280db1f75023e78f802d8452077c0ee85f71a9d009e003808f005a10cc30b82a1038e190c0288349004e18ec19e80a91e5a09cc34d82a5049a3d7c7b092e701aa3d4a054c007011e11b406786fb079d023e150808f04ea4d148d3408f85424d147b14027900e223c400885708da504435a83ce800f20cc15091ad1ed2072404795c5268a014c925846d004e10cc30d800724ae1edca9f822920a645cc028811d100202a442b810d07fd04760288643039218ec44f833d049e39bc90f80d585ee0be43de4007a68a492c30d873b01aa5ebc0ef81dd20a605342fb80070c3e0a8c42a833d0f7618ec0fc917281ab11b421981c903fe08a48b98643019e199439f873d07fe21543dd85f5049e227a067c8ab10ae02bca08401b80365902060d6770ef501de03b81d504fa0a0c6c3402380aa008a014c029018234e41328d30818309c41338dd881070b4c13882c480df01bc8838283023901de0c181d480df021c138811c80230f24008405d9fde099c13e91b2809b02ac0578ad480970e34147403185c212b2008c04b00de0134389870f035a00440a49520802301bc0268713011601dc02e808d002202e402581ad018207fc387808302721c443728413067a00c43d988d9115a20d4333838908ce4c349889739007609fc112404d80ee02340a080d50062033c2158401009a2a1206ac08b0172004406781410096030404581511cde0352026c141019e) (ReplayFast.packedGroup 6 0x364143827b1a61010e023879300864bd401e804118e201fa021c0470f26016c0318047007a010403280d9008601fe1d88129008d019606b814a80c7147406a405b808e00f4020805b1a5634cc13d87931a91016e023805b050e09e43c98de280b7011c01e8d8905021e4c6d240478a3a011a020c51d0082011e00f83e2808714741f140418082147400295772a0501062908795090e56042a680c6806b0f8400fc005003e00d494c820104b900d6045803500660bf201ac01f07525b8c0ae4029957a2b1c29684d0803f022c1d481990066412c4d38afd01620192006d83f0745001601a80050066003401480ef00260f2c00f8a37023e1a02014c03302d200a457380051586004c006816300822aec28084932fed01060198ac30b7e15c43138aa302fa04ba014c033000a004c51b800d02c6047c052837b0d01001600980f706ee00145738113023e004c0198680801b010401980350052004c08f81bf0116075c00682cd146e3fc497d8d1d2b52400476790050966011a006c013023e0f2c00680431ff5010601a80290026047c1e581fb07160b340068b83016a27da014c029032e004c020862701e20b3451b84d11f9e2af2020c013023e00cc0df809f059a029c7fd40298066004c0df802902d100d60098598801b00d40064029802600149e3808b07c602a405387930f2a1e3408f8d5f1ac201a43f5401f800a28e40b4837b06ce0424623862712aa32542c18caf000a0d1c64f400d800a003401481bf008205e400f80a70f261fec0454029800a00a2020c1bf1f350036006825f024900d601a830b00824c1c0a84041806a4bec00280011a3a007c053963900822e0c4fb80a515e20b8c2e3856b037e05b40958ecf2bca3fda020c00506f6058c0df8ff70446088480196771c7500d697d8591006a016c2ac855f0aca1de40f08041007604cc5c48365065605b42c88013000a00043bd8bb508a2018c39d800d188a308409296bd015a4e1c648405b8b2205941fa8fa4806b16443ae81370ef259d40b2402982c60dec0524019803205bc00c86a504be00a43a386c4805300cc00c80d125b6002481283bd0a2d006605c825f0032005c176401980664e042c480171a323d640d38345204a002c00c878501a20e1c0149401037500a600c80331eb21e1468c9025001603441c3801704be0cdc2078900803300cc00b825f055e003468c834527020ad400c83ed0062102c0d08078803300cc68c90250016097c19b9329002e0abc006800900523d6404085cd0b1200542eb875d006a054403f8859098e4c6c018835f0346060200bc011002e02e403885cb006637fc07c87c4802f006402d801726220024008805f806617340b8405b802e00640ef930f00be016a03fc31b06e1016e2e68017002a00cc008879b00b6021c2c4831a80bf00cc17380111eb1006605c801880b700cc2e6822c803300cc008816f0f89005e0198357002200cca8c80b9002e06e40db85f90bee022c01988f70f8a4224213932100fe04b40648145058204fc173815900be0dec02d8d50802f17dc00b863d0172511c045803311ee422403f948305ce050a00bd4470bf217dc045803301721f1484493210582005c03f813f285609740a7801920aa1024019805b029101fe01987c501161774087934d00eb1bbc37d824480b7162431640538e3e4e6a010c215036a0a241398f34803f03cc1744013803e008402d801300a600cc3a480f307c60e940e08c8280b7014c010801f20a2002cb88805a8027007c07980c1003e03cc01087930e92014c0c681330b2200cc02d875d285a601400983ef080e022c17a807507520ba40c38e8d27be098203acd851aad016e0798793308e41441d482e914062daa029c01f01e6008400f80330b22014c746979900ea19ac3a487930116361482a82e9105a07e494881a903620b1c05582e480a7007c02980f307c5014e010801f17fa164403a866b00a63774163807f02b603f4b6f842300b63544261405b8042007c5fe80530b2201d43358ddd00fe056c43d80530042007c5fe807f0072384c0ad815707e6016a07ec01f05d2014a03fc01f05d210a40b340538042007c5fe80f3011620b40294075803e03cc0604053a08e056c82387930311011e17f8abc8043022c3ba801f0b2230145da88170eb2008469692950eb603cc00a803302620494054839b1fd60ba403a402181e60594b3b8199060e0ea4184808b003205fc174824901fd007e2c8801f004230145da8775102e1d640b2823b0472066418383a906120064045817f04c1008602380210181011e00f8047085262ac07e40478116007c2c8803d0f2602341f081050172041a010c01f2966023402380f52956155c2ae801f006652cc0e08685002a05ec3ca83710f261e342dd92d10942008200fc053003e00cc9e38775102e049411d92b5085204c203dc00302d1014e0298749020236140918045007201fca55807a818300cc0b4407f808e1d743b781fd0485014e029868500f7049400180330261014e88c87950e9216443c68feb0e8e1e4c023801506e200cc3bd85570aba0d6c2dd86af09420084287823d01161f04029402180662ba200fc047003e008403d876f048e01143be80c080f71dd4344801f0eb24f1c3ae9295024a00cc28c834b1c8a0b6c0454021803e1d643ae92950aba)))) (q (q (ReplayFast.packedGroup 6 0x3a82032c0031cd5018e0018f4280b7000c741405780060f1a028c003077d011e00191b68087000c71940018022000c2d5804115f6000c020878501164d1400083c31cde1e842e781ab2f760692000c00301163cf47ac9435204a01140008003064a0c3c5d4827d1dad010600180010082109455c4041800600041e9808a807b3c0c1428f248077000c0484039824a05a400c80c2806f000c10d403380063a9c7508e230d323af2017d697284d00ae0018f2104ea458a011c003005e00ac8fb802324ee00cc75280e101ce3f7c7bb84cd142d00ce05c8003005e00ac8fb802324ee3ddc7ac80dd08823f7a017c003005647dc93680eb1eee03947ef80ed007100ae019800301723ddc011927705d200ac75282350f8a5a647ef82ed01be0a42015c00301723ddc011927701d249b438c82ec804700bc00191f7005649b401180eb01ca07bc7bb88d51fbd00be001802f1d4a00ac936802301d2038c7bb810b1fbd00be01b80228057000c0158ea5005e47dc0738f7701c200f47ef402b8066000c015802f00763d6401ec10b004500ae001802f0076008c0158b6322f900ae0018fdf23ee46e434e802b00461914c1788b3100e59dc44792712482125c0c192788077000c011803b005e47dcb3b92710c8200f4115924122fa01047ef804324f2125c45487bb053207a492e922707660762021c023007654f2020c00300461b84403888f092e54f493c403d800600bc8fb82d1004659dc580402f8006008c0178ea5006f08d4020402f8006019c011803305d200bc933930d08f20bb4a628000805f000c011802f011600cc174823724e24904981917d00565b8c7bb876d019d00be001802b004646e40208235046e08a49208ea524e245f44db8051055236c440288070f8e223c01792670c3611b4332843503b6416ca9f9278805f4d14011402b8056000c8fb81ff005e3a949208223041249c46ae917c805f000c01b91f6805707fc020402380064514017802b004607fc01e8ea500aa011c47b87c50066027402180d2808f000c0ff8887024e49c201ec003043e085c102803c8047000c01189aa807358fc75240238006435400180231d4a00bc01580470f8a00e402b917d00a24c8434b89af24ba0acc0f58807108e00cc1768471118e49c202bc0031276076404e8e051c0e5dfc45d826d270617840004039800619143208038808f008c0158047005d010e001804305dd011e019800305d20bb439080010486142c5df40438a160002011c003004600ba01ed1f7007349c4998917c8057000c017802b1d4a008e920800300aa45142a08329002a416c01c8103012a008c3e2402b800649b401580e91eed00ae001926d008e47dc02b8043005e0274998917d00a24514102802b2b3a499c2359241007a01cc3e187bb26464974a1a85408087000c8a2802f266245f4102802b23721f140498043055236c440287c70d3a014403984eb0a0625ba02bc003008e47dc36380330e460bb2023c00312e5010e920803d8006051c948905a805f02e40018fdf1eee00f4486800311ee00bc390823b00660bba017c003228a49c409380031eee243400188f7005e08bc020c03305d100be001914524e23ddc01786c722fa597c40088070ff2223ca1e800324824514938861d028a2f54167403d80063f7c7bb80df24d900de11092408067000c00b8000804b000c215401f800654fc00f8d1900ee59ec107401f8f221e2ca9f801f00064a4404b8098803f000cb47807c803b000c16f4013800605d414282891a5100360018516800f000c00040058f36000e019807b000e004400280330026001c04593452e72000c01e847b002226ec4d3957d015e2674003808b006600444d380af00264d14b9c8003007a11ecabe82d7196a2bf40128e911dca1cfc65c40078116000c0098007001a02e40018013007a5fc400f80bb07c230d2006c003002600f400f800d0f825fc400e80bb186a040c1d695a3006d00760018013007a0f8c3c282ca801b000c00980078172001a001c0030026022c174822905da0034389871f03ca0014009957d003e00cc54589a7015e05047918f8d05523cd2006c0b90026022c1749893003e00cc00696a315fa107c055816b07460102006c013011654fc00f8033000a2bf4055800d03860072006c013011600140198afd0156107cae283cb1402058465a800d038101060e0808e804b00cc002805a803b009477e4013811602e400e801307c6023400f89988027007400f80330082004c1f080b916d6266c3c980b70ed2107c66040418172007c00e899b16d60f841308793023e02dc2cc87690396330200ec01f0066010400180b9003a070c347401d8026000c08d801f008202e400180330039010600880330f26030438e871f2a02269c05780b9083e05ac086894a806f007cad381950245008e01b80930045007e00f808a806b1d7497f401f806a010c1f18793003d00d60208035008601041d883af1276011ca9e86390012097430380050e9e1e545ed828c808f24ec021804107620ebc3ca800517b6011c04b95032b6e55da023c041008600143ca893b07620ebc01980571b9601a4abb825d20aa011c02dcafd083e0b7202bc0330bb6070402b40479a4235c41438d6280870f84020c04107c6000e0658002808314741f18047007a01043c98043017a) (q (ReplayFast.packedGroup 6 0xa623680348037029405a807701f5005e2d28044802704fc00b801301fd005e2e6808b0036005c009850b021600a401f823526fe142c00980170036042c014803f046a514401a930d00061c8cb4c8021004e013c27b841d0eda00c2014c7272d32032a000c001005100e60008038809b00040af404b80020bb201ec001193900c60008ca2805f000455f402580022b0a00ec0011579006e28580130bca153c01e84d4802f142ca2893d9002e006c251801d047208dc97c809a803b18bc34889b90c96136200dc50b289e135200bc50b002e17942c585e90e2e1b6436b862f0026175c00084bf039a06ec066819d0722594497c80ca802f04fc00b93d90c5e142ca288013019608dc348803d2c6d005e28580132d5e1ca2009c0010a16004c387802f0276005c0d0939b081a254c3c285cd314a591c2a784d30b6e015c05d40178b9a142c009870f28d204ec31485e50a9e162ca31801700aa02249bb866f047200740e9801a802f004c387850b0bca153c26985b70b6a152c00b804500fd005e2eb850b002617942a5870f0a9e134c2da98b528d200d49cd976d0e3a009400b808b0172035c054402580025db404580d9017201740528031082a0dac5d8804a80270004285804d26fe00d49cd976d0006004c389813b2c8e00bc4d780b30b9a1794a2887630a9e162c0ce84d30b6a01fc42c83850fe228fc0128c5518d100be2f585e90a9e26c2009c5cd0002013402880590a161cac9bf939b2eda17942a5854f00c2004c022806d081a103c01783032e4d01b6009850b0bd2016402681a12afa026a017c0010a161cac2f487630f0e142c0d0819f005e026a009c50b009a4dfc9cd976d0e5617942a78013011500be02b93ef005d004e725801280a3073c0e6805080c31b6434f806c80b3142c39586d90d3e01349bf939b2eda00d405980590b9a1794a28854f0b16018405b806d81160cc4725863500250186000850b009a4dfc01a939b10b20e143f88a3f004a26241cd40598b9a142c39585e90bca153c2a9805900c2561426a40618a4a183c2fd86d90bae12fc0ce837d0b75009627b802480b30004285876280af000402b807f0606103a028c8a30482007a026c0b9011635bc0268713014a01dc022404d8002142c9cd86c315fe00d44af813b0e56591c4d7804100de020c27b8419194901162eb82c2801f00049b880b902be003c06080fd01ea011405381c31d9d003e0009371001e043405e80f505d1010603680aa807f000417440138026125401a403d8b4e16d4049403b826a00046604037800203da01ac1ed0002326a012c11100b1007e0008bfa802f01ec02d846b0129004e06380af08de043c0014011817a4cfc040400f8d82003a006c00102d1002e0d783331f9d0006000801101fe005c00680410022000404580051bfe173c05c801f001600d4083400b802e0104b6f80010116004405c80c9001a02fc9f7800b008202fc9f796df00260cfc15583730109004e02080bf27de022c2018105000e02f4173813d00260ac401e401f8002022c0088017017200dc0838025003d00de0088017001a01046ff85cf000a00d6abb9320804b005c0628012803f001c04583df14d5004e0038425153d003600680010116004405c80bd011e0b9c092801306364d3403a80d30d120d2c28c80e480271634c33834b01c9003600682eb000202e400880bc801b0104000808b0026009400683b300220202006c01b001a007c05e803f01c1004e00880410002022c01d852f017203240038323064a004c201839f023e405c1448ed08027022c00080410172037407f803b0026013401b83c10d56095cba18107006a0fda01bc1bd006d0136020964f030a06f201dc1d12c5e023a01ac9a530ca042496a4013800e01040458013016200d4200829301c500d6047808b03ee080c6a8833b084e0412000c0b9002e0002005d917009a649c0778373154900060058001008206b4c0782e70075002e000808b2b8a001cc499345008206b407e81ff05ce08a4022800b006a014401d84270eca0404081806104e20c9476740619dd6427484180cf1c8d00d60d680fd00821e1406f96fd00120b9c0c9893b2a26030c42e84270229002e07e804500160024020806103260eec1d9800501e600d47454061808203e401d80d5054e61fc184400380060182036c00300d901d600180748147000c051410f800607c203bc00300ed020e00180828043000c010405d80060172086c0030239021e00180868213000c238410780060b02082c0030259040e00182108193000c06441018006255a07fc003024103f6001902481f3000c0bb4031800600c207bc003022d03ce00183e681e3000c19a40e580060832071c00330f9038600184aa81bf000cabc40dd80060fa206cc0032219035e00184ae80df000c03740d580060cda03cc00300f1034e00190888197000c7ac40c7800623ba061c0030cf10306001906c817b000c47b40bb80065f3a05bc0032f39006e001801a816b000cb3d40b1800659c2057c0032c5102b600196088157000cb0f40a9800652da052c0031a31027e0018f748133000c3ce409780063dc204ac00323e1024e001879e8123000c753408f80061f12046c0031cbd02060018f8e80ff000c1e2407d800647d203dc00323e501ce0018f7280d3000c71140678006) (ReplayFast.packedGroup 4 0x1374a114023807e08d411b8494802b1734005400d9f0a389c7c484950051002e045800d006e00542978045000e0f7c012800b09a1007e4cb9284801f3504141817280170074007800b0069000e05c80390046000c047816f000d000e00f80030061008e00f803100460154001c71f0e3a000a011c00702de00c4c498023005a00ac0218031008e084c028804a805b00b40184047808e09d404f401f800e02e4018803f03fe014c00f800700a605ba00fc08f0452007c025405380a60156025803080a700c402980552ed9014e0298006806302e40184055a6e2001a018c0790062032c04e805f000d00c603c80312c8e0292018c63500b200c436286a1000e4d142e680d1117e0064043403180ae015438d80a3000e143401a930d006211b4073809680b3591c03c405780b601a416b804c8063016c018807c80ab015402b807b01d2018a02bc0ed01ce01ca02ac05b00ce03ac0344051803e001a019c0532ed9007e019801f0116090c05c80510732027c056803b057200d4986846d012d014605c8043873201a2019c6e50e3a1c8438b80070046004c02880650122019c34c818b0086007c50b823700660232028c71d0e424e6c00f808b046e1a1c0028035298e02e407280e908d6025a022c00707b2022a018c46d0129000e24a80030069))) (q (ReplayFast.packedGroup 3 0xf641ef9371002600640388035005e0074000804d09a2098c03540078172012c01f8007046a08dc012800f002e0084005839926e200cc0064017801e012c01f8007046a000c11b871f004e013c3b6800b003200ea007c04b002a3a24007871f0125003e0038025001e4d1401f8237005608d40018023001a00d4144801e801f009401f8007046a078c11b9647268a00b2003c04b004a00540188e890172024c38f8017001e001a018c0b9008100b6011800d006a036c7f4402b81e24a1a007c15301423a2449d801502e6003c1418d4301f500a67448092804b002c012803509d613dc281853300260adc01e40258016) (q (ReplayFast.packedGroup 2 0x46b78002800302e40038001002a006c05e4001800a000400a963301264b6c00480fc800b001c05c800b01fa012445f80cb0c6a000400a86c50f06026400c95768003001c00a8001001e024c00287830f0a4cfc0c18010801f0004006c007002a00a406540018002000e00380150172006a000c0030016) (ReplayFast.packedGroup 0 0x4580b9001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38599 : (runProg 6 (evenMask 217) (s38599,get4 s38599 0) p38599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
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
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h26 h63 h64 h72 h78 h86 h87 h90 h92 h102 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38599 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,(R Z7181 u16 16),(R u1 Z8 1)⟩,⟨Z990,(R (R Z4951 u63 63) u127 127),Z7669,Z990⟩,⟨Z1599,(R Z5532 u87 87),Z1599,Z1599⟩,⟨(R u113 Z2511 113),(R Z6562 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3708,(R Z7305 u16 16),(R Z188 u72 72)⟩,⟨Z1111,(R (R (R Z5094 u78 78) u86 86) u102 102),Z7813,Z1111⟩,⟨Z1874,Z5739,Z1874,Z1874⟩,⟨Z2670,(R Z6819 u92 92),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z437 65),(R Z4142 u78 78),Z7412,(R u65 Z437 65)⟩,⟨Z1292,(R (R Z5214 u86 86) u102 102),Z1292,Z1292⟩,⟨(R u8 Z2067 8),(R (R Z5851 u63 63) u127 127),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u64 Z2854 64),(R Z6930 u16 16),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z665 u78 78),Z4534,Z7562,(R Z665 u78 78)⟩,⟨Z1430,(R Z5374 u102 102),Z1430,Z1430⟩,⟨(R u107 Z2270 107),(R Z6280 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7013,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3557,Z7206,(R u65 Z32 65)⟩,⟨Z1006,(R (R (R Z4978 u63 63) u87 87) u127 127),(R Z7695 u92 92),Z1006⟩,⟨(R Z1646 u16 16),(R (R (R (R Z5565 u63 63) u87 87) u102 102) u127 127),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2528 49),(R Z6721 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3764,(R Z7328 u16 16),(R u65 Z237 65)⟩,⟨Z1157,(R Z5127 u78 78),Z1157,Z1157⟩,⟨(R u109 Z1930 109),(R Z5764 u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2712 113),Z6850,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z509 u90 90),Z4208,Z7432,(R Z509 u90 90)⟩,⟨(R u26 Z1317 26),(R (R Z5257 u63 63) u127 127),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6034,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2885,Z6950,Z2885,Z2885⟩⟩,⟨⟨Z758,(R (R Z4620 u63 63) u127 127),Z7586,Z758⟩,⟨Z1490,(R (R Z5407 u63 63) u127 127),Z1490,Z1490⟩,⟨(R u45 Z2312 45),Z6332,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 Z3209 126),(R Z7056 u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3609,(R Z7238 u92 92),(R u65 Z67 65)⟩,⟨Z1038,Z5023,(R Z7737 u92 92),Z1038⟩,⟨Z1754,Z5660,Z1754,Z1754⟩,⟨(R u49 Z2576 49),Z6758,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z304 8),Z3822,(R Z7351 u16 16),(R u8 Z304 8)⟩,⟨Z1203,(R Z5151 u78 78),Z1203,Z1203⟩,⟨Z2017,(R (R Z5787 u63 63) u127 127),Z2017,Z2017⟩,⟨(R u126 Z2762 126),Z6888,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4300,Z7455,(R u107 Z558 107)⟩,⟨Z1362,(R (R Z5284 u63 63) u127 127),Z1362,Z1362⟩,⟨(R u43 Z2213 43),Z6078,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2967 u62 62),(R Z6972 u92 92),(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4706 u63 63) u127 127),Z7608,(R (R Z827 u72 72) u78 78)⟩,⟨Z1514,(R Z5455 u86 86),Z1514,Z1514⟩,⟨(R u45 Z2331 45),Z6416,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3339,Z7102,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3652,Z7270,(R u65 Z127 65)⟩,⟨(R Z1094 u87 87),(R Z5063 u78 78),Z7774,(R Z1094 u87 87)⟩,⟨(R u107 Z1827 107),(R (R Z5701 u63 63) u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2650,Z6788,Z2650,Z2650⟩⟩,⟨⟨(R u8 Z359 8),Z4060,(R Z7378 u16 16),(R u8 Z359 8)⟩,⟨(R u8 Z1220 8),(R Z5178 u78 78),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2051,(R Z5818 u102 102),Z2051,Z2051⟩,⟨(R (R Z2838 u87 87) u127 127),Z6911,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4400 u87 87),(R Z7491 u92 92),(R Z612 u92 92)⟩,⟨(R Z1411 u92 92),(R (R (R Z5326 u63 63) u86 86) u127 127),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2238 107),(R Z6172 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3045 107),(R Z6993 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z932 u86 86),(R Z4916 u78 78),(R Z7643 u92 92),(R Z932 u86 86)⟩,⟨(R u126 Z1549 126),(R (R (R (R Z5487 u63 63) u86 86) u102 102) u127 127),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨Z2476,Z6478,Z2476,Z2476⟩,⟨Z3451,Z7142,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,Z7189,(R u65 Z20 65)⟩,⟨Z994,(R (R Z4958 u86 86) u102 102),Z7676,Z994⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5536 u87 87),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2516 113),Z6592,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3715,(R (R Z7310 u16 16) u92 92),(R Z192 u72 72)⟩,⟨Z1115,(R (R (R (R Z5101 u63 63) u78 78) u86 86) u127 127),Z7834,Z1115⟩,⟨Z1879,Z5744,Z1879,Z1879⟩,⟨Z2674,Z6824,Z2674,Z2674⟩⟩,⟨⟨Z459,(R Z4152 u78 78),Z7417,Z459⟩,⟨(R Z1304 u90 90),(R (R (R Z5221 u63 63) u86 86) u127 127),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2081,(R (R Z5861 u63 63) u127 127),Z2081,Z2081⟩,⟨(R u64 Z2858 64),Z6935,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4558 u102 102),Z7570,(R Z694 u16 16)⟩,⟨Z1438,(R (R Z5381 u63 63) u127 127),Z1438,Z1438⟩,⟨(R u107 Z2274 107),Z6304,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u109 Z3151 109),Z7022,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3570,Z7218,(R u1 Z37 1)⟩,⟨Z1016,(R (R Z5001 u63 63) u127 127),Z7702,Z1016⟩,⟨Z1665,(R (R (R Z5571 u63 63) u87 87) u127 127),Z1665,Z1665⟩,⟨(R u113 Z2549 113),Z6726,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3793,(R Z7334 u16 16),(R u8 Z251 8)⟩,⟨Z1161,(R Z5135 u78 78),Z1161,Z1161⟩,⟨Z1949,Z5770,Z1949,Z1949⟩,⟨(R u113 Z2719 113),Z6856,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4224 u102 102),Z7438,(R u43 Z516 43)⟩,⟨(R u26 Z1321 26),Z5264,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2155,Z6042,Z2155,Z2155⟩,⟨(R Z2890 u128 128),Z6959,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z772,(R Z4632 u102 102),(R Z7591 u92 92),Z772⟩,⟨Z1497,Z5412,Z1497,Z1497⟩,⟨(R u109 Z2316 109),Z6342,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3283 64),Z7069,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,Z7244,(R u65 Z71 65)⟩,⟨Z1042,(R Z5033 u102 102),(R Z7746 u92 92),Z1042⟩,⟨Z1772,Z5669,Z1772,Z1772⟩,⟨(R u113 Z2603 113),(R Z6767 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z310 8),Z3843,(R (R Z7356 u16 16) u92 92),(R u8 Z310 8)⟩,⟨(R u8 Z1207 8),(R (R (R Z5156 u63 63) u78 78) u127 127),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2025,(R Z5793 u102 102),Z2025,Z2025⟩,⟨Z2797,Z6895,Z2797,Z2797⟩⟩,⟨⟨(R Z586 u16 16),(R Z4326 u86 86),Z7459,(R Z586 u16 16)⟩,⟨Z1383,Z5293,Z1383,Z1383⟩,⟨(R u43 Z2225 43),Z6088,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u126 Z2984 126),Z6976,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4718 u63 63) u127 127),Z7623,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1518,(R Z5461 u86 86),Z1518,Z1518⟩,⟨(R u45 Z2338 45),Z6430,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3359,Z7112,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3660,Z7288,(R u8 Z152 8)⟩,⟨Z1099,(R Z5069 u78 78),Z7779,Z1099⟩,⟨Z1849,(R Z5709 u102 102),Z1849,Z1849⟩,⟨Z2654,(R Z6796 u92 92),Z2654,Z2654⟩⟩,⟨⟨(R u8 Z366 8),Z4084,(R Z7385 u16 16),(R u8 Z366 8)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R Z5183 u78 78),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨Z2055,(R (R (R Z5827 u63 63) u102 102) u127 127),Z2055,Z2055⟩,⟨(R u64 Z2842 64),(R Z6918 u16 16),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z617 u92 92),Z4476,Z7504,(R Z617 u92 92)⟩,⟨(R u26 Z1417 26),(R (R Z5332 u87 87) u102 102),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2242,Z6186,Z2242,Z2242⟩,⟨(R u64 Z3065 64),(R Z6997 u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z958,(R Z4923 u87 87),(R Z7648 u92 92),Z958⟩,⟨Z1574,(R (R (R Z5498 u63 63) u86 86) u127 127),Z1574,Z1574⟩,⟨(R Z2485 u128 128),(R Z6494 u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3456,Z7158,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3527,Z7193,(R u65 Z24 65)⟩,⟨Z998,(R (R (R Z4965 u63 63) u86 86) u127 127),Z7682,Z998⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z5547 u87 87),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2520 113),Z6664,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3741,(R Z7317 u16 16),(R u1 Z206 1)⟩,⟨Z1149,(R (R Z5106 u78 78) u87 87),Z1149,Z1149⟩,⟨Z1884,(R Z5753 u102 102),Z1884,Z1884⟩,⟨Z2678,Z6833,Z2678,Z2678⟩⟩,⟨⟨Z472,(R Z4168 u78 78),Z7421,Z472⟩,⟨(R u26 Z1309 26),(R Z5229 u87 87),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R (R Z2097 u72 72) u102 102),Z5954,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2869,Z6939,Z2869,Z2869⟩⟩,⟨⟨Z724,Z4576,Z7574,Z724⟩,⟨Z1470,Z5387,Z1470,Z1470⟩,⟨(R u107 Z2278 107),(R Z6312 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 Z3201 126),Z7027,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3578,Z7227,(R u1 Z42 1)⟩,⟨Z1022,Z5007,Z7723,Z1022⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R (R Z5576 u63 63) u87 87) u127 127),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2553 113),Z6736,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z267,Z3799,(R Z7340 u16 16),Z267⟩,⟨Z1165,(R (R Z5140 u78 78) u102 102),Z1165,Z1165⟩,⟨Z1961,Z5775,Z1961,Z1961⟩,⟨Z2731,Z6863,Z2731,Z2731⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4250 u63 63) u127 127),(R Z7444 u92 92),(R u43 Z531 43)⟩,⟨(R u26 Z1325 26),Z5272,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2178,Z6054,Z2178,Z2178⟩,⟨(R u113 Z2921 113),Z6963,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z776,(R (R Z4672 u63 63) u127 127),Z7597,Z776⟩,⟨Z1501,(R (R Z5421 u86 86) u87 87),Z1501,Z1501⟩,⟨(R u109 Z2323 109),Z6372,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 (R Z3289 u63 63) 64),Z7076,(R u64 (R Z3289 u63 63) 64),(R u64 (R Z3289 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R Z7251 u92 92),(R u1 Z91 1)⟩,⟨Z1064,Z5044,(R Z7759 u92 92),Z1064⟩,⟨Z1781,(R Z5684 u102 102),Z1781,Z1781⟩,⟨(R u113 Z2613 113),(R Z6774 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3868,(R Z7364 u16 16),(R Z348 u72 72)⟩,⟨Z1212,(R (R Z5165 u78 78) u102 102),Z1212,Z1212⟩,⟨Z2038,Z5798,Z2038,Z2038⟩,⟨(R Z2811 u63 63),Z6902,(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4348 u86 86),Z7476,(R Z590 u16 16)⟩,⟨Z1399,Z5298,Z1399,Z1399⟩,⟨(R u107 Z2229 107),Z6120,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2999,Z6980,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4728 u63 63) u127 127),(R Z7633 u92 92),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1522,(R Z5474 u86 86),Z1522,Z1522⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6444,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3395,(R Z7131 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z161,Z3675,(R Z7296 u16 16),Z161⟩,⟨Z1103,(R Z5078 u78 78),Z7787,Z1103⟩,⟨Z1858,Z5722,Z1858,Z1858⟩,⟨Z2662,Z6801,Z2662,Z2662⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4104,(R Z7393 u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R Z1253 u72 72) u86 86),Z5198,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u8 Z2059 8),(R (R (R Z5834 u63 63) u102 102) u127 127),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2846,(R (R Z6922 u16 16) u92 92),Z2846,Z2846⟩⟩,⟨⟨(R u45 Z627 45),Z4494,(R Z7526 u92 92),(R u45 Z627 45)⟩,⟨Z1422,(R (R (R Z5339 u63 63) u87 87) u127 127),Z1422,Z1422⟩,⟨(R u43 Z2246 43),Z6218,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3092,Z7002,Z3092,Z3092⟩⟩,⟨⟨Z971,(R (R Z4936 u63 63) u127 127),Z7653,Z971⟩,⟨Z1580,(R (R (R Z5505 u63 63) u86 86) u127 127),Z1580,Z1580⟩,⟨(R u49 Z2495 49),Z6520,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3463,(R Z7173 u16 16),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3545,Z7199,(R u65 Z28 65)⟩,⟨Z1002,(R Z4972 u87 87),(R Z7689 u92 92),Z1002⟩,⟨(R u64 Z1632 64),(R (R (R Z5558 u63 63) u87 87) u127 127),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2524 49),(R Z6715 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R (R Z7322 u16 16) u92 92),(R u65 Z227 65)⟩,⟨Z1153,(R (R Z5110 u78 78) u87 87),Z1153,Z1153⟩,⟨Z1888,Z5758,Z1888,Z1888⟩,⟨(R u49 Z2682 49),(R Z6844 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z500,(R (R (R Z4188 u63 63) u78 78) u127 127),Z7426,Z500⟩,⟨(R u26 Z1313 26),Z5247,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R (R Z2101 u72 72) u102 102),Z5982,(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨Z2876,Z6943,Z2876,Z2876⟩⟩,⟨⟨(R Z749 u16 16),Z4596,Z7579,(R Z749 u16 16)⟩,⟨Z1477,(R (R (R Z5396 u63 63) u102 102) u127 127),Z1477,Z1477⟩,⟨(R u45 Z2305 45),Z6320,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u126 Z3205 126) u128 128),Z7045,(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,Z7233,(R u65 Z63 65)⟩,⟨Z1031,Z5016,Z7728,Z1031⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5581 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2557 113),Z6745,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),Z3813,(R Z7345 u16 16),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1169,(R (R (R Z5147 u63 63) u78 78) u127 127),Z1169,Z1169⟩,⟨Z1967,Z5780,Z1967,Z1967⟩,⟨(R Z2756 u62 62),Z6872,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u107 Z551 107),Z4280,(R Z7449 u92 92),(R u107 Z551 107)⟩,⟨(R u26 Z1330 26),Z5278,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2204,Z6066,Z2204,Z2204⟩,⟨Z2942,Z6967,Z2942,Z2942⟩⟩,⟨⟨Z822,(R (R Z4691 u63 63) u127 127),Z7601,Z822⟩,⟨Z1507,(R (R Z5427 u86 86) u87 87),Z1507,Z1507⟩,⟨(R u109 Z2327 109),Z6408,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3319,Z7095,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,Z7260,(R u65 Z117 65)⟩,⟨(R (R Z1089 u86 86) u87 87),(R (R Z5053 u63 63) u127 127),Z7770,(R (R Z1089 u86 86) u87 87)⟩,⟨Z1807,(R (R Z5692 u63 63) u127 127),Z1807,Z1807⟩,⟨Z2626,Z6780,Z2626,Z2626⟩⟩,⟨⟨(R Z352 u87 87),Z3889,(R Z7368 u16 16),(R Z352 u87 87)⟩,⟨Z1216,(R (R Z5169 u78 78) u102 102),Z1216,Z1216⟩,⟨Z2047,(R (R Z5810 u63 63) u127 127),Z2047,Z2047⟩,⟨Z2819,(R Z6907 u92 92),Z2819,Z2819⟩⟩,⟨⟨Z596,(R Z4376 u87 87),Z7483,Z596⟩,⟨(R Z1407 u92 92),(R (R Z5306 u63 63) u127 127),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2234 107),Z6148,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3028 107),Z6987,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z906,(R Z4911 u78 78),Z7638,Z906⟩,⟨(R u26 Z1530 26),(R (R Z5482 u86 86) u102 102),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6458,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3433,Z7138,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z177,Z3683,(R Z7301 u16 16),Z177⟩,⟨Z1107,(R Z5084 u78 78),Z7792,Z1107⟩,⟨Z1864,Z5732,Z1864,Z1864⟩,⟨Z2666,Z6809,Z2666,Z2666⟩⟩,⟨⟨Z406,(R Z4128 u78 78),Z7402,Z406⟩,⟨(R u26 Z1258 26),(R (R Z5207 u63 63) u127 127),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2063,Z5843,Z2063,Z2063⟩,⟨Z2850,(R Z6926 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R u109 Z659 109),Z4516,Z7533,(R u109 Z659 109)⟩,⟨(R u26 Z1426 26),(R (R Z5362 u63 63) u127 127),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u43 Z2250 43),(R Z6242 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3102 u92 92),Z7006,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z985 u87 87),Z4943,Z7657,(R Z985 u87 87)⟩,⟨Z1589,(R Z5526 u87 87),Z1589,Z1589⟩,⟨(R u113 Z2507 113),(R Z6548 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3489,(R Z7177 u16 16),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3501,(R Z7183 u16 16),(R u1 Z12 1)⟩,⟨Z991,(R (R Z4952 u86 86) u87 87),Z7673,Z991⟩,⟨Z1601,(R Z5533 u87 87),Z1601,Z1601⟩,⟨(R u113 Z2512 113),Z6584,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3710,(R Z7307 u16 16),(R Z189 u72 72)⟩,⟨Z1112,(R (R Z5096 u78 78) u86 86),Z7815,Z1112⟩,⟨Z1875,Z5740,Z1875,Z1875⟩,⟨Z2671,Z6820,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z440 65),(R Z4144 u78 78),(R Z7413 u92 92),(R u65 Z440 65)⟩,⟨Z1293,(R Z5215 u86 86),Z1293,Z1293⟩,⟨(R u8 Z2068 8),Z5854,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u64 Z2855 64),Z6932,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z688,(R (R Z4550 u63 63) u127 127),Z7567,Z688⟩,⟨Z1431,Z5376,Z1431,Z1431⟩,⟨(R u107 Z2271 107),Z6298,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7014,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3564,Z7215,(R u65 Z34 65)⟩,⟨Z1007,Z4992,Z7697,Z1007⟩,⟨Z1653,(R Z5566 u87 87),Z1653,Z1653⟩,⟨(R u49 Z2529 49),Z6722,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R Z7330 u16 16),(R u65 Z239 65)⟩,⟨Z1158,(R Z5128 u78 78),Z1158,Z1158⟩,⟨(R u109 Z1931 109),(R Z5765 u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),Z6851,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4210,(R Z7434 u92 92),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1318 26),Z5258,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6036,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2887 u128 128),Z6953,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z762,(R Z4624 u102 102),(R Z7588 u92 92),Z762⟩,⟨Z1491,Z5408,Z1491,Z1491⟩,⟨(R u109 Z2313 109),Z6334,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7059 u16 16),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3610,Z7239,(R u65 Z68 65)⟩,⟨(R Z1039 u92 92),(R (R Z5028 u63 63) u127 127),(R Z7738 u92 92),(R Z1039 u92 92)⟩,⟨Z1755,(R (R Z5662 u63 63) u127 127),Z1755,Z1755⟩,⟨(R u49 Z2579 49),(R Z6764 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z306 8),Z3823,(R (R Z7353 u16 16) u92 92),(R u8 Z306 8)⟩,⟨(R u8 Z1204 8),(R Z5152 u78 78),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2018,(R Z5789 u102 102),Z2018,Z2018⟩,⟨(R u126 Z2771 126),Z6889,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z559,(R (R Z4310 u63 63) u127 127),Z7456,Z559⟩,⟨Z1365,(R Z5289 u102 102),Z1365,Z1365⟩,⟨(R u43 Z2214 43),Z6080,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z2973 126),Z6973,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z4708 u63 63) u127 127),Z7610,(R (R Z829 u72 72) u78 78)⟩,⟨Z1515,(R (R Z5456 u86 86) u102 102),Z1515,Z1515⟩,⟨(R u45 Z2333 45),Z6420,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3351,Z7105,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3653,Z7283,(R u65 Z128 65)⟩,⟨Z1096,(R Z5064 u78 78),Z7776,Z1096⟩,⟨(R u107 Z1828 107),(R (R Z5704 u63 63) u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2651,Z6789,Z2651,Z2651⟩⟩,⟨⟨(R u8 Z360 8),Z4076,(R Z7379 u16 16),(R u8 Z360 8)⟩,⟨(R u8 Z1221 8),(R Z5179 u78 78),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2052,(R Z5819 u102 102),Z2052,Z2052⟩,⟨(R (R Z2839 u87 87) u127 127),Z6913,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4402 u87 87),Z7492,(R Z614 u92 92)⟩,⟨(R u26 Z1414 26),(R Z5328 u87 87),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2239 107),Z6174,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3047 u127 127),(R Z6994 u92 92),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z4917 u78 78),(R Z7644 u92 92),(R (R Z934 u86 86) u90 90)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),(R Z5491 u86 86),(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨Z2479,Z6480,Z2479,Z2479⟩,⟨Z3452,Z7145,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,Z7190,(R u65 Z21 65)⟩,⟨Z995,(R Z4960 u86 86),Z7678,Z995⟩,⟨(R Z1621 u127 127),(R Z5539 u87 87),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2517 113),Z6616,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3721,(R Z7311 u16 16),(R Z193 u72 72)⟩,⟨Z1119,(R (R Z5103 u78 78) u87 87),Z7837,Z1119⟩,⟨Z1880,(R (R Z5746 u63 63) u127 127),Z1880,Z1880⟩,⟨Z2675,Z6826,Z2675,Z2675⟩⟩,⟨⟨Z463,(R Z4156 u78 78),Z7418,Z463⟩,⟨(R Z1305 u90 90),(R Z5224 u87 87),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2083,(R (R Z5865 u63 63) u127 127),Z2083,Z2083⟩,⟨Z2859,(R Z6936 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R Z695 u16 16),(R Z4560 u102 102),Z7571,(R Z695 u16 16)⟩,⟨Z1466,(R Z5382 u102 102),Z1466,Z1466⟩,⟨(R u107 Z2275 107),Z6306,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 Z3189 126),Z7023,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,Z7219,(R u1 Z38 1)⟩,⟨Z1018,Z5003,Z7703,Z1018⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z5572 u87 87),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2550 113),Z6727,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3794,(R Z7336 u16 16),(R u8 Z261 8)⟩,⟨Z1162,(R (R (R Z5137 u63 63) u78 78) u127 127),Z1162,Z1162⟩,⟨Z1955,Z5771,Z1955,Z1955⟩,⟨(R u113 Z2720 113),Z6857,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4232,Z7440,(R u43 Z519 43)⟩,⟨(R u26 Z1322 26),Z5265,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2175,Z6044,Z2175,Z2175⟩,⟨(R Z2891 u128 128),Z6960,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z773,(R (R (R Z4646 u63 63) u102 102) u127 127),(R Z7592 u92 92),Z773⟩,⟨Z1498,(R (R Z5414 u63 63) u127 127),Z1498,Z1498⟩,⟨(R u109 Z2317 109),Z6350,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3284 64),Z7070,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨Z87,Z3615,Z7246,Z87⟩,⟨Z1044,(R (R (R Z5035 u63 63) u102 102) u127 127),(R Z7750 u92 92),Z1044⟩,⟨(R Z1778 u102 102),(R (R Z5671 u63 63) u127 127),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2604 113),(R (R Z6769 u16 16) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z320,Z3854,(R (R Z7357 u16 16) u92 92),Z320⟩,⟨(R u8 Z1209 8),(R Z5161 u78 78),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2026,(R (R (R Z5795 u63 63) u102 102) u127 127),Z2026,Z2026⟩,⟨(R Z2808 u63 63),Z6896,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4334 u86 86),Z7464,(R Z587 u16 16)⟩,⟨Z1385,Z5294,Z1385,Z1385⟩,⟨(R u107 Z2226 107),Z6092,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2986,Z6977,Z2986,Z2986⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4719 u63 63) u127 127),Z7625,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1519,(R (R (R Z5463 u63 63) u86 86) u127 127),Z1519,Z1519⟩,⟨(R u109 Z2356 109),Z6434,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3392,Z7119,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3671,(R Z7293 u16 16),(R u8 Z158 8)⟩,⟨Z1100,(R (R (R Z5072 u63 63) u78 78) u127 127),Z7782,Z1100⟩,⟨Z1850,Z5711,Z1850,Z1850⟩,⟨Z2659,Z6797,Z2659,Z2659⟩⟩,⟨⟨(R u8 Z369 8),Z4088,(R Z7388 u16 16),(R u8 Z369 8)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z5186 u63 63) u78 78) u127 127),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u8 Z2056 8),(R Z5828 u102 102),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2843,(R Z6919 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z618,Z4480,Z7507,Z618⟩,⟨Z1418,(R Z5334 u87 87),Z1418,Z1418⟩,⟨(R u43 Z2243 43),Z6188,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3067,(R Z6998 u92 92),Z3067,Z3067⟩⟩,⟨⟨Z959,Z4925,(R Z7649 u92 92),Z959⟩,⟨Z1575,(R Z5499 u86 86),Z1575,Z1575⟩,⟨(R Z2486 u128 128),(R Z6496 u92 92),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3458,Z7159,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,Z7194,(R u65 Z25 65)⟩,⟨Z999,(R Z4967 u87 87),Z7683,Z999⟩,⟨Z1625,(R (R (R Z5550 u63 63) u87 87) u127 127),Z1625,Z1625⟩,⟨(R u113 Z2521 113),Z6682,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,(R Z7318 u16 16),(R u65 Z221 65)⟩,⟨Z1150,(R (R (R Z5107 u78 78) u87 87) u102 102),Z1150,Z1150⟩,⟨Z1885,Z5754,Z1885,Z1885⟩,⟨Z2679,(R Z6839 u92 92),Z2679,Z2679⟩⟩,⟨⟨(R u26 Z475 26),(R Z4172 u78 78),Z7423,(R u26 Z475 26)⟩,⟨(R u26 Z1310 26),(R Z5231 u87 87),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R (R Z2098 u72 72) u102 102),Z5956,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2870,Z6940,Z2870,Z2870⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4586 u63 63) u127 127),Z7575,(R Z746 u16 16)⟩,⟨Z1471,(R (R Z5389 u63 63) u127 127),Z1471,Z1471⟩,⟨(R u45 Z2299 45),Z6314,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3202 126),Z7029,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3582,(R Z7228 u92 92),(R u1 Z44 1)⟩,⟨Z1025,Z5009,Z7724,Z1025⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5577 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2554 113),Z6739,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3800,(R Z7341 u16 16),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1166,(R Z5143 u78 78),Z1166,Z1166⟩,⟨Z1962,Z5776,Z1962,Z1962⟩,⟨Z2734,Z6869,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4252 u63 63) u127 127),(R Z7445 u92 92),(R u107 Z545 107)⟩,⟨(R u26 Z1326 26),Z5273,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2201,Z6056,Z2201,Z2201⟩,⟨(R u113 Z2928 113),Z6964,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z809,Z4676,Z7598,Z809⟩,⟨Z1503,(R (R Z5424 u86 86) u87 87),Z1503,Z1503⟩,⟨(R u109 Z2324 109),Z6402,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R Z3290 u62 62) 64),Z7078,(R u64 (R Z3290 u62 62) 64),(R u64 (R Z3290 u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R Z7253 u92 92),(R u1 Z100 1)⟩,⟨Z1065,(R (R Z5046 u63 63) u127 127),(R Z7760 u92 92),Z1065⟩,⟨(R Z1782 u102 102),(R (R (R Z5686 u63 63) u102 102) u127 127),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2614 113),(R Z6775 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3875,(R Z7365 u16 16),(R (R Z349 u72 72) u87 87)⟩,⟨(R u8 Z1213 8),(R (R Z5166 u78 78) u102 102),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2043,Z5804,Z2043,Z2043⟩,⟨(R Z2812 u63 63),Z6904,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (R Z4366 u63 63) u86 86) u127 127),Z7477,(R Z591 u16 16)⟩,⟨Z1400,Z5300,Z1400,Z1400⟩,⟨(R u107 Z2230 107),Z6124,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3002 43),(R Z6982 u92 92),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4905 u78 78),Z7634,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u26 Z1524 26),(R Z5477 u86 86),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6452,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3399,(R Z7132 u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z165,Z3677,(R (R Z7297 u16 16) u92 92),Z165⟩,⟨Z1104,(R Z5079 u78 78),Z7788,Z1104⟩,⟨Z1859,(R (R Z5724 u63 63) u127 127),Z1859,Z1859⟩,⟨Z2663,Z6802,Z2663,Z2663⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4108,Z7398,(R (R u8 Z377 8) u16 16)⟩,⟨Z1254,Z5202,Z1254,Z1254⟩,⟨Z2060,(R (R (R Z5836 u63 63) u102 102) u127 127),Z2060,Z2060⟩,⟨Z2847,(R Z6923 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u45 Z628 45),Z4496,(R Z7527 u92 92),(R u45 Z628 45)⟩,⟨Z1423,Z5353,Z1423,Z1423⟩,⟨(R u43 Z2247 43),Z6220,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3099 u128 128),Z7003,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z982,(R Z4938 u87 87),Z7654,Z982⟩,⟨Z1583,(R (R (R Z5507 u63 63) u86 86) u127 127),Z1583,Z1583⟩,⟨(R u49 Z2496 49),Z6526,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3464,(R Z7174 u16 16),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3546,Z7200,(R u65 Z29 65)⟩,⟨Z1003,(R Z4973 u87 87),(R Z7691 u92 92),Z1003⟩,⟨(R u64 Z1634 64),(R (R Z5559 u87 87) u102 102),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2525 49),Z6716,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3761,(R Z7323 u16 16),(R u65 Z231 65)⟩,⟨Z1154,(R (R Z5111 u78 78) u87 87),Z1154,Z1154⟩,⟨Z1889,(R (R Z5760 u63 63) u127 127),Z1889,Z1889⟩,⟨(R u49 Z2688 49),(R Z6846 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4196 u86 86),Z7428,(R (R Z506 u78 78) u90 90)⟩,⟨(R u26 Z1314 26),Z5248,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5994,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2878,Z6944,Z2878,Z2878⟩⟩,⟨⟨Z750,Z4600,Z7580,Z750⟩,⟨Z1487,Z5397,Z1487,Z1487⟩,⟨(R u45 Z2309 45),Z6326,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R u126 Z3206 126) u128 128),(R Z7053 u16 16),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,Z7234,(R u65 Z64 65)⟩,⟨Z1034,Z5017,(R Z7733 u92 92),Z1034⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5583 u63 63) u87 87) u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6748 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z3818,(R Z7347 u16 16),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1170,(R Z5148 u78 78),Z1170,Z1170⟩,⟨Z1969,(R (R Z5782 u63 63) u127 127),Z1969,Z1969⟩,⟨Z2757,Z6876,Z2757,Z2757⟩⟩,⟨⟨(R u107 Z554 107),Z4296,(R Z7451 u92 92),(R u107 Z554 107)⟩,⟨(R u26 Z1333 26),Z5279,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2205,Z6068,Z2205,Z2205⟩,⟨Z2946,Z6968,Z2946,Z2946⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z4692 u63 63) u127 127),Z7602,(R (R Z824 u72 72) u78 78)⟩,⟨Z1509,(R (R (R (R Z5430 u63 63) u86 86) u87 87) u127 127),Z1509,Z1509⟩,⟨(R u109 Z2328 109),(R Z6410 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3322,(R Z7097 u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,Z7261,(R u65 Z118 65)⟩,⟨(R (R Z1090 u86 86) u87 87),(R (R Z5055 u63 63) u127 127),Z7771,(R (R Z1090 u86 86) u87 87)⟩,⟨(R u107 Z1815 107),Z5693,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2628,Z6781,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z354 8),Z3890,(R Z7373 u16 16),(R u8 Z354 8)⟩,⟨(R u8 Z1217 8),(R (R (R (R Z5171 u63 63) u78 78) u102 102) u127 127),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2048,Z5811,Z2048,Z2048⟩,⟨(R Z2834 u127 127),Z6908,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z602,(R Z4378 u87 87),Z7484,Z602⟩,⟨(R Z1408 u92 92),Z5307,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2235 107),Z6152,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3033 107),Z6988,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z925,(R Z4912 u78 78),Z7639,Z925⟩,⟨(R u26 Z1531 26),(R (R Z5483 u86 86) u102 102),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6460,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3434,Z7139,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z181,Z3684,(R Z7302 u16 16),Z181⟩,⟨Z1108,(R (R (R Z5087 u63 63) u78 78) u127 127),Z7797,Z1108⟩,⟨Z1866,Z5735,Z1866,Z1866⟩,⟨Z2667,Z6810,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4132 u78 78) u86 86),Z7406,(R u1 Z414 1)⟩,⟨(R u26 Z1261 26),(R Z5210 u86 86),(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u8 Z2064 8),(R (R Z5846 u63 63) u127 127),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u64 Z2851 64),(R Z6927 u16 16),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u109 Z660 109),Z4518,Z7534,(R u109 Z660 109)⟩,⟨(R u26 Z1427 26),Z5368,(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2251 43),(R Z6252 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7007,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z986,(R Z4944 u102 102),Z7658,Z986⟩,⟨(R Z1594 u63 63),(R Z5527 u87 87),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u113 Z2508 113),(R Z6550 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3491,(R (R Z7178 u16 16) u92 92),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R Z7184 u16 16),(R u1 Z18 1)⟩,⟨Z992,(R Z4955 u86 86),Z7674,Z992⟩,⟨Z1604,(R (R Z5534 u87 87) u102 102),Z1604,Z1604⟩,⟨(R u113 Z2513 113),Z6586,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3712,(R Z7308 u16 16),(R Z190 u72 72)⟩,⟨Z1113,(R (R Z5097 u78 78) u86 86),Z7819,Z1113⟩,⟨Z1876,(R (R Z5742 u63 63) u127 127),Z1876,Z1876⟩,⟨Z2672,Z6821,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z446 65),(R Z4146 u78 78),Z7414,(R u65 Z446 65)⟩,⟨(R Z1301 u90 90),(R Z5218 u86 86),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u8 Z2069 8),(R (R Z5856 u63 63) u127 127),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2856,Z6933,Z2856,Z2856⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4552 u63 63) u127 127),(R Z7568 u92 92),(R Z692 u16 16)⟩,⟨Z1432,Z5377,Z1432,Z1432⟩,⟨(R u107 Z2272 107),Z6300,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7016,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3566,Z7216,Z35⟩,⟨Z1008,Z4997,Z7700,Z1008⟩,⟨Z1654,(R Z5568 u87 87),Z1654,Z1654⟩,⟨(R u49 Z2530 49),Z6724,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,Z3769,(R Z7332 u16 16),Z247⟩,⟨Z1159,(R (R Z5130 u78 78) u102 102),Z1159,Z1159⟩,⟨(R u109 Z1936 109),(R (R (R Z5767 u63 63) u102 102) u127 127),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2714 113),Z6852,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4216,Z7435,(R (R Z511 u78 78) u90 90)⟩,⟨(R u26 Z1319 26),Z5262,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6037 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2888 u128 128),Z6955,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z764,(R Z4626 u102 102),(R Z7589 u92 92),Z764⟩,⟨Z1493,Z5409,Z1493,Z1493⟩,⟨(R u109 Z2314 109),Z6336,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3281 64),(R Z7062 u16 16),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3612,Z7240,(R u65 Z69 65)⟩,⟨(R Z1040 u92 92),(R Z5030 u102 102),(R Z7739 u92 92),(R Z1040 u92 92)⟩,⟨Z1756,Z5666,Z1756,Z1756⟩,⟨(R u49 Z2588 49),(R Z6765 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3825,(R (R Z7354 u16 16) u92 92),(R u8 Z308 8)⟩,⟨Z1205,(R Z5153 u78 78),Z1205,Z1205⟩,⟨Z2020,(R Z5791 u102 102),Z2020,Z2020⟩,⟨(R (R Z2783 u86 86) u102 102),(R Z6891 u92 92),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨Z565,(R (R Z4312 u63 63) u127 127),Z7457,Z565⟩,⟨Z1371,(R (R (R Z5291 u63 63) u102 102) u127 127),Z1371,Z1371⟩,⟨(R u43 Z2216 43),Z6082,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 Z2978 126),Z6974,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4712,Z7614,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1516,(R Z5458 u86 86),Z1516,Z1516⟩,⟨(R u45 Z2334 45),Z6422,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3352,(R Z7108 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3654,Z7284,(R u65 Z130 65)⟩,⟨Z1097,(R Z5066 u78 78),Z7777,Z1097⟩,⟨Z1833,(R (R Z5706 u63 63) u127 127),Z1833,Z1833⟩,⟨Z2652,Z6793,Z2652,Z2652⟩⟩,⟨⟨(R u8 Z363 8),Z4078,(R Z7381 u16 16),(R u8 Z363 8)⟩,⟨Z1223,(R Z5180 u78 78),Z1223,Z1223⟩,⟨(R u8 Z2053 8),(R Z5820 u102 102),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2840,Z6915,Z2840,Z2840⟩⟩,⟨⟨(R Z615 u92 92),(R (R (R Z4418 u63 63) u87 87) u127 127),(R Z7502 u92 92),(R Z615 u92 92)⟩,⟨(R u26 Z1415 26),(R Z5330 u87 87),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2240 107),Z6176,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3052,(R Z6995 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z936,(R Z4918 u78 78),(R Z7646 u92 92),Z936⟩,⟨Z1572,(R (R (R Z5493 u63 63) u86 86) u127 127),Z1572,Z1572⟩,⟨(R Z2482 u128 128),Z6484,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3454,Z7150,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,Z7191,(R u65 Z22 65)⟩,⟨Z996,(R Z4961 u86 86),Z7679,Z996⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R (R Z5541 u63 63) u87 87) u127 127),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2518 113),Z6620,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z194,Z3733,(R Z7315 u16 16),Z194⟩,⟨Z1120,(R (R Z5104 u78 78) u87 87),Z7843,Z1120⟩,⟨Z1882,(R (R Z5749 u63 63) u127 127),Z1882,Z1882⟩,⟨Z2676,(R Z6829 u92 92),Z2676,Z2676⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4160 u78 78) u102 102),Z7419,(R u26 Z469 26)⟩,⟨Z1306,(R Z5225 u87 87),Z1306,Z1306⟩,⟨Z2092,(R (R Z5867 u63 63) u127 127),Z2092,Z2092⟩,⟨(R u64 Z2860 64),Z6937,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z696,Z4568,Z7572,Z696⟩,⟨Z1467,Z5384,Z1467,Z1467⟩,⟨(R u107 Z2276 107),Z6308,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3191 126),Z7024,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,Z7223,(R u1 Z39 1)⟩,⟨Z1019,(R Z5004 u102 102),Z7706,Z1019⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5573 u87 87),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2551 113),(R Z6732 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3795,(R Z7338 u16 16),(R u8 Z262 8)⟩,⟨Z1163,(R Z5138 u78 78),Z1163,Z1163⟩,⟨Z1956,(R (R Z5773 u63 63) u127 127),Z1956,Z1956⟩,⟨(R u113 Z2725 113),Z6858,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z521 43),Z4234,Z7441,(R u43 Z521 43)⟩,⟨(R u26 Z1323 26),(R (R Z5267 u63 63) u127 127),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2176,Z6050,Z2176,Z2176⟩,⟨(R Z2892 u128 128),(R Z6961 u92 92),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z774,(R (R (R Z4648 u63 63) u102 102) u127 127),(R Z7593 u92 92),Z774⟩,⟨Z1499,(R (R Z5416 u63 63) u127 127),Z1499,Z1499⟩,⟨(R u109 Z2319 109),Z6354,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 (R (R Z3286 u62 62) u63 63) 64),Z7071,(R u64 (R (R Z3286 u62 62) u63 63) 64),(R u64 (R (R Z3286 u62 62) u63 63) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3616,(R Z7248 u92 92),Z88⟩,⟨Z1045,Z5036,(R Z7752 u92 92),Z1045⟩,⟨(R Z1779 u102 102),Z5677,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2605 113),(R Z6770 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z341,Z3861,(R (R Z7358 u16 16) u92 92),Z341⟩,⟨Z1210,(R Z5162 u78 78),Z1210,Z1210⟩,⟨Z2032,Z5796,Z2032,Z2032⟩,⟨(R Z2809 u63 63),Z6897,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4340 u86 86) u102 102),Z7466,(R Z588 u16 16)⟩,⟨Z1397,Z5295,Z1397,Z1397⟩,⟨(R u107 Z2227 107),(R Z6108 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 Z2989 126),Z6978,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4720 u63 63) u127 127),Z7628,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u26 Z1520 26),(R (R (R Z5472 u63 63) u86 86) u127 127),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6440,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3393,(R Z7128 u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3672,(R Z7294 u16 16),(R u8 Z159 8)⟩,⟨Z1101,(R (R Z5074 u78 78) u87 87),Z7783,Z1101⟩,⟨Z1853,(R (R Z5716 u63 63) u127 127),Z1853,Z1853⟩,⟨Z2660,Z6798,Z2660,Z2660⟩⟩,⟨⟨(R u8 Z372 8),(R Z4092 u102 102),(R Z7390 u16 16),(R u8 Z372 8)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z5189 u63 63) u78 78) u127 127),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨Z2057,(R (R (R Z5831 u63 63) u102 102) u127 127),Z2057,Z2057⟩,⟨Z2844,(R Z6920 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u45 Z622 45),(R Z4484 u102 102),Z7513,(R u45 Z622 45)⟩,⟨Z1419,(R Z5335 u87 87),Z1419,Z1419⟩,⟨(R u43 Z2244 43),(R Z6194 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3070 64),(R Z6999 u92 92),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z960,Z4930,(R Z7650 u92 92),Z960⟩,⟨Z1577,(R Z5500 u86 86),Z1577,Z1577⟩,⟨(R u49 Z2490 49),Z6504,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3460,Z7163,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3533,Z7196,(R u65 Z26 65)⟩,⟨Z1000,(R Z4968 u87 87),Z7685,Z1000⟩,⟨(R u64 Z1629 64),(R Z5553 u87 87),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨Z2522,Z6713,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z225 65),Z3758,(R Z7320 u16 16),(R u65 Z225 65)⟩,⟨Z1151,(R (R Z5108 u78 78) u87 87),Z1151,Z1151⟩,⟨Z1886,Z5756,Z1886,Z1886⟩,⟨Z2680,(R Z6842 u92 92),Z2680,Z2680⟩⟩,⟨⟨(R u26 Z478 26),(R Z4176 u78 78),(R Z7424 u92 92),(R u26 Z478 26)⟩,⟨(R u26 Z1311 26),(R Z5232 u87 87),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R (R Z2099 u72 72) u102 102),Z5960,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2872,Z6941,Z2872,Z2872⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4588 u63 63) u127 127),Z7576,(R Z747 u16 16)⟩,⟨Z1472,(R Z5393 u102 102),Z1472,Z1472⟩,⟨(R u45 Z2300 45),Z6316,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u126 Z3203 126),Z7031,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3583,Z7229,(R u1 Z45 1)⟩,⟨Z1027,(R (R Z5011 u63 63) u127 127),Z7725,Z1027⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5578 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2555 113),Z6740,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3810,(R (R Z7343 u16 16) u92 92),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1167,(R Z5144 u78 78),Z1167,Z1167⟩,⟨Z1965,(R (R Z5778 u63 63) u127 127),Z1965,Z1965⟩,⟨Z2750,Z6870,Z2750,Z2750⟩⟩,⟨⟨(R u107 Z547 107),Z4268,(R Z7447 u92 92),(R u107 Z547 107)⟩,⟨(R u26 Z1327 26),Z5274,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2202,(R Z6062 u92 92),Z2202,Z2202⟩,⟨(R u113 Z2934 113),Z6965,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z810,Z4680,Z7599,Z810⟩,⟨Z1504,(R (R Z5425 u86 86) u87 87),Z1504,Z1504⟩,⟨(R u109 Z2325 109),Z6404,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3317,Z7086,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,(R Z7255 u92 92),(R u65 Z115 65)⟩,⟨Z1068,Z5047,(R Z7763 u92 92),Z1068⟩,⟨Z1784,Z5687,Z1784,Z1784⟩,⟨(R u113 Z2616 113),(R Z6777 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3881,(R Z7366 u16 16),(R (R Z350 u72 72) u87 87)⟩,⟨Z1214,(R (R Z5167 u78 78) u102 102),Z1214,Z1214⟩,⟨Z2044,(R (R Z5806 u63 63) u127 127),Z2044,Z2044⟩,⟨(R Z2813 u63 63),Z6905,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z592,(R (R (R Z4368 u63 63) u86 86) u127 127),Z7479,Z592⟩,⟨Z1401,(R (R Z5302 u63 63) u127 127),Z1401,Z1401⟩,⟨(R u107 Z2232 107),(R Z6132 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3009 43),Z6983,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z883,(R (R Z4907 u78 78) u87 87),Z7635,Z883⟩,⟨(R u26 Z1525 26),(R Z5478 u86 86),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6454 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3401,(R Z7135 u92 92),Z3401,Z3401⟩⟩⟩,⟨⟨⟨Z175,Z3679,(R Z7298 u16 16),Z175⟩,⟨Z1105,(R (R Z5080 u78 78) u102 102),Z7789,Z1105⟩,⟨Z1862,(R Z5729 u102 102),Z1862,Z1862⟩,⟨Z2664,Z6806,Z2664,Z2664⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R Z4120 u63 63) u127 127),Z7399,(R (R u8 Z378 8) u16 16)⟩,⟨(R u26 Z1255 26),Z5203,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2061,Z5840,Z2061,Z2061⟩,⟨(R u64 Z2848 64),(R Z6924 u16 16),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4510 u63 63) u127 127),Z7531,(R u45 Z634 45)⟩,⟨(R u26 Z1424 26),(R Z5355 u102 102),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2248 43),(R Z6234 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3100 u92 92) u128 128),Z7004,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z983 u87 87),Z4940,Z7655,(R Z983 u87 87)⟩,⟨Z1584,(R Z5521 u87 87),Z1584,Z1584⟩,⟨(R u49 Z2505 49),(R Z6534 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,(R Z7175 u16 16),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3547,Z7203,(R u65 Z30 65)⟩,⟨Z1004,(R Z4974 u87 87),(R Z7692 u92 92),Z1004⟩,⟨(R u64 Z1638 64),(R (R Z5562 u87 87) u102 102),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2526 49),Z6718,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,(R Z7325 u16 16),(R u65 Z232 65)⟩,⟨Z1155,(R (R Z5112 u78 78) u87 87),Z1155,Z1155⟩,⟨Z1890,(R Z5761 u102 102),Z1890,Z1890⟩,⟨(R u49 Z2694 49),Z6848,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4200 u87 87),Z7429,(R Z507 u78 78)⟩,⟨(R u26 Z1315 26),Z5252,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6006,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2879,Z6946,Z2879,Z2879⟩⟩,⟨⟨Z752,Z4604,Z7583,Z752⟩,⟨Z1488,Z5404,Z1488,Z1488⟩,⟨(R u45 Z2310 45),Z6328,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u126 Z3207 126) u128 128),(R Z7054 u16 16),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3606,Z7235,(R u65 Z65 65)⟩,⟨(R Z1036 u92 92),Z5018,(R Z7735 u92 92),(R Z1036 u92 92)⟩,⟨Z1731,(R (R (R Z5585 u63 63) u87 87) u127 127),Z1731,Z1731⟩,⟨Z2574,Z6749,Z2574,Z2574⟩⟩,⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),Z3820,(R Z7348 u16 16),(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1201,(R (R Z5149 u78 78) u102 102),Z1201,Z1201⟩,⟨Z1996,Z5783,Z1996,Z1996⟩,⟨(R Z2759 u62 62),(R Z6885 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u107 Z556 107),Z4297,Z7453,(R u107 Z556 107)⟩,⟨Z1360,Z5280,Z1360,Z1360⟩,⟨Z2206,Z6070,Z2206,Z2206⟩,⟨(R u26 Z2950 26),Z6969,(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4696,Z7603,(R (R Z825 u72 72) u78 78)⟩,⟨Z1510,(R Z5448 u86 86),Z1510,Z1510⟩,⟨Z2329,(R Z6412 u92 92),Z2329,Z2329⟩,⟨Z3325,Z7098,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3641,Z7263,(R u65 Z125 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z5057 u78 78),Z7772,(R (R Z1091 u86 86) u87 87)⟩,⟨(R u107 Z1818 107),Z5695,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2645,Z6782,Z2645,Z2645⟩⟩,⟨⟨(R u8 Z356 8),(R Z4052 u78 78),(R Z7375 u16 16),(R u8 Z356 8)⟩,⟨(R u8 Z1218 8),(R Z5175 u78 78),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2049,(R (R Z5813 u63 63) u127 127),Z2049,Z2049⟩,⟨(R (R Z2835 u87 87) u127 127),Z6909,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z604,(R Z4380 u87 87),Z7486,Z604⟩,⟨(R Z1409 u92 92),(R (R Z5309 u63 63) u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2236 107),Z6160,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3035 107),Z6990,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R (R Z4913 u78 78) u102 102),Z7640,(R (R Z930 u86 86) u90 90)⟩,⟨Z1533,(R (R Z5484 u86 86) u102 102),Z1533,Z1533⟩,⟨Z2435,Z6464,Z2435,Z2435⟩,⟨Z3436,Z7140,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z182,Z3688,(R Z7303 u16 16),Z182⟩,⟨Z1109,(R (R (R Z5088 u78 78) u86 86) u87 87),Z7798,Z1109⟩,⟨Z1869,(R (R Z5737 u63 63) u127 127),Z1869,Z1869⟩,⟨Z2668,Z6812,Z2668,Z2668⟩⟩,⟨⟨Z429,(R (R Z4134 u78 78) u87 87),Z7407,Z429⟩,⟨Z1270,(R Z5212 u86 86),Z1270,Z1270⟩,⟨(R u8 Z2065 8),Z5847,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2852,(R Z6928 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u109 Z663 109),(R Z4524 u102 102),Z7535,(R u109 Z663 109)⟩,⟨(R u26 Z1428 26),Z5370,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u43 Z2252 43),(R (R Z6256 u16 16) u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7011,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z988 u87 87),Z4946,Z7663,(R Z988 u87 87)⟩,⟨(R Z1595 u63 63),(R Z5529 u87 87),(R Z1595 u63 63),(R Z1595 u63 63)⟩,⟨(R u113 Z2509 113),(R Z6554 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3496,(R Z7179 u16 16),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R Z7186 u16 16),(R u65 Z19 65)⟩,⟨Z993,(R Z4957 u86 86),Z7675,Z993⟩,⟨Z1610,(R Z5535 u87 87),Z1610,Z1610⟩,⟨(R u113 Z2515 113),Z6588,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z191,Z3713,(R Z7309 u16 16),Z191⟩,⟨Z1114,(R (R Z5099 u78 78) u86 86),Z7833,Z1114⟩,⟨Z1877,Z5743,Z1877,Z1877⟩,⟨Z2673,Z6823,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z449 65),(R Z4148 u78 78),Z7415,(R u65 Z449 65)⟩,⟨(R Z1302 u90 90),(R Z5219 u86 86),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2080,(R (R Z5859 u63 63) u127 127),Z2080,Z2080⟩,⟨(R u64 Z2857 64),Z6934,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4556,Z7569,(R Z693 u16 16)⟩,⟨Z1433,Z5378,Z1433,Z1433⟩,⟨(R u107 Z2273 107),Z6302,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3150 109),Z7018,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3569,(R Z7217 u92 92),(R u1 Z36 1)⟩,⟨Z1009,Z4999,Z7701,Z1009⟩,⟨Z1659,(R Z5569 u87 87),Z1659,Z1659⟩,⟨(R u49 Z2532 49),Z6725,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3773,(R (R Z7333 u16 16) u92 92),(R u8 Z249 8)⟩,⟨Z1160,(R Z5133 u78 78),Z1160,Z1160⟩,⟨(R Z1939 u102 102),Z5769,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2718 113),Z6853,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z512,Z4220,Z7436,Z512⟩,⟨(R u26 Z1320 26),Z5263,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6040 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2889,Z6956,Z2889,Z2889⟩⟩,⟨⟨Z767,(R Z4628 u102 102),(R Z7590 u92 92),Z767⟩,⟨Z1494,(R (R Z5411 u63 63) u127 127),Z1494,Z1494⟩,⟨(R u109 Z2315 109),Z6340,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3282 64),(R Z7065 u16 16),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,Z7242,(R u65 Z70 65)⟩,⟨(R Z1041 u92 92),(R Z5031 u102 102),(R Z7744 u92 92),(R Z1041 u92 92)⟩,⟨Z1771,Z5667,Z1771,Z1771⟩,⟨(R u113 Z2602 113),(R Z6766 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z309 8),Z3830,(R (R Z7355 u16 16) u92 92),(R u8 Z309 8)⟩,⟨Z1206,(R Z5154 u78 78),Z1206,Z1206⟩,⟨Z2021,(R Z5792 u102 102),Z2021,Z2021⟩,⟨Z2787,Z6892,Z2787,Z2787⟩⟩,⟨⟨Z579,(R Z4322 u86 86),Z7458,Z579⟩,⟨Z1381,Z5292,Z1381,Z1381⟩,⟨(R u43 Z2223 43),Z6086,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 Z2983 126),Z6975,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4717 u63 63) u127 127),Z7619,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1517,(R Z5459 u86 86),Z1517,Z1517⟩,⟨(R u45 Z2336 45),Z6428,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3357,Z7109,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3656,Z7287,Z141⟩,⟨Z1098,(R Z5068 u78 78),Z7778,Z1098⟩,⟨Z1837,Z5708,Z1837,Z1837⟩,⟨Z2653,Z6794,Z2653,Z2653⟩⟩,⟨⟨(R u8 Z365 8),Z4080,(R Z7384 u16 16),(R u8 Z365 8)⟩,⟨Z1245,(R (R (R Z5182 u63 63) u78 78) u127 127),Z1245,Z1245⟩,⟨Z2054,(R (R (R Z5822 u63 63) u102 102) u127 127),Z2054,Z2054⟩,⟨Z2841,(R Z6917 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R Z616 u92 92),(R (R (R Z4420 u63 63) u87 87) u127 127),Z7503,(R Z616 u92 92)⟩,⟨(R u26 Z1416 26),(R Z5331 u87 87),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2241 107),Z6182,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3063 64),(R Z6996 u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z941,(R (R (R Z4920 u63 63) u78 78) u127 127),(R Z7647 u92 92),Z941⟩,⟨Z1573,(R Z5494 u86 86),Z1573,Z1573⟩,⟨(R Z2484 u128 128),Z6488,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3455,Z7152,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3522,(R Z7192 u92 92),(R u65 Z23 65)⟩,⟨Z997,(R Z4963 u86 86),Z7680,Z997⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R Z5543 u87 87) u102 102),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2519 113),Z6660,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3735,(R Z7316 u16 16),(R u1 Z200 1)⟩,⟨Z1121,(R (R Z5105 u78 78) u87 87),Z7844,Z1121⟩,⟨Z1883,(R (R Z5751 u63 63) u127 127),Z1883,Z1883⟩,⟨Z2677,Z6830,Z2677,Z2677⟩⟩,⟨⟨(R u26 Z471 26),(R Z4166 u78 78),Z7420,(R u26 Z471 26)⟩,⟨(R u26 Z1308 26),(R (R Z5227 u87 87) u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2096 u102 102),(R (R Z5870 u63 63) u127 127),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2867,Z6938,Z2867,Z2867⟩⟩,⟨⟨(R Z697 u16 16),Z4572,Z7573,(R Z697 u16 16)⟩,⟨Z1468,Z5385,Z1468,Z1468⟩,⟨(R u107 Z2277 107),(R Z6310 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 Z3193 126),Z7025,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,Z7225,(R u1 Z41 1)⟩,⟨Z1021,Z5006,Z7708,Z1021⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5574 u87 87),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2552 113),Z6735,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3797,(R Z7339 u16 16),(R u8 Z263 8)⟩,⟨Z1164,(R Z5139 u78 78),Z1164,Z1164⟩,⟨Z1959,Z5774,Z1959,Z1959⟩,⟨(R u113 Z2726 113),Z6860,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4236,Z7442,(R u43 Z522 43)⟩,⟨(R u26 Z1324 26),Z5268,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2177,Z6052,Z2177,Z2177⟩,⟨Z2893,Z6962,Z2893,Z2893⟩⟩,⟨⟨Z775,Z4656,(R Z7595 u92 92),Z775⟩,⟨Z1500,(R (R Z5420 u86 86) u87 87),Z1500,Z1500⟩,⟨(R u109 Z2322 109),Z6356,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R (R Z3288 u62 62) u63 63) 64),Z7073,(R u64 (R (R Z3288 u62 62) u63 63) 64),(R u64 (R (R Z3288 u62 62) u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,(R Z7249 u92 92),(R u1 Z89 1)⟩,⟨Z1046,(R (R Z5041 u63 63) u127 127),(R Z7757 u92 92),Z1046⟩,⟨(R Z1780 u102 102),(R (R Z5679 u63 63) u127 127),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2612 113),(R Z6772 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3866,(R (R Z7360 u16 16) u92 92),(R (R Z347 u72 72) u87 87)⟩,⟨(R u8 Z1211 8),(R (R (R Z5164 u63 63) u78 78) u127 127),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2035,Z5797,Z2035,Z2035⟩,⟨Z2810,(R Z6901 u16 16),Z2810,Z2810⟩⟩,⟨⟨Z589,(R Z4346 u86 86),Z7475,Z589⟩,⟨Z1398,(R (R Z5297 u63 63) u127 127),Z1398,Z1398⟩,⟨(R u107 Z2228 107),Z6112,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2996 u90 90),Z6979,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4726 u63 63) u127 127),Z7630,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1521,(R (R Z5473 u86 86) u102 102),Z1521,Z1521⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6442,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3394,(R Z7129 u92 92),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3674,(R Z7295 u16 16),(R u8 Z160 8)⟩,⟨Z1102,(R Z5076 u78 78),Z7784,Z1102⟩,⟨Z1856,Z5719,Z1856,Z1856⟩,⟨Z2661,Z6800,Z2661,Z2661⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4100,(R Z7392 u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R (R Z5191 u63 63) u78 78) u127 127),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u8 Z2058 8),(R Z5832 u102 102),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u64 Z2845 64),(R Z6921 u16 16),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u45 Z625 45),Z4492,(R Z7522 u92 92),(R u45 Z625 45)⟩,⟨Z1421,(R Z5337 u87 87),Z1421,Z1421⟩,⟨(R u43 Z2245 43),Z6198,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3080,Z7001,Z3080,Z3080⟩⟩,⟨⟨Z970,Z4931,Z7652,Z970⟩,⟨Z1578,(R (R (R Z5502 u63 63) u86 86) u127 127),Z1578,Z1578⟩,⟨(R u49 Z2491 49),Z6518,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3462,Z7165,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3539,Z7198,(R u65 Z27 65)⟩,⟨Z1001,(R Z4970 u87 87),(R Z7688 u92 92),Z1001⟩,⟨Z1630,(R Z5556 u87 87),Z1630,Z1630⟩,⟨(R u49 Z2523 49),Z6714,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3759,(R Z7321 u16 16),(R u65 Z226 65)⟩,⟨Z1152,(R (R Z5109 u78 78) u87 87),Z1152,Z1152⟩,⟨Z1887,Z5757,Z1887,Z1887⟩,⟨Z2681,(R Z6843 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z489,(R (R (R Z4186 u63 63) u78 78) u127 127),Z7425,Z489⟩,⟨(R u26 Z1312 26),(R (R (R Z5234 u63 63) u87 87) u127 127),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2100 u72 72),Z5978,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2873,Z6942,Z2873,Z2873⟩⟩,⟨⟨(R Z748 u16 16),(R Z4592 u102 102),(R Z7578 u92 92),(R Z748 u16 16)⟩,⟨Z1473,(R Z5394 u102 102),Z1473,Z1473⟩,⟨(R u45 Z2301 45),Z6318,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u126 Z3204 126),Z7032,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3585,Z7230,(R u65 Z62 65)⟩,⟨Z1028,Z5015,Z7727,Z1028⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5580 u63 63) u87 87) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2556 113),Z6742,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3811,(R Z7344 u16 16),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1168,(R Z5145 u78 78),Z1168,Z1168⟩,⟨Z1966,Z5779,Z1966,Z1966⟩,⟨(R Z2755 u62 62),Z6871,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u107 Z548 107),Z4276,(R Z7448 u92 92),(R u107 Z548 107)⟩,⟨(R u26 Z1328 26),(R (R Z5276 u63 63) u127 127),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2203,(R Z6064 u92 92),Z2203,Z2203⟩,⟨(R u113 Z2937 113),Z6966,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z813,(R (R Z4689 u63 63) u127 127),Z7600,Z813⟩,⟨Z1506,(R (R Z5426 u86 86) u87 87),Z1506,Z1506⟩,⟨(R u109 Z2326 109),Z6406,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3318,Z7087,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3633,Z7257,(R u65 Z116 65)⟩,⟨Z1088,(R (R Z5050 u63 63) u127 127),(R Z7764 u92 92),Z1088⟩,⟨(R u43 Z1789 43),Z5690,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),Z6779,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3887,(R Z7367 u16 16),(R (R Z351 u72 72) u87 87)⟩,⟨(R u8 Z1215 8),(R (R Z5168 u78 78) u102 102),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2046,Z5807,Z2046,Z2046⟩,⟨Z2816,Z6906,Z2816,Z2816⟩⟩,⟨⟨Z593,(R Z4374 u87 87),Z7481,Z593⟩,⟨Z1404,Z5304,Z1404,Z1404⟩,⟨(R u107 Z2233 107),Z6140,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3015 43),Z6984,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4909 u78 78),Z7637,(R u26 Z894 26)⟩,⟨Z1527,(R (R (R Z5480 u63 63) u86 86) u127 127),Z1527,Z1527⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6456 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3432,Z7137,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z176,Z3680,(R Z7299 u16 16),Z176⟩,⟨Z1106,(R Z5083 u78 78),Z7791,Z1106⟩,⟨Z1863,(R (R (R Z5731 u63 63) u102 102) u127 127),Z1863,Z1863⟩,⟨Z2665,(R Z6808 u92 92),Z2665,Z2665⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4124 u78 78),(R Z7401 u92 92),(R (R u8 Z379 8) u16 16)⟩,⟨(R u26 Z1257 26),Z5204,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R u8 Z2062 8),(R (R Z5842 u63 63) u127 127),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u64 Z2849 64),(R Z6925 u16 16),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4512 u63 63) u127 127),Z7532,(R u109 Z657 109)⟩,⟨(R u26 Z1425 26),Z5358,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2249 43),(R Z6236 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7005,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z984 u87 87),Z4942,Z7656,(R Z984 u87 87)⟩,⟨Z1586,(R Z5522 u87 87),Z1586,Z1586⟩,⟨(R u113 Z2506 113),(R Z6536 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3467,(R Z7176 u16 16),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3555,(R Z7205 u92 92),(R u65 Z31 65)⟩,⟨Z1005,(R Z4976 u87 87),(R Z7693 u92 92),Z1005⟩,⟨(R u64 Z1643 64),(R (R Z5563 u87 87) u102 102),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2527 49),Z6719,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3763,(R Z7327 u16 16),(R u65 Z233 65)⟩,⟨Z1156,(R (R (R (R Z5114 u63 63) u78 78) u87 87) u127 127),Z1156,Z1156⟩,⟨(R u45 Z1892 45),(R Z5763 u102 102),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2708 113),Z6849,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4206,Z7430,(R (R Z508 u78 78) u90 90)⟩,⟨(R u26 Z1316 26),Z5255,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6032,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2882,(R Z6949 u92 92),Z2882,Z2882⟩⟩,⟨⟨Z753,Z4608,Z7584,Z753⟩,⟨Z1489,Z5405,Z1489,Z1489⟩,⟨(R u45 Z2311 45),Z6330,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R u126 Z3208 126) u128 128),(R Z7055 u16 16),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3608,Z7236,(R u65 Z66 65)⟩,⟨(R Z1037 u92 92),(R (R Z5020 u63 63) u127 127),(R Z7736 u92 92),(R Z1037 u92 92)⟩,⟨Z1742,Z5653,Z1742,Z1742⟩,⟨Z2575,Z6755,Z2575,Z2575⟩⟩,⟨⟨Z300,Z3821,(R Z7349 u16 16),Z300⟩,⟨Z1202,(R Z5150 u78 78),Z1202,Z1202⟩,⟨Z2006,(R (R Z5785 u63 63) u127 127),Z2006,Z2006⟩,⟨(R Z2760 u62 62),Z6886,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u107 Z557 107),Z4299,Z7454,(R u107 Z557 107)⟩,⟨Z1361,Z5281,Z1361,Z1361⟩,⟨(R u43 Z2212 43),Z6072,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u26 Z2962 26),Z6971,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z826 u78 78),Z4700,Z7607,(R Z826 u78 78)⟩,⟨Z1513,(R (R (R Z5453 u63 63) u86 86) u127 127),Z1513,Z1513⟩,⟨(R u45 Z2330 45),Z6414,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3327,Z7101,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,Z7268,(R u65 Z126 65)⟩,⟨(R Z1093 u86 86),(R (R Z5059 u78 78) u87 87),Z7773,(R Z1093 u86 86)⟩,⟨(R u107 Z1819 107),(R (R Z5697 u63 63) u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2648,Z6784,Z2648,Z2648⟩⟩,⟨⟨(R u8 Z357 8),Z4056,(R Z7377 u16 16),(R u8 Z357 8)⟩,⟨Z1219,(R (R (R Z5177 u63 63) u78 78) u127 127),Z1219,Z1219⟩,⟨Z2050,(R (R Z5815 u63 63) u127 127),Z2050,Z2050⟩,⟨(R (R Z2837 u87 87) u127 127),Z6910,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z609,(R (R Z4392 u87 87) u102 102),Z7489,Z609⟩,⟨(R Z1410 u92 92),(R (R Z5311 u63 63) u127 127),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2237 107),(R Z6170 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3041 107),(R Z6992 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z4914 u78 78),Z7641,(R (R Z931 u86 86) u90 90)⟩,⟨(R u26 Z1536 26),(R (R Z5485 u86 86) u102 102),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R Z2457 u16 16),Z6472,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3439,Z7141,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z187,Z3707,(R Z7304 u16 16),Z187⟩,⟨Z1110,(R (R Z5091 u78 78) u86 86),Z7803,Z1110⟩,⟨Z1873,Z5738,Z1873,Z1873⟩,⟨Z2669,Z6815,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4136 u78 78) u87 87),Z7411,(R u65 Z434 65)⟩,⟨Z1280,(R Z5213 u86 86),Z1280,Z1280⟩,⟨Z2066,(R (R Z5849 u63 63) u127 127),Z2066,Z2066⟩,⟨Z2853,(R Z6929 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u109 Z664 109),Z4532,Z7536,(R u109 Z664 109)⟩,⟨(R u26 Z1429 26),(R (R Z5372 u63 63) u127 127),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 Z2269 107),(R Z6270 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3105,Z7012,Z3105,Z3105⟩⟩,⟨⟨Z989,Z4948,Z7665,Z989⟩,⟨(R Z1598 u63 63),(R (R (R Z5531 u63 63) u87 87) u127 127),(R Z1598 u63 63),(R Z1598 u63 63)⟩,⟨(R u113 Z2510 113),(R Z6556 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3498,(R Z7180 u16 16),Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38599 ok38599)
