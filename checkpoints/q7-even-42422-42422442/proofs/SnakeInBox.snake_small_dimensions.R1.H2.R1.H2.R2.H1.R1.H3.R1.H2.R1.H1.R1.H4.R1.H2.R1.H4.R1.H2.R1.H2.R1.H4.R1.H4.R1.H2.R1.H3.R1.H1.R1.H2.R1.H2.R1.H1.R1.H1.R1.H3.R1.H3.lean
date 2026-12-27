import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s26461 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 57349) (lf 57349)) (node (lf 7046766601) (lf 9371720695450234617886) (lf 7046766601) (lf 7046766601)) (node (lf 1153027620231151792) (lf 14966620196) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258181) (lf 9002776810074652622884) (lf 7047258181) (lf 7047258181))) (node (node (lf 110511187370119) (lf 10939990040) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026184060971) (lf 927833887450169384) (lf 61026184060971) (lf 61026184060971)) (node (lf 1053955576127045770) (lf 6494019600652427411464) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507057873069) (lf 8707718980185845383210) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 114908697059465) (lf 6346391609265000529936) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094058533) (lf 13825065006) (lf 4094058533) (lf 4094058533)) (node (lf 1080987069898621072) (lf 9003074035555431710734) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16577896691) (lf 1153052359107919932) (lf 16577896691) (lf 16577896691))) (node (node (lf 1810621) (lf 86871619387416) (lf 1810621) (lf 1810621)) (node (lf 138001260109995) (lf 1008911877701107776) (lf 138001260109995) (lf 138001260109995)) (node (lf 778267) (lf 104465013653546) (lf 778267) (lf 778267)) (lf 3252619))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 1044931881915941000) (lf 864777997927317534) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 125907571875973) (lf 1004393987374891044) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449944167) (lf 7231970443788607258660) (lf 7449944167) (lf 7449944167))) (node (node (lf 1138699) (lf 1080958479508570156) (lf 1138699) (lf 1138699)) (node (lf 35737416622125) (lf 94566053429292) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912858300615) (lf 1153024867827154952) (lf 114912858300615) (lf 114912858300615)) (node (lf 110620845065368920025317422) (lf 8560136023695180660784) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295408787) (lf 8855211853688846254096) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 102266795671606) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 6493992585651732906004) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147447) (lf 1153051260133146692) (lf 8121147447) (lf 8121147447))) (node (node (lf 319523) (lf 83570937151512) (lf 319523) (lf 319523)) (node (lf 105565801365676) (lf 123158724870216) (lf 105565801365676) (lf 105565801365676)) (node (lf 1663131) (lf 134152230699056) (lf 1663131) (lf 1663131)) (lf 3522841))) (node (node (node (lf 13221666949) (lf 3342701) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 1080950780041494558) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 1099005866588143720) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 8781713118765142343716) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 94567664795780) (lf 13087719478) (lf 94567664795780) (lf 94567664795780)) (node (lf 91880723694654925561987088) (lf 9371873825534146887724) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 44535523155985) (lf 96766553096206) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856913457) (lf 8781713125362212110384) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671546503) (lf 8265042144118633463824) (lf 10671546503) (lf 10671546503)) (node (lf 450585) (lf 139650191573046) (lf 450585) (lf 450585)) (node (lf 1777815) (lf 9002857866071852417044) (lf 1777815) (lf 1777815)) (node (lf 17114816747) (lf 1153052362329145452) (lf 17114816747) (lf 17114816747))) (node (node (lf 88858040197222780681601030) (lf 900803496411463704) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705567) (lf 954876378753957966) (lf 69823216705567) (lf 69823216705567)) (node (lf 2089183) (lf 114361960628286) (lf 2089183) (lf 2089183)) (lf 3162411))) (node (node (node (lf 7305658333200028598407) (lf 3359103) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 819747499211669544) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 114358336749576) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 7010555475006696325162) (lf 7449960491) (lf 7449960491))) (node (node (lf 927820697673220230) (lf 1144030866671910996) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1080969475564863632) (lf 1144016568389681198) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 101553901350691461298487368) (lf 6936741461720796839950) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 141303419363505) (lf 9002866895261339729980) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3959676955) (lf 123154966773776) (lf 3959676955) (lf 3959676955)) (node (lf 34638710399019) (lf 900825486644019264) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510288969) (lf 129753378816036) (lf 6510288969) (lf 6510288969)) (lf 140204578824383)) (node (node (lf 57727112241189) (lf 1080947481506611224) (lf 57727112241189) (lf 57727112241189)) (node (lf 864796144299327646) (lf 131956428636256) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1925349) (lf 17181769832) (lf 1925349) (lf 1925349)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 1106053) (lf 1106053)) (node (lf 97318121824393) (lf 86869472034846) (lf 97318121824393) (lf 97318121824393)) (node (lf 140750441906352) (lf 14966718512) (lf 140750441906352) (lf 140750441906352)) (node (lf 6778560549) (lf 7010555471708161441828) (lf 6778560549) (lf 6778560549))) (node (node (lf 92919001325701) (lf 92369915854888) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026184060943) (lf 11274911784) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947140) (lf 8560054936911655288840) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080994218402152620) (lf 8707800044979138199594) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14027202705) (lf 756683905322778640) (lf 14027202705) (lf 14027202705)) (node (lf 7852154917) (lf 14227767342) (lf 7852154917) (lf 7852154917)) (node (lf 1745107) (lf 91269397528596) (lf 1745107) (lf 1745107)) (node (lf 16577880243) (lf 8560226103384309628990) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960982613777399830) (lf 7084306412609045069848) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227824150619963546) (lf 1144019866925072448) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007643) (lf 129753781469226) (lf 1007643) (lf 1007643)) (lf 3227913))) (node (node (node (lf 2483101701) (lf 3473761) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 900806794946347038) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8412670170696942895236) (lf 1099000915631702052) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577798375) (lf 8781496945983028166692) (lf 16577798375) (lf 16577798375))) (node (node (lf 1400971) (lf 1144008874291871788) (lf 1400971) (lf 1400971)) (node (lf 62126769446959) (lf 837764093791649836) (lf 62126769446959) (lf 62126769446959)) (node (lf 131405666967695) (lf 8707745983091911983112) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773485263) (lf 1153024870511509552) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 954846693886673028) (lf 79172890640400) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307680295) (lf 105565330604086) (lf 34638307680295) (lf 34638307680295)) (node (lf 729159) (lf 9002749779680795328532) (lf 729159) (lf 729159)) (node (lf 17114783987) (lf 9003056057440805912656) (lf 17114783987) (lf 17114783987))) (node (node (lf 1400995) (lf 819738703118647320) (lf 1400995) (lf 1400995)) (node (lf 35738356244511) (lf 139651399532616) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321749) (lf 114361155321906) (lf 6510321749) (lf 6510321749)) (lf 3490079))) (node (node (node (lf 2617319431) (lf 3375473) (lf 2617319431) (lf 2617319431)) (node (lf 33538124898341) (lf 94569274638376) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135754527527676485877828) (lf 78074452492296) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388489) (lf 6936741474914936373286) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 43433863553039) (lf 105564055633984) (lf 43433863553039) (lf 43433863553039)) (node (lf 106114751766697) (lf 131952938975276) (lf 106114751766697) (lf 106114751766697)) (node (lf 53331750412305) (lf 114358739402766) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722499121) (lf 1153052358302613552) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1253401) (lf 9371846788543219826704) (lf 1253401) (lf 1253401)) (node (lf 3691323417) (lf 900822188109135930) (lf 3691323417) (lf 3691323417)) (node (lf 1827015) (lf 9003056024455457079316) (lf 1827015) (lf 1827015)) (lf 1144052310303654074)) (node (node (lf 100616656707719) (lf 1008889885857775640) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823216607263) (lf 1008919574282502222) (lf 69823216607263) (lf 69823216607263)) (node (lf 12986944728738600517712) (lf 127556503011396) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309867))) (node (node (node (lf 40134926016521) (lf 3473791) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686309) (lf 7379562412976084877352) (lf 11879686309) (lf 11879686309)) (node (lf 8560262142083443769540) (lf 17180983304) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726059) (lf 9002803834970951778346) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187857) (lf 1144037463741677664) (lf 1187857) (lf 1187857)) (node (lf 102816619585683) (lf 105561169854510) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858284177) (lf 8781442890692871716878) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507057856689) (lf 9002893916859104002108) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269899) (lf 1143993478646005776) (lf 1269899) (lf 1269899)) (node (lf 34638576115755) (lf 1008911876090331200) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973286937) (lf 93469628776486) (lf 5973286937) (lf 5973286937)) (lf 9445881518900173848766)) (node (node (lf 2751782921) (lf 139648178307096) (lf 2751782921) (lf 2751782921)) (node (lf 1144019321196298398) (lf 16107110512) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1925351) (lf 134156391448686) (lf 1925351) (lf 1925351)) (lf 3293509)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 128104984289445) (lf 7084369466302363254814) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630403) (lf 15571083368) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 9002803831672416895012) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261177481) (lf 1080956280485314600) (lf 110512261177481) (lf 110512261177481)) (node (lf 34637770743823) (lf 8265096200508301541416) (lf 34637770743823) (lf 34637770743823)) (node (lf 12249124504285802504260) (lf 7674638242969750470664) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1957999) (lf 9003074050948594499626) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 8264898028930557345808) (lf 10134659219) (lf 10134659219)) (node (lf 958525) (lf 1144037459110920238) (lf 958525) (lf 958525)) (node (lf 1744981) (lf 103364025614356) (lf 1744981) (lf 1744981)) (node (lf 8121131093) (lf 9003083069142965534782) (lf 8121131093) (lf 8121131093))) (node (node (lf 105014032031887) (lf 756688308335345688) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222026797) (lf 1080973869248512072) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810635) (lf 97868346441776) (lf 1810635) (lf 1810635)) (lf 3375377))) (node (node (node (lf 1122437) (lf 3162467) (lf 1122437) (lf 1122437)) (node (lf 90068884532267569981440010) (lf 10603823134) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 98531217785703672605851654) (lf 1044957720908464176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 9002866882067200196644) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476885643) (lf 13086851118) (lf 11476885643) (lf 11476885643)) (node (lf 62125695672361) (lf 109962706092076) (lf 62125695672361) (lf 62125695672361)) (node (lf 8191291231262545068174) (lf 1153035862943596552) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144046262788374734) (lf 8560226095687728234544) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 3691192343) (lf 102264245534736) (lf 3691192343) (lf 3691192343)) (node (lf 135802505322663) (lf 113261912113206) (lf 135802505322663) (lf 135802505322663)) (node (lf 974919) (lf 6936768486617095995412) (lf 974919) (lf 974919)) (node (lf 16577781943) (lf 1153051260938453072) (lf 16577781943) (lf 16577781943))) (node (node (lf 95119098552453) (lf 9371783742546483036184) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738356146207) (lf 14227767372) (lf 35738356146207) (lf 35738356146207)) (node (lf 1843421) (lf 104466221613116) (lf 1843421) (lf 1843421)) (lf 3227941))) (node (node (node (lf 10134560903) (lf 3539313) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416805) (lf 927833887449923624) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614661) (lf 81372987424776) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110461640) (lf 6936777503711955402790) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 113809185431691) (lf 13423370312) (lf 113809185431691) (lf 113809185431691)) (node (lf 132503030833297) (lf 139649520484396) (lf 132503030833297) (lf 132503030833297)) (node (lf 44535388905489) (lf 134149948997646) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577312604388730732592) (lf 9002857882564526833714) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10330573011789929414664) (lf 79172890886160) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 991297) (lf 116560715481146) (lf 991297) (lf 991297)) (node (lf 1630359) (lf 93469494558756) (lf 1630359) (lf 1630359)) (lf 14093884496544365527102)) (node (node (lf 1035927981128999074) (lf 1143997876692156440) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 140200686117051) (lf 139651802185806) (lf 140200686117051) (lf 140200686117051)) (node (lf 9445746397716005191888) (lf 127557308317776) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3211569))) (node (node (node (lf 79791760605864921497911300) (lf 774708755769425936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15906250925) (lf 8855301938875533361192) (lf 15906250925) (lf 15906250925)) (node (lf 8560262142083443769480) (lf 6936714436824497684488) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846250155) (lf 7010609518202224869418) (lf 16846250155) (lf 16846250155))) (node (node (lf 44533509398537) (lf 1597560) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089973376620322978) (lf 927851479636181038) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132506252353737) (lf 7674692289463813898254) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419314385) (lf 8781587031169715273788) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12550660251) (lf 6715326495137909162008) (lf 12550660251) (lf 12550660251)) (node (lf 105016045559979) (lf 8265069192104676802624) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564368537) (lf 127554489745446) (lf 14564368537) (lf 14564368537)) (lf 141304358772929)) (node (node (lf 26940786647049) (lf 8264898036627138740254) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362592305) (lf 1004399483054063624) (lf 4362592305) (lf 4362592305)) (node (lf 1990891) (lf 6936723459416915230756) (lf 1990891) (lf 1990891)) (lf 3408201)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (node (lf 1044931881915957412) (lf 9371783745845017919518) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 97926681079912863791333380) (lf 16376291444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 8781451909986754379812) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454313395251101828) (lf 11275624488) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61027123585063) (lf 131952670539816) (lf 61027123585063) (lf 61027123585063)) (node (lf 100948774286038799349235726) (lf 7674692286165279014920) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856700463) (lf 9002812845468741419056) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1220629) (lf 9371702673355143708688) (lf 1220629) (lf 1220629)) (node (lf 4093943829) (lf 139646433427502) (lf 4093943829) (lf 4093943829)) (node (lf 102762089264516544363790356) (lf 129752305074196) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134706416615636) (lf 1153035866970128452) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 999903581552459918) (lf 864774695634190360) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115557187757) (lf 8265096218100487585864) (lf 106115557187757) (lf 106115557187757)) (node (lf 1728715) (lf 114361021104176) (lf 1728715) (lf 1728715)) (lf 3522833))) (node (node (node (lf 1220741) (lf 3342697) (lf 1220741) (lf 1220741)) (node (lf 1053944578930204834) (lf 9371873817837565493278) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15503843527) (lf 140751649865788) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642313) (lf 8707800041680603316260) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1417355) (lf 139651063988270) (lf 1417355) (lf 1417355)) (node (lf 35737416572945) (lf 1144008871808434220) (lf 35737416572945) (lf 35737416572945)) (node (lf 1712209) (lf 1153051256106614792) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 8707908134668730171440) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10268893319) (lf 864770301345923088) (lf 10268893319) (lf 10268893319)) (node (lf 1107986125593821334) (lf 123157516910646) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777875) (lf 6936777493816350752788) (lf 1777875) (lf 1777875)) (node (lf 13872496543863466164312) (lf 1153051262549065832) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8412490009117514285188) (lf 864774699392434200) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 34638576148511) (lf 16107044940) (lf 34638576148511) (lf 34638576148511)) (node (lf 1040479) (lf 129754989428796) (lf 1040479) (lf 1040479)) (lf 3162407))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 11879686315) (lf 92367030173736) (lf 11879686315) (lf 11879686315)) (node (lf 128107132035269) (lf 96766150443016) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992018976014504) (lf 8781496947082539794470) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 113810124955787) (lf 13825761358) (lf 113810124955787) (lf 113810124955787)) (node (lf 132504104607889) (lf 12214255662) (lf 132504104607889) (lf 132504104607889)) (node (lf 62128917192777) (lf 8707601871202370748430) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107185) (lf 9003056040948131495986) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118757524684948) (lf 927820696129224720) (lf 118757524684948) (lf 118757524684948)) (node (lf 8120705065) (lf 131953878499386) (lf 8120705065) (lf 8120705065)) (node (lf 6510288981) (lf 104464611000356) (lf 6510288981) (lf 6510288981)) (lf 141304358985919)) (node (node (lf 1384489) (lf 954846691940007960) (lf 1384489) (lf 1384489)) (node (lf 105015911309471) (lf 9372026969911710318676) (lf 105015911309471) (lf 105015911309471)) (node (lf 1153045214564909264) (lf 17181573200) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3350935))) (node (node (node (lf 84122371432583) (lf 79172890550288) (lf 84122371432583) (lf 84122371432583)) (node (lf 8707709976289488486564) (lf 8265042157312772997160) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7181279307) (lf 1153011673687425032) (lf 7181279307) (lf 7181279307)) (node (lf 62129722662989) (lf 8707709972986590625834) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1225023082331250696) (lf 7084234350616960499728) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 499763) (lf 8053686318) (lf 499763) (lf 499763)) (node (lf 1080987069898670280) (lf 1153024868229808142) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9445818464107210014896) (lf 1153049060572987452) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12684845205) (lf 7600770210677578252312) (lf 12684845205) (lf 12684845205)) (node (lf 105015911276715) (lf 9371873836529263165504) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008925627771322520) (lf 17181229094) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 141304291655872)) (node (node (lf 57727112224777) (lf 7600833264370896437278) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197744829) (lf 1099000914557960212) (lf 141300197744829) (lf 141300197744829)) (node (lf 1990819) (lf 6936741473815424745508) (lf 1990819) (lf 1990819)) (lf 3391821))))) (node (node (node (node (node (lf 90117) (lf 3408207) (lf 90117) (lf 90117)) (node (lf 97318121824421) (lf 819741997224280094) (lf 97318121824421) (lf 97318121824421)) (node (lf 140750441922748) (lf 14161362986) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047258149) (lf 1153014974101405732) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261111943) (lf 13087473688) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941189316623) (lf 1008898681950797864) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551710789) (lf 6936741458422261956616) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823917) (lf 9002866885365735079978) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 114910844559503) (lf 7084261372214724771856) (lf 114910844559503) (lf 114910844559503)) (node (lf 4094058517) (lf 1144027563506122798) (lf 4094058517) (lf 4094058517)) (node (lf 696403) (lf 1153051256509267982) (lf 696403) (lf 696403)) (node (lf 16846332147) (lf 7674728344649111994430) (lf 16846332147) (lf 16846332147))) (node (node (lf 120958896783508) (lf 9371657641756916432920) (lf 120958896783508) (lf 120958896783508)) (node (lf 7010609527555859234970) (lf 123158187999296) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1007699) (lf 107763548586026) (lf 1007699) (lf 1007699)) (lf 3350935))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 105563719991326) (lf 1400875) (lf 1400875)) (node (lf 1026937276696404162) (lf 1004399484933111844) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274535) (lf 7674692301558441803812) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885804043) (lf 1080971124496269356) (lf 2885804043) (lf 2885804043)) (node (lf 62125695688749) (lf 11543101484) (lf 62125695688749) (lf 62125695688749)) (node (lf 131405666967755) (lf 7231979435594699227144) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192090831) (lf 8707709976285125509168) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10268876933) (lf 774698308798349328) (lf 10268876933) (lf 10268876933)) (node (lf 4228309043) (lf 864791189114060854) (lf 4228309043) (lf 4228309043)) (node (lf 8117540287063797563540) (lf 6567779561946705330196) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523800691) (lf 1153055658179723332) (lf 8523800691) (lf 8523800691))) (node (node (lf 352291) (lf 10200924184) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 131954818023496) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 17181311024) (lf 2056347) (lf 2056347)) (lf 3359007))) (node (node (node (lf 13221798021) (lf 3162479) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 131951999451166) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 1099008065611399276) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751456828358694338600) (lf 9003074047650059616292) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1171471) (lf 1008913531397734458) (lf 1171471) (lf 1171471)) (node (lf 91882494649641645491191848) (lf 116559775957036) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 62127843434569) (lf 103363622961166) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856716849) (lf 9003074054247129382960) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12282224791) (lf 8855337954478412857360) (lf 12282224791) (lf 12282224791)) (node (lf 991287) (lf 105565599039546) (lf 991287) (lf 991287)) (node (lf 1728711) (lf 8560145015501272629268) (lf 1728711) (lf 1728711)) (node (lf 17114816699) (lf 1153055660864077932) (lf 17114816699) (lf 17114816699))) (node (node (lf 88859811120685952419553314) (lf 109961363914776) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 34638307647519) (lf 116562057658446) (lf 34638307647519) (lf 34638307647519)) (node (lf 1826975) (lf 129755123646526) (lf 1826975) (lf 1826975)) (lf 3195179))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (node (lf 12684992683) (lf 100066832859176) (lf 12684992683) (lf 12684992683)) (node (lf 128107668971721) (lf 127552476479496) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040960235) (lf 7674638261661448142890) (lf 16040960235) (lf 16040960235))) (node (node (lf 927828394321764490) (lf 123158389522528) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1080969475564830864) (lf 105558217064494) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 101553901283135817486237712) (lf 8707628892800135020558) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507191877809) (lf 1153025970828460092) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3959644179) (lf 1080943083460100112) (lf 3959644179) (lf 3959644179)) (node (lf 33539064487979) (lf 109964048269376) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120967257) (lf 130852890460196) (lf 8120967257) (lf 8120967257)) (lf 140204310388927)) (node (node (lf 3288670247) (lf 131951596797976) (lf 3288670247) (lf 3288670247)) (node (lf 1144019871287689398) (lf 15033368672) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1990885) (lf 130857722298476) (lf 1990885) (lf 1990885)) (lf 3178821)))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 1138821) (lf 1138821)) (node (lf 128104984289447) (lf 10603577374) (lf 128104984289447) (lf 128104984289447)) (node (lf 565315) (lf 14161510460) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 7674638258362913259556) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370117) (lf 819747502097350696) (lf 110511187370117) (lf 110511187370117)) (node (lf 34637770743847) (lf 1144006672785178664) (lf 34637770743847) (lf 34637770743847)) (node (lf 12249052440094493458500) (lf 8707628889501600137224) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 131957302050988) (lf 1153035865225297962) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 114910844559497) (lf 7084306408210998558736) (lf 114910844559497) (lf 114910844559497)) (node (lf 7852154901) (lf 1144030862041055278) (lf 7852154901) (lf 7852154901)) (node (lf 1728707) (lf 93468420816916) (lf 1728707) (lf 1728707)) (node (lf 16846315699) (lf 1153035866567475262) (lf 16846315699) (lf 16846315699))) (node (node (lf 10551960982613777399822) (lf 7379454317788934766616) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224218816401005428890) (lf 139650862661696) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825608356753915930) (lf 130853293113386) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293449))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267570048622626) (lf 109961766567966) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1026937276495052932) (lf 140751649669156) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257863) (lf 9002857874867945439268) (lf 15638257863) (lf 15638257863))) (node (node (lf 1663115) (lf 1144021519279570988) (lf 1663115) (lf 1663115)) (node (lf 62125695688721) (lf 837764096744439852) (lf 62125695688721) (lf 62125695688721)) (node (lf 131405532717199) (lf 8560226073697495678984) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372026984762366017742) (lf 8707718983484380266544) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1237015) (lf 9664053264) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 7822320307239519846454) (lf 105015642841255) (lf 105015642841255)) (node (lf 974937) (lf 1153011674492731412) (lf 974937) (lf 974937)) (node (lf 16577880247) (lf 1153049061915164752) (lf 16577880247) (lf 16577880247))) (node (node (lf 1466531) (lf 100065759117336) (lf 1466531) (lf 1466531)) (node (lf 69823350956091) (lf 1008919572671742028) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321741) (lf 129754318340146) (lf 6510321741) (lf 6510321741)) (lf 3522847))) (node (node (node (lf 4764803079) (lf 3457393) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964965) (lf 864783491727212584) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135164195684672269221896) (lf 6936615357632695353352) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388457) (lf 6936768496512700645414) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 43433863667727) (lf 12886237248) (lf 43433863667727) (lf 43433863667727)) (node (lf 132503030833321) (lf 9372026947921477763116) (lf 132503030833321) (lf 132503030833321)) (node (lf 62127843434513) (lf 127552879132686) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129454063665) (lf 7010609522600271380530) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13745439023113) (lf 927820693310636048) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120623129) (lf 109963645616186) (lf 8120623129) (lf 8120623129)) (node (lf 2023647) (lf 9003074038853966594068) (lf 2023647) (lf 2023647)) (lf 2089087)) (node (node (lf 127004935774343) (lf 1080947480969445400) (lf 127004935774343) (lf 127004935774343)) (node (lf 96114251527134608856891438) (lf 131955220676686) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1585320401457348696) (lf 129755526299716) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326251))) (node (node (node (lf 40134926082057) (lf 3506559) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304007577765) (lf 864783492532666408) (lf 130304007577765) (lf 130304007577765)) (node (lf 7969930299079227113608) (lf 6125057697579801018376) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846282987) (lf 1153018273038991402) (lf 16846282987) (lf 16846282987))) (node (node (lf 26939175854089) (lf 16107724912) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213631667) (lf 12885426222) (lf 133603213631667) (lf 133603213631667)) (node (lf 132506252353743) (lf 1153018271159943182) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419347153) (lf 1153029269363392572) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1532059) (lf 139647641436176) (lf 1532059) (lf 1532059)) (node (lf 67623924949035) (lf 105561169952832) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901657) (lf 96768163708966) (lf 8120901657) (lf 8120901657)) (lf 9408965512754617893054)) (node (node (lf 7046766631) (lf 756691601904173086) (lf 7046766631) (lf 7046766631)) (node (lf 1581121) (lf 139654083887216) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 17181818990) (lf 1990887) (lf 1990887)) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 128104447385737) (lf 100066161770526) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663171) (lf 15839420524) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 1153018272636338212) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261243017) (lf 1080971124227833896) (lf 110512261243017) (lf 110512261243017)) (node (lf 61027123585067) (lf 116559507521576) (lf 61027123585067) (lf 61027123585067)) (node (lf 1695823) (lf 8560081958509419560968) (lf 1695823) (lf 1695823)) (node (lf 69826572574823) (lf 1153051258388316202) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013707411) (lf 8855193839290336739344) (lf 12013707411) (lf 12013707411)) (node (lf 303125) (lf 131949449314350) (lf 303125) (lf 303125)) (node (lf 48933972254741) (lf 107762072190996) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706416615636) (lf 8560226106682844512324) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 105014031999119) (lf 92369177608216) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094124077) (lf 13422395464) (lf 4094124077) (lf 4094124077)) (node (lf 2056413) (lf 103365904662576) (lf 2056413) (lf 2056413)) (lf 3408145))) (node (node (node (lf 10000343173) (lf 3178857) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431499) (lf 7822347315643144585246) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893181639) (lf 1098994319367241776) (lf 13893181639) (lf 13893181639)) (node (lf 15503777959) (lf 7674728330355460833316) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 131954482479150) (lf 13624500363) (lf 13624500363)) (node (lf 35737416605713) (lf 927836086473424940) (lf 35737416605713) (lf 35737416605713)) (node (lf 8781650092566125297806) (lf 8707908112678497615880) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144046262788341966) (lf 8707800048277673082928) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 3691241495) (lf 7379562399781945344016) (lf 3691241495) (lf 3691241495)) (node (lf 855784546461073558) (lf 116560447045686) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 581655) (lf 7010555462912068419604) (lf 581655) (lf 581655)) (node (lf 1144050111280365750) (lf 1153052360450097232) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 125905692598437) (lf 7379562404179991855128) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823350956079) (lf 1080987063388209228) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810645) (lf 107764756545596) (lf 1810645) (lf 1810645)) (lf 3260709))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 59927477755949) (lf 954855485616799784) (lf 59927477755949) (lf 59927477755949)) (node (lf 128107132035271) (lf 90169080578056) (lf 128107132035271) (lf 128107132035271)) (node (lf 1080992019110461608) (lf 7231970444888118886438) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 87420906365063) (lf 1144024269602144328) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751733905) (lf 837769590141796398) (lf 106114751733905) (lf 106114751733905)) (node (lf 62128917192781) (lf 17181032462) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192107241) (lf 1153024870645727282) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 84122774184073) (lf 9664299024) (lf 84122774184073) (lf 84122774184073)) (node (lf 335897) (lf 123157785346106) (lf 335897) (lf 335897)) (node (lf 2023575) (lf 96768029491236) (lf 2023575) (lf 2023575)) (lf 14093884494345342271550)) (node (node (lf 1035920284480454790) (lf 927825094175735832) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115691372703) (lf 1008922872817385556) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013431976714764496) (lf 129756331606096) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391803))) (node (node (node (lf 79791760605869319544422404) (lf 878296495001272336) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12684992677) (lf 864783495485456424) (lf 12684992677) (lf 12684992677)) (node (lf 8560262142083443753096) (lf 7231862342004387381256) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15772246187) (lf 7231970447087142141994) (lf 15772246187) (lf 15772246187))) (node (node (lf 1225023080250851336) (lf 17046986878) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1089971177395601554) (lf 109959216431150) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085524113) (lf 8560136005003482988558) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419314353) (lf 1153035866433257532) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12550627475) (lf 7084261376612771282968) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648939) (lf 8855365002464456196160) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272265) (lf 129753513033766) (lf 15101272265) (lf 15101272265)) (lf 141303419248833)) (node (node (lf 57727649128485) (lf 8855193846986918133790) (lf 57727649128485) (lf 57727649128485)) (node (lf 4362575921) (lf 950373879711924232) (lf 4362575921) (lf 4362575921)) (node (lf 1925315) (lf 8560036937906308562980) (lf 1925315) (lf 1925315)) (lf 3424585)))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 8560081976655523119240) (lf 864777994974527518) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 97926681115941660810297348) (lf 2097235) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 9002812838871671652388) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454317793297612932) (lf 13087604776) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026049777679) (lf 11275272232) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465358) (lf 8560136001704948105224) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438094895) (lf 7010609521500759752752) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46730922074131) (lf 774698303832293392) (lf 46730922074131) (lf 46730922074131)) (node (lf 7852236837) (lf 17046683694) (lf 7852236837) (lf 7852236837)) (node (lf 102762974726248130400632852) (lf 134150351650836) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706416615636) (lf 8707908145663846449220) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 999903581552427150) (lf 900803493190025240) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953559227) (lf 954873080219074632) (lf 12953559227) (lf 12953559227)) (node (lf 2056403) (lf 127555160834096) (lf 2056403) (lf 2056403)) (lf 3358995))) (node (node (node (lf 1351813) (lf 3178861) (lf 1351813) (lf 1351813)) (node (lf 1053936882281627786) (lf 954849990474891294) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893165191) (lf 140752455172156) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642281) (lf 8781695104366632828964) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1187973) (lf 837769597188259894) (lf 1187973) (lf 1187973)) (node (lf 62126769446953) (lf 8855364991469339918380) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535523156041) (lf 90169483231246) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946257) (lf 8781695110963702595632) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282175639) (lf 105562780467216) (lf 12282175639) (lf 12282175639)) (node (lf 1107989974220062870) (lf 131953610063926) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827033) (lf 8707664924895688933396) (lf 1827033) (lf 1827033)) (node (lf 2056315) (lf 9003083092232709718120) (lf 2056315) (lf 2056315))) (node (node (lf 1026913085091496068) (lf 105563317338136) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 69823216705591) (lf 983116) (lf 69823216705591) (lf 69823216705591)) (node (lf 778271) (lf 130854501072956) (lf 778271) (lf 778271)) (lf 3211559))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577771) (lf 11274666024) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455598217) (lf 103363220307976) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 1153024869840420902) (lf 1925227) (lf 1925227))) (node (node (lf 113810124955783) (lf 13826023502) (lf 113810124955783) (lf 113810124955783)) (node (lf 864788446778294416) (lf 864793387331960878) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 53331750363153) (lf 6936723447322287325198) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419363561) (lf 9003074055346641010738) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118757524684936) (lf 113259361976336) (lf 118757524684936) (lf 118757524684936)) (node (lf 8120705049) (lf 12483231802) (lf 8120705049) (lf 8120705049)) (node (lf 5973385289) (lf 107763145932836) (lf 5973385289) (lf 5973385289)) (lf 141304358953199)) (node (node (lf 26940786663461) (lf 116558433779736) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200551866551) (lf 14228062292) (lf 140200551866551) (lf 140200551866551)) (node (lf 876647) (lf 129757942218856) (lf 876647) (lf 876647)) (lf 3375425))) (node (node (node (lf 92918464454791) (lf 79172890812432) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941189349415) (lf 900812292504485928) (lf 26941189349415) (lf 26941189349415)) (node (lf 5167996939) (lf 6494001586253917896712) (lf 5167996939) (lf 5167996939)) (node (lf 62129722466349) (lf 8781496949281563050026) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956873) (lf 684626313297985552) (lf 9731956873) (lf 9731956873)) (node (lf 417829) (lf 622638) (lf 417829) (lf 417829)) (node (lf 1080978823360086160) (lf 1153035863346249742) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8892402629997261095088) (lf 8781713131959281877052) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1548443) (lf 8264852997332330070040) (lf 1548443) (lf 1548443)) (node (lf 138001528610995) (lf 954868682172563520) (lf 138001528610995) (lf 138001528610995)) (node (lf 761931) (lf 96768432144426) (lf 761931) (lf 761931)) (lf 1157564758318907584)) (node (node (lf 3288670217) (lf 8855211861385427648542) (lf 3288670217) (lf 3288670217)) (node (lf 141300197744817) (lf 11006533668) (lf 141300197744817) (lf 141300197744817)) (node (lf 8929278100447367282850) (lf 7674611236765148987428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440973))))) (node (node (node (node (node (lf 90119) (lf 3440975) (lf 90119) (lf 90119)) (node (lf 92919941079177) (lf 837756396002197534) (lf 92919941079177) (lf 92919941079177)) (node (lf 1153027620231151792) (lf 14966669354) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7315693637) (lf 6567833613938326896676) (lf 7315693637) (lf 7315693637))) (node (node (lf 84122371432581) (lf 10940039198) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026184060967) (lf 1080956277062467624) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162629) (lf 7231889363602151653384) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957302051044) (lf 7674728333653995716650) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 11879456905) (lf 711647914015047696) (lf 11879456905) (lf 11879456905)) (node (lf 7852236851) (lf 1080980466318344238) (lf 7852236851) (lf 7852236851)) (node (lf 942163) (lf 9003083042754686468110) (lf 942163) (lf 942163)) (node (lf 16443662515) (lf 8560172060188781084734) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302559) (lf 756688303369289752) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029098) (lf 131954281152576) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1007691) (lf 114360618450986) (lf 1007691) (lf 1007691)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 9371810767442782191646) (lf 32438747504683) (lf 32438747504683)) (node (lf 954873085387358340) (lf 1044957720103157796) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449927719) (lf 8560136017098110894116) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171595) (lf 11544059948) (lf 1171595) (lf 1171595)) (node (lf 35737416622121) (lf 6863008545114027376684) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912858300559) (lf 7674701293364533772296) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192058063) (lf 8781496952580097933360) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14295441557) (lf 94567664025616) (lf 14295441557) (lf 14295441557)) (node (lf 3691405351) (lf 7822284278442500816950) (lf 3691405351) (lf 3691405351)) (node (lf 9003002018649834406036) (lf 6936714443421567451156) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986896951) (lf 8707908152260916215888) (lf 7986896951) (lf 7986896951))) (node (node (lf 1351843) (lf 7084369463003828371480) (lf 1351843) (lf 1351843)) (node (lf 35738356244535) (lf 13422755912) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956932425629850) (lf 103366038880306) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440927))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (node (lf 33538393350187) (lf 10604183582) (lf 33538393350187) (lf 33538393350187)) (node (lf 57729259970569) (lf 140753327775852) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 1153051257985663012) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 25840603766799) (lf 12483584058) (lf 25840603766799) (lf 25840603766799)) (node (lf 91882494582086001678942224) (lf 123156845821996) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 44535523123217) (lf 104463134605326) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722695761) (lf 1153051258790969392) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282159239) (lf 900799098364952592) (lf 12282159239) (lf 12282159239)) (node (lf 4362526745) (lf 9371810782835944980538) (lf 4362526745) (lf 4362526745)) (node (lf 2023635) (lf 9002866873271107174420) (lf 2023635) (lf 2023635)) (node (lf 16846315707) (lf 1153055660998295662) (lf 16846315707) (lf 16846315707))) (node (node (lf 88859811084653856798556166) (lf 9371846792941266337816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216672815) (lf 9371900865823608832078) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843297) (lf 17181425726) (lf 1843297) (lf 1843297)) (lf 3244331))) (node (node (node (lf 22541666230281) (lf 3408255) (lf 22541666230281) (lf 22541666230281)) (node (lf 15906218155) (lf 7379535391378320605224) (lf 15906218155) (lf 15906218155)) (node (lf 119311039013001) (lf 129751499767816) (lf 119311039013001) (lf 119311039013001)) (node (lf 16846266603) (lf 8560081977201117233194) (lf 16846266603) (lf 16846266603))) (node (node (lf 927828394321764486) (lf 15033720928) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3959873587) (lf 927847081589604398) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573321) (lf 6936768483318561112078) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419347177) (lf 7674728343549600366652) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1302683) (lf 131951059927056) (lf 1302683) (lf 1302683)) (node (lf 33539064487963) (lf 9371846814931498893376) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510288921) (lf 134151425392676) (lf 6510288921) (lf 6510288921)) (lf 9445881521099734106334)) (node (node (lf 26940786663433) (lf 10201530392) (lf 26940786663433) (lf 26940786663433)) (node (lf 1144019871287689374) (lf 1144037459111116896) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1876163) (lf 134156257230956) (lf 1876163) (lf 1876163)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 1144001175226794014) (lf 128104447402121) (lf 128104447402121)) (node (lf 581699) (lf 14966816828) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 8560081973902582349860) (lf 16443580645) (lf 16443580645))) (node (node (lf 92919001391241) (lf 864783498371137576) (lf 92919001391241) (lf 92919001391241)) (node (lf 25841409253391) (lf 8265069178910537269288) (lf 25841409253391) (lf 25841409253391)) (node (lf 12249124497688531386436) (lf 6936768480020026228744) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 130307833233580) (lf 8707908131370195288106) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 936845489248256136) (lf 7379454313390888255504) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 499749) (lf 123153356161070) (lf 499749) (lf 499749)) (node (lf 1990867) (lf 96766955749396) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 9003056047545201262654) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960982613777367054) (lf 756688305382555672) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1548349) (lf 927851479636213832) (lf 1548349) (lf 1548349)) (node (lf 1827037) (lf 134151828045866) (lf 1827037) (lf 1827037)) (lf 3326217))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 927828389892030494) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630279) (lf 140752454975524) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 1153024869706203172) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 102265520603182) (lf 11476787339) (lf 11476787339)) (node (lf 35737416605737) (lf 102266124582956) (lf 35737416605737) (lf 35737416605737)) (node (lf 131405532684431) (lf 8707800026287440527368) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144046262788374758) (lf 9002866888664269963312) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1677910035) (lf 7822239221555506102288) (lf 1677910035) (lf 1677910035)) (node (lf 135802505322675) (lf 109963377180726) (lf 135802505322675) (lf 135802505322675)) (node (lf 729111) (lf 6494019607249497178132) (lf 729111) (lf 729111)) (node (lf 17114783975) (lf 8781713142954398154832) (lf 17114783975) (lf 17114783975))) (node (node (lf 3020234789) (lf 837753101628162072) (lf 3020234789) (lf 3020234789)) (node (lf 35738356211759) (lf 1080977167783411788) (lf 35738356211759) (lf 35738356211759)) (node (lf 6241820749) (lf 134152364916786) (lf 6241820749) (lf 6241820749)) (lf 3178789))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (node (lf 59927477723179) (lf 900812289283047464) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135754527527676485877768) (lf 7674485120582419595272) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108474212521) (lf 8560081975002093977638) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 81605370723237347941498886) (lf 13087801408) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 106114751766673) (lf 11543707692) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395977) (lf 129751902421006) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510795824) (lf 8707709977384637136946) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1677910025) (lf 1008885487811264528) (lf 1677910025) (lf 1677910025)) (node (lf 532521) (lf 12482871354) (lf 532521) (lf 532521)) (node (lf 1826967) (lf 1153055654958497812) (lf 1826967) (lf 1826967)) (lf 14093884496544902529118)) (node (node (lf 127005875298439) (lf 83570937397272) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115691405495) (lf 13825409102) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457348688) (lf 134153572876356) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522863))) (node (node (node (lf 79790579942186610048679940) (lf 3539327) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12685025453) (lf 7822284270745919422504) (lf 12685025453) (lf 12685025453)) (node (lf 8560226109437932765320) (lf 6272631650169745866760) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 6936777505910978658346) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898505) (lf 1144046259834699888) (lf 44531361898505) (lf 44531361898505)) (node (lf 133602945163411) (lf 1144019866924613678) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085573265) (lf 8781451897892126474254) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419347121) (lf 8560226102284798001212) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10671579283) (lf 6198817661073102192664) (lf 10671579283) (lf 10671579283)) (node (lf 94905178124558541550665754) (lf 12885524544) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272277) (lf 103365233573926) (lf 15101272277) (lf 15101272277)) (lf 141304358904033)) (node (node (lf 57727112241161) (lf 7084306415907579953182) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362592317) (lf 17046683768) (lf 4362592317) (lf 4362592317)) (node (lf 1892547) (lf 17181868148) (lf 1892547) (lf 1892547)) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 1204359) (lf 1204359)) (node (lf 128104984289417) (lf 7084387480700872769566) (lf 128104984289417) (lf 128104984289417)) (node (lf 1613893) (lf 15839518828) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 6936777502612443775012) (lf 15906676933) (lf 15906676933))) (node (node (lf 6198790635083801870468) (lf 92369916461096) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61026049810447) (lf 1008898683561574440) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028331806735) (lf 1153018270757289992) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574799) (lf 9003083058147849257002) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013723795) (lf 756683910288834576) (lf 12013723795) (lf 12013723795)) (node (lf 958501) (lf 16107044910) (lf 958501) (lf 958501)) (node (lf 64327135043605) (lf 114359142055956) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443654372) (lf 8707800059272789360708) (lf 16443654372) (lf 16443654372))) (node (node (lf 999886538786652302) (lf 9371702677753190219800) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575917) (lf 8855365006862502707272) (lf 4362575917) (lf 4362575917)) (node (lf 1810587) (lf 104465416306736) (lf 1810587) (lf 1810587)) (lf 3440913))) (node (node (node (lf 11074084997) (lf 3211625) (lf 11074084997) (lf 11074084997)) (node (lf 129205167038635) (lf 927828392710619166) (lf 129205167038635) (lf 129205167038635)) (node (lf 15503794375) (lf 1044951124644003900) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 8560172045895129923620) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1187979) (lf 1335342) (lf 1187979) (lf 1187979)) (node (lf 62126769446957) (lf 1080958476085723180) (lf 62126769446957) (lf 62126769446957)) (node (lf 8781650092566125265038) (lf 1153049057083326472) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144045712696983758) (lf 8781587024572645507120) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10268893331) (lf 7600923328666862616592) (lf 10268893331) (lf 10268893331)) (node (lf 1107989974220161190) (lf 9371900852629469298742) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 974871) (lf 8707655917696434176020) (lf 974871) (lf 974871)) (node (lf 8121147497) (lf 1153055658985029712) (lf 8121147497) (lf 8121147497))) (node (node (lf 774711505958748292) (lf 864774696439644184) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823350956063) (lf 123153356161100) (lf 69823350956063) (lf 69823350956063)) (node (lf 794719) (lf 114361826410556) (lf 794719) (lf 794719)) (lf 3309861))) (node (node (node (lf 13355786375) (lf 3408249) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723173) (lf 1008898681950552104) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455614601) (lf 91268592222216) (lf 114912455614601) (lf 114912455614601)) (node (lf 1049465172316979368) (lf 7674692302657953431590) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 113809185431687) (lf 1597516) (lf 113809185431687) (lf 113809185431687)) (node (lf 132504104607913) (lf 864791188308672558) (lf 132504104607913) (lf 132504104607913)) (node (lf 53331750395921) (lf 6936714440123032567822) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419363565) (lf 8707718984583891894322) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 84122707067016) (lf 8265069165716397735952) (lf 84122707067016) (lf 84122707067016)) (node (lf 991273) (lf 9371954898024021098554) (lf 991273) (lf 991273)) (node (lf 9076798002143725928598) (lf 97867541135396) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 115457101795695841518534718)) (node (node (lf 8486322021408760414342) (lf 113259898847256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200686117047) (lf 123159530176596) (lf 140200686117047) (lf 140200686117047)) (node (lf 1153045214564942040) (lf 130855843250256) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3277117))) (node (node (node (lf 79791760605869320014209030) (lf 1008913528579162128) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15906218149) (lf 105564391079976) (lf 15906218149) (lf 15906218149)) (node (lf 1663051) (lf 8560027915313891016712) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 7674692304856976687146) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225023082331250702) (lf 17047249022) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 1089973376418857106) (lf 13422362670) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132505178546321) (lf 8707709957593427836942) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419117745) (lf 8781695117560772362300) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12550627467) (lf 7379409281792660979736) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393267) (lf 927847084408291392) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101272217) (lf 130853024677926) (lf 15101272217) (lf 15101272217)) (lf 141304291786976)) (node (node (lf 2751766537) (lf 756691606870229022) (lf 2751766537) (lf 2751766537)) (node (lf 1441187619047702576) (lf 1062965519663857672) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925283) (lf 6494019616045590200356) (lf 1925283) (lf 1925283)) (lf 3457353)))) (node (node (node (node (lf 1335435) (lf 3473751) (lf 1335435) (lf 1335435)) (node (lf 1044928033423917192) (lf 7600923336363444011038) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 125908377215173) (lf 2097363) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 1153019372147982372) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793767399558) (lf 927836092177694764) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 91277957943850287122137102) (lf 139649252048936) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929432590) (lf 8707709954294892953608) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110621361578709332567834702) (lf 7231970450385677025328) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 5704458261) (lf 774698305845559312) (lf 5704458261) (lf 5704458261)) (node (lf 7852236821) (lf 7084387493895012302902) (lf 7852236821) (lf 7852236821)) (node (lf 134705007206549) (lf 17181081620) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443539668) (lf 8781695121958818873412) (lf 16443539668) (lf 16443539668))) (node (node (lf 8191210140077751713934) (lf 83567984361496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685107373) (lf 116561655005256) (lf 12685107373) (lf 12685107373)) (node (lf 1728667) (lf 129754184122416) (lf 1728667) (lf 1728667)) (lf 3522835))) (node (node (node (lf 1613957) (lf 3195245) (lf 1613957) (lf 1613957)) (node (lf 8633913990596238000266) (lf 116558836432926) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1646665) (lf 1062965523690389572) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 9003056033251550101540) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1417361) (lf 1008913531129298998) (lf 1417361) (lf 1417361)) (node (lf 62125695639569) (lf 927836089292013612) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750412365) (lf 91268994875406) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946225) (lf 9003056039848619868208) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671546515) (lf 900799095412162576) (lf 10671546515) (lf 10671546515)) (node (lf 532535) (lf 12214796342) (lf 532535) (lf 532535)) (node (lf 1777863) (lf 9002812830075578630164) (lf 1777863) (lf 1777863)) (node (lf 8523833403) (lf 1153052362060709992) (lf 8523833403) (lf 8523833403))) (node (node (lf 1026915284114751620) (lf 9371810764144247308312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 34638576082975) (lf 17046683724) (lf 34638576082975) (lf 34638576082975)) (node (lf 1843423) (lf 134153036005436) (lf 1843423) (lf 1843423)) (lf 3227943))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (node (lf 103915460059301) (lf 1144006672784932904) (lf 103915460059301) (lf 103915460059301)) (node (lf 128107668906181) (lf 104462731952136) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 6567833617236861780010) (lf 7449976939) (lf 7449976939))) (node (node (lf 711647915559436422) (lf 14228414548) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1080969475564863656) (lf 1008908577555300398) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 62127843385361) (lf 8781397854696597929998) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192074417) (lf 1153055656971763762) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 118757524668552) (lf 116557896908816) (lf 118757524668552) (lf 118757524668552)) (node (lf 1531963) (lf 139650460008506) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 114360215797796) (lf 8120901717) (lf 8120901717)) (lf 141304358953151)) (node (node (lf 2751782949) (lf 1008889887468552216) (lf 2751782949) (lf 2751782949)) (node (lf 140200551866527) (lf 1144030862041350228) (lf 140200551866527) (lf 140200551866527)) (node (lf 106994141370981130044981282) (lf 130857453863016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506497))) (node (node (node (lf 110510650499207) (lf 10939924496) (lf 110510650499207) (lf 110510650499207)) (node (lf 34637904994347) (lf 109962437656616) (lf 34637904994347) (lf 34637904994347)) (node (lf 15772278987) (lf 6936723444023752441864) (lf 15772278987) (lf 15772278987)) (node (lf 13429734148749317144620) (lf 9002857878166480322602) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11879456911) (lf 684626316250775568) (lf 11879456911) (lf 11879456911)) (node (lf 417813) (lf 954876376337989678) (lf 417813) (lf 417813)) (node (lf 1080987069898670224) (lf 9003056021156922195982) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9445818463007429755056) (lf 9003074060844199149628) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1548437) (lf 8855148807692109463576) (lf 1548437) (lf 1548437)) (node (lf 105015911211163) (lf 116561118134336) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007709) (lf 97867943788586) (lf 1007709) (lf 1007709)) (lf 141303352131776)) (node (node (lf 7046832169) (lf 774706005379743774) (lf 7046832169) (lf 7046832169)) (node (lf 141300197728433) (lf 14161313828) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315726437) (lf 8560054952304818077732) (lf 7315726437) (lf 7315726437)) (lf 3457357))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402149) (lf 864777994169073694) (lf 128104447402149) (lf 128104447402149)) (node (lf 140750441922736) (lf 14161412144) (lf 140750441922736) (lf 140750441922736)) (node (lf 7315693605) (lf 6936768495413189017636) (lf 7315693605) (lf 7315693605))) (node (node (lf 92918464454789) (lf 13087522846) (lf 92918464454789) (lf 92918464454789)) (node (lf 61027123601455) (lf 92367030419496) (lf 61027123601455) (lf 61027123601455)) (node (lf 59929625468997) (lf 7674611221371986198536) (lf 59929625468997) (lf 59929625468997)) (node (lf 1080994218402152620) (lf 8560172049193664806954) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14026940553) (lf 86871082516496) (lf 14026940553) (lf 14026940553)) (node (lf 3422855189) (lf 116556286296110) (lf 3422855189) (lf 3422855189)) (node (lf 679955) (lf 90169885884436) (lf 679955) (lf 679955)) (node (lf 16846348531) (lf 8707746012778725933118) (lf 16846348531) (lf 16846348531))) (node (node (lf 10551960965571011592206) (lf 6715371531134182948888) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224227824150620029082) (lf 12885884992) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 614427) (lf 127554758180906) (lf 614427) (lf 614427)) (lf 3547567))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (node (lf 25841543503883) (lf 8855337962174994251806) (lf 25841543503883) (lf 25841543503883)) (node (lf 1026930679425286276) (lf 1098994318561935396) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040927463) (lf 8707709969688055742500) (lf 16040927463) (lf 16040927463))) (node (node (lf 1269899) (lf 13087637548) (lf 1269899) (lf 1269899)) (node (lf 35737416622097) (lf 100067101294636) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912858267791) (lf 8560145008904202862600) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735759) (lf 9002857881465015205936) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295408773) (lf 864770297587679248) (lf 14295408773) (lf 14295408773)) (node (lf 4228309031) (lf 864791192066850870) (lf 4228309031) (lf 4228309031)) (node (lf 9003002017000365523092) (lf 8707601874500905631764) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800631) (lf 8781695128555888640080) (lf 8523800631) (lf 8523800631))) (node (node (lf 1368227) (lf 8855256894083166552088) (lf 1368227) (lf 1368227)) (node (lf 35738356244527) (lf 1144024264971583560) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810525) (lf 104465550524466) (lf 1810525) (lf 1810525)) (lf 3473695))) (node (node (node (lf 1543577607) (lf 3342703) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416811) (lf 139648580960286) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874249) (lf 140753327874156) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608430249) (lf 1153055656032239652) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 43432789811215) (lf 13087752250) (lf 43432789811215) (lf 43432789811215)) (node (lf 91882494649641645491159056) (lf 1080958476622889004) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 62128917192783) (lf 107761669537806) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695729) (lf 9003083061446384140336) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6715326495144419672198) (lf 109960827043856) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8120705079) (lf 8855337977568157040698) (lf 8120705079) (lf 8120705079)) (node (lf 1728663) (lf 9002893894868871446548) (lf 1728663) (lf 1728663)) (lf 16846250171)) (node (node (lf 88859811120682653817520134) (lf 927825091357147160) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216672799) (lf 8855446074954330406990) (lf 69823216672799) (lf 69823216672799)) (node (lf 12986944728738600517712) (lf 114362363281476) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260715))) (node (node (node (lf 40133852274697) (lf 3441023) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915728511141) (lf 102265856147496) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035209) (lf 134149546344456) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726091) (lf 8707655929791062081578) (lf 15906726091) (lf 15906726091))) (node (node (lf 927828394254614662) (lf 15033983072) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 63225610002451) (lf 1080969471201902638) (lf 63225610002451) (lf 63225610002451)) (node (lf 132505178595529) (lf 7674638246268285353998) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057856721) (lf 8560172059089269456956) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269907) (lf 9664659472) (lf 1269907) (lf 1269907)) (node (lf 67624059232307) (lf 927847081589702720) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120901705) (lf 17181212708) (lf 8120901705) (lf 8120901705)) (lf 9445881521099733975230)) (node (node (lf 57727649128487) (lf 1143997876692516888) (lf 57727649128487) (lf 57727649128487)) (node (lf 1144019871287656606) (lf 139653010145376) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1876131) (lf 17181802604) (lf 1876131) (lf 1876131)) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 97318121808009) (lf 6863008537417445982238) (lf 97318121808009) (lf 97318121808009)) (node (lf 1614019) (lf 15570985064) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 8707655926492527198244) (lf 15638241477) (lf 15638241477))) (node (node (lf 110511187435657) (lf 900827139132686376) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026049810471) (lf 113260972589096) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249124504285802504266) (lf 7231916385199915925512) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 131957302001836) (lf 8781713122063677227050) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 82814444134824463330082835) (lf 756683907336044560) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 499733) (lf 15033172014) (lf 499733) (lf 499733)) (node (lf 1728659) (lf 97866467393556) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 9003074061943710777406) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572064459407374) (lf 8264898033328603856920) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575931) (lf 1008916274136842312) (lf 4362575931) (lf 4362575931)) (node (lf 1810643) (lf 17181261866) (lf 1810643) (lf 1810643)) (lf 3293455))) (node (node (node (lf 4630814725) (lf 3539297) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532266470469812234) (lf 86869472280606) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5302198343) (lf 1004399485067329574) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 8560145024297365651492) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 105564055535662) (lf 13624270987) (lf 13624270987)) (node (lf 26941055115281) (lf 105564659515436) (lf 26941055115281) (lf 26941055115281)) (node (lf 8781650092566125297862) (lf 9002947931467330224136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080995317913796814) (lf 1153029268558086192) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2080579607) (lf 100065222246416) (lf 2080579607) (lf 2080579607)) (node (lf 135801968418983) (lf 12214435894) (lf 135801968418983) (lf 135801968418983)) (node (lf 778263) (lf 8707628896098669903892) (lf 778263) (lf 778263)) (node (lf 17114783927) (lf 9003074071839315427408) (lf 17114783927) (lf 17114783927))) (node (node (lf 88255274378863047984037892) (lf 102264782405656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356211743) (lf 13825065036) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305045) (lf 17181327410) (lf 15101305045) (lf 15101305045)) (lf 3195173))) (node (node (node (lf 9597689991) (lf 3506545) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350181) (lf 92364077383720) (lf 33538393350181) (lf 33538393350181)) (node (lf 99135754527527676485861384) (lf 8559928836122088685576) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789159081) (lf 1153018272770555942) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 87420906365067) (lf 109964249989192) (lf 87420906365067) (lf 87420906365067)) (node (lf 132504104607917) (lf 1144008871808794668) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843418185) (lf 130851414065166) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488242360368) (lf 8781496953679609561138) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1677893641) (lf 1080943082922934288) (lf 1677893641) (lf 1677893641)) (node (lf 532505) (lf 113262180548666) (lf 532505) (lf 532505)) (node (lf 2023623) (lf 91270471270436) (lf 2023623) (lf 2023623)) (lf 14093884496544902398014)) (node (node (lf 819747502366670982) (lf 10201169944) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 106115691405471) (lf 1144027563506466894) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457315920) (lf 17181474884) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178801))) (node (node (node (lf 79791760533807327459983364) (lf 756694357259911184) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304812916909) (lf 8265006128515753967656) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560262138234951729288) (lf 6493992579054663139336) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943787) (lf 8707664936990316838954) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398543) (lf 1335416) (lf 44533509398543) (lf 44533509398543)) (node (lf 837769598262853778) (lf 109956263641134) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 132505178595473) (lf 7231970431693979353102) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057660081) (lf 8707800054874742849596) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671579275) (lf 711652307095502872) (lf 10671579275) (lf 10671579275)) (node (lf 105016045559987) (lf 1144019866924712000) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564368585) (lf 114360350015526) (lf 14564368585) (lf 14564368585)) (lf 141304358904001)) (node (node (lf 3288670245) (lf 7379454321087469649950) (lf 3288670245) (lf 3288670245)) (node (lf 35738356260913) (lf 1004392885984198664) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892515) (lf 6494001601647080685604) (lf 1892515) (lf 1892515)) (lf 3375433)))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 1335431) (lf 1335431)) (node (lf 792726454291169416) (lf 102265185058846) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 46734412161093) (lf 15973638254) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676901) (lf 8707664933691781955620) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379382255801213173892) (lf 107213658980392) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 34637770711055) (lf 123156577386536) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465414) (lf 7231970428395444469768) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574767) (lf 8707664940288851722288) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7748434236364146507923) (lf 92368640737296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 958485) (lf 983086) (lf 958485) (lf 958485)) (node (lf 102762974726248130400632900) (lf 127553281785876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443654356) (lf 9002947964452679057476) (lf 16443654356) (lf 16443654356))) (node (node (lf 999903581552459926) (lf 94568200896536) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1423172670715281452) (lf 113263120072776) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1827019) (lf 107763951239216) (lf 1827019) (lf 1827019)) (lf 3457297))) (node (node (node (lf 13221568645) (lf 3309929) (lf 13221568645) (lf 13221568645)) (node (lf 837764100167843978) (lf 113260301500446) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13490512007) (lf 1098994320172548156) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 8560226089090658467876) (lf 1908841) (lf 1908841))) (node (node (lf 11611021451) (lf 1597486) (lf 11611021451) (lf 11611021451)) (node (lf 62125695672337) (lf 11543347244) (lf 62125695672337) (lf 62125695672337)) (node (lf 8781650092016033906830) (lf 9003074032256896827400) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 1153035865627951152) (lf 1974385) (lf 1974385))) (node (node (lf 10671562903) (lf 8855301925681393827856) (lf 10671562903) (lf 10671562903)) (node (lf 1107989974220161174) (lf 1008906380142968886) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 103367511432038938879508502) (lf 9002803822876323872788) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121131113) (lf 8781713156148537688168) (lf 8121131113) (lf 8121131113))) (node (node (lf 1026915284316102818) (lf 8265006119719660945432) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 34638576148527) (lf 15033172044) (lf 34638576148527) (lf 34638576148527)) (node (lf 778319) (lf 127555966140476) (lf 778319) (lf 778319)) (lf 3326245))) (node (node (node (lf 10134610055) (lf 3424633) (lf 10134610055) (lf 10134610055)) (node (lf 97318390292645) (lf 1080956277062221864) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311039013061) (lf 93467615510536) (lf 119311039013061) (lf 119311039013061)) (node (lf 1080992019110232232) (lf 8560136018197622521894) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 113810124972175) (lf 139651063988300) (lf 113810124972175) (lf 113810124972175)) (node (lf 132503030800529) (lf 954863182198259758) (lf 132503030800529) (lf 132503030800529)) (node (lf 62127843418129) (lf 8560027918612425900046) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192107217) (lf 8560226096787239862322) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 972861642219094152) (lf 8855364976076177129488) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 991257) (lf 1080966173204283450) (lf 991257) (lf 991257)) (node (lf 1777753) (lf 103365099356196) (lf 1777753) (lf 1777753)) (lf 141304358985967)) (node (node (lf 1035927981061849222) (lf 8265096191712208519192) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 140200686117023) (lf 131955623329876) (lf 140200686117023) (lf 140200686117023)) (node (lf 1153045214564942032) (lf 134154378182736) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3277119))) (node (node (node (lf 79791760605869320014209028) (lf 1080971122617221136) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15906349229) (lf 900812289551695912) (lf 15906349229) (lf 15906349229)) (node (lf 5302231115) (lf 8707601867903835865096) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 8560136020396645777450) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457605750792) (lf 5829855753602429288464) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8929061901273685835922) (lf 123151745384494) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132506252353681) (lf 8781496933888400261134) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464107210014928) (lf 9003056046445689634876) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1269909) (lf 711652309108768792) (lf 1269909) (lf 1269909)) (node (lf 138001394393259) (lf 113262583201856) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564270233) (lf 134151559610406) (lf 14564270233) (lf 14564270233)) (lf 141304291786944)) (node (node (lf 7046766629) (lf 92369580261406) (lf 7046766629) (lf 7046766629)) (node (lf 106115691421873) (lf 1004392886789505044) (lf 106115691421873) (lf 106115691421873)) (node (lf 1990851) (lf 6567806592340562624548) (lf 1990851) (lf 1990851)) (lf 3375437)))) (node (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 1044931881915957384) (lf 8265006123018195828766) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 117111478853765) (lf 2097247) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074085041038983332) (lf 7010609514903689986084) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7379454317793767399556) (lf 927848737165393964) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1450033) (lf 927836086473179180) (lf 1450033) (lf 1450033)) (node (lf 100949364644899552838074382) (lf 8781496930589865377800) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110621361578709332567834670) (lf 7674692308155511570480) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10268876947) (lf 7600833256674315042832) (lf 10268876947) (lf 10268876947)) (node (lf 7852040213) (lf 7822257256844736544822) (lf 7852040213) (lf 7852040213)) (node (lf 134704470204565) (lf 6272631656766815633428) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523817079) (lf 1153049061109858372) (lf 8523817079) (lf 8523817079))) (node (node (lf 303139) (lf 927825091356901400) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 8855446071655795523656) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 130853695766576) (lf 2056395) (lf 2056395)) (lf 3424537))) (node (node (node (lf 11074183301) (lf 3244397) (lf 11074183301) (lf 11074183301)) (node (lf 1053944578863022218) (lf 123155906297886) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 57729796874311) (lf 1062977069569114216) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500509225) (lf 1153049058962374692) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1417349) (lf 12215148598) (lf 1417349) (lf 1417349)) (node (lf 62126769446929) (lf 113261241024556) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843434573) (lf 93468018163726) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 1153049059767681072) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282159251) (lf 7600959357463881646096) (lf 12282159251) (lf 12282159251)) (node (lf 450601) (lf 1144014369366933558) (lf 450601) (lf 450601)) (node (lf 2023641) (lf 7010609506107596963860) (lf 2023641) (lf 2023641)) (node (lf 17114816755) (lf 1153055660595642472) (lf 17114816755) (lf 17114816755))) (node (node (lf 1368103) (lf 7822320290746845429784) (lf 1368103) (lf 1368103)) (node (lf 69823216705583) (lf 8855392031758801862734) (lf 69823216705583) (lf 69823216705583)) (node (lf 1827023) (lf 17181409340) (lf 1827023) (lf 1827023)) (lf 3326247))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (node (lf 11611234469) (lf 7084369471799921393704) (lf 11611234469) (lf 11611234469)) (node (lf 119310502109321) (lf 107761266884616) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742763) (lf 6936768498711723900970) (lf 7315742763) (lf 7315742763))) (node (node (lf 7600770206283894702214) (lf 14228676692) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1080961228892078224) (lf 12482723886) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 62128917192721) (lf 9002758783581515202574) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363537) (lf 8707718990081450033212) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1269787) (lf 8855446040869469945872) (lf 1269787) (lf 1269787)) (node (lf 34638710399027) (lf 7822320312737077985344) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385241) (lf 127554355527716) (lf 5973385241) (lf 5973385241)) (lf 141304358887615)) (node (node (lf 22542605918217) (lf 123155503644696) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200551833759) (lf 139652204838996) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892581) (lf 134155988795496) (lf 1892581) (lf 1892581)) (lf 3522881))) (node (node (node (lf 92919001325703) (lf 13087408144) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941189349391) (lf 9371846801737359360040) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893197963) (lf 8560036922513145774088) (lf 13893197963) (lf 13893197963)) (node (lf 110016382146554406048989228) (lf 1153024870108856362) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14026940559) (lf 83572547584016) (lf 14026940559) (lf 14026940559)) (node (lf 958515) (lf 113257751363630) (lf 958515) (lf 958515)) (node (lf 8855446076609906933904) (lf 1153049057485979662) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7986913395) (lf 1153051259596275772) (lf 7986913395) (lf 7986913395))) (node (node (lf 1810581) (lf 711652312061558808) (lf 1810581) (lf 1810581)) (node (lf 138001528610987) (lf 9371900858127027437632) (lf 138001528610987) (lf 138001528610987)) (node (lf 761883) (lf 103365502009386) (lf 761883) (lf 761883)) (lf 3162371)) (node (node (lf 57727649128457) (lf 94568603549726) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115624304816) (lf 11006631972) (lf 106115624304816) (lf 106115624304816)) (node (lf 7852597349) (lf 8707628904894762926116) (lf 7852597349) (lf 7852597349)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p26461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40c62dd82a7018a40c41fa506b87823d862dc8f60866b170c0a1817103390cce19985530669410e82187389ec33d840c45069824a419e09d857102b140462e190109fe70f6c7f9501f8952038a2c6c5950b1a407a832c08f1ee1418e2de877320a541867b68854a0bf021403c8024819f170c0b2819501a6033c080900d02ad1f4e42f87d2a0bb00c406050258b6205942e181370aea3d5c7c285d507f240940c150158b66405282dc42f1033218c40c85368e5b1ca439685fa9f3b14247ce50138b12404a82cc5bd09e215cc2e850578b521c4480047df8fc21f7a82ac869100f2134403505389ee175a828c5c307ba3d6a0a8c11d02a1409e2dc83c9204d413e1e6839b07fd41360b290208b8f158426c85c6a09714342d2504980ce3182823c0a70049411627784b4a08714c4226502980ce0542415c5c31055152e2a5855310570f3c7ad47a38fb61f74431882d0f4620ac8148188a01f403c097882f03121eae3f087aaa08336f418a8d568f3f21643cf503f8b62149281ec7db0fba218c41687a3105606242bf85caa07717041eb87670b46065a81cc5c107ae3d5a811d0230f4540de25486ae8e831d0439f85fa9d4b0a5475250358b821d0c1ee876a8a4b142429250339b3e35ec1478d6aa0631f743d4818aa05f0fcc6ca45218a121482816c82d10553fb633186d31fd9027e08982ee813b0274004809ea0571a4436750298a5a172a813c6970ea140960ad80a5009e40327ffc5b91ffd408e4318822a043170c1e9901f8286065a7ffc5cb1046218c3d188611ffd034e0a080d2a03b05bc0678194a03716c40c150199046405e4318860a02b04940c150138b721c9c1e3874ea0230f640a18f5aa01f15942e5500d8246047c012500b82863d5a804c5bd0b621752803c43308e1401622788119022400e42f87f09027216440950018a06156428d8f6f1eb13ffe0c485350e9d3ff609b81589ff7031c07b47a9905a1ea2347c5bd0d1d3fe60b78196835f00bc0d74ff78ade16cc2914ff588fe3d92319c0a91f2118c631986310aa93fce3a18ff18e5e1d9a7f7c60b0ca53fb630586889fd706a4054826304793fa605885a49fcf17c43434841835621027f2c661052a028c1164fe38c5a082c7df4fe180ae15523eac8450fa93f7e051828d04593f76056823a9fb71f043d64fd983561c141794fd783561c2c17947e990421fa27eac7b90f593f4e12c80a9046d3f2635c8fc890771ae441d4fd1886e00927e7c1ab002a0bca7e6c1ab0bd217c40eb801505ed3f2e0d580130036075c2f582f69f93197433e4fc78c1a3ec27bdc56f0aa91e060208f7a82eb198c343417382ea05cc012477f8f8a1e047c440078efe001a7e0c6270db63f027a5c6710b4920fe429883e858f1f3c16347a1834a3d2a3c3c7870f4120ee32e8621107506ee0d281ba907719f42ee883b10b620c20ddc61103753f1630b8fc3834a06ea215c40f08553f063af86ac836b069401d827303693efe02c81d2836f06940db4f8d834a3e32420c1131f311e0e3c188408f73216c3dc4fbd834a010c30e81ba8f7b189c32947818f021ef27ddc65f04553ee63428fb78cca199c2d24fb585861f3e3dc885b0f9d07362fd8025039a17ec0128731028a0cea7d9c7cf05893ec638287149f5f1eec3e1c85d0f853e8610181a51f5e06e42ef85e11f413ebe004800b03a617a411d4fad8cd208ea7d5c6ed0d0d06f60d2800b03793ea60d281bc9f4f103c021861d084d3e963af877a8853103c021861d08513e8e0d28611036d1f0642d87c09f43074c009823a9f3f150419d4f9d8b6614927cdc8530fcd3e6638282f49f2f06940da4f95834a010c30e81b88f6320fc42987b09f2719cc059823c9f2319bc11d4f8d85de0bc400685e303791a3e2d7856d0ba51a2e34585e10d1d3e260d1804d051a07125cac791171b218c3d147a58c4e1942072c5370f4a216440d40e381c6004c072493f927e3e247c684cf0976255a49fcb8d1f1a250c25f893e971b2e345c884c117292e3626b84cb17193e3e0d5816702d60bd27c4c4dd09a213145d64f3f9f123cfa7c6c94b129e130c49e4f8b8092188c0e24f899e861ae47a249c196c20d3c4e04a41843e085c3088650944f14ec29c816913eb02cc2d246598cb227bc514863b144d1fd642687f493e716f42b984f30ba5034e0698f848cb319644fa863913e5196631e863f1481195e32c85df0cad3e1e2de85090ada15527c2c16503293d9e2df8f669f0719c411d4f818cd61aaa7bfc38b1efb1d1c3a285fa88e705bc012446d88e614f42364f7b881e147c30c842a9ef3069430e81bc9eeb03147ba466b8cda19ac2d24f7788fa169433584b69eeb25bc06489789ee7059c0b480249ee315dc0ad4f6f904a3db642f88109ed711dc2454f6988fe12da404c1a5034e08723c2c785101114be29a852f0e9d3d9e21984b49ecb10cc2de84e509613d8e63d81eb19251ace337823e8d631acc2f486b09ec31d3c1c2c7a9105a21aa0aec237047605ac33886730b4905560ae854102a90e0e1c285a307053d7e31086610d413d7630686509eb705c40cb4f598b6a15642d485ca9eaf05940cb4f559eaa0d3c1a08b269eab26e419e89a89ea704cc0c44f518b6a137c2b285ce814f029c7a7c0ab0b493d362fa85e11e9700fc0de4f4982260bca7a3c19f035d) (q (ReplayFast.packedGroup 6 0x61a89cc60d1eba17ac38a5137a05a172a89ac7030e2944ce3a1876aa263153c238512f80c6056a896c13b02b544ae21984aea25301fc09c81568b1711dc2c55127807a1092892c55302b1448e063818aa24310bc7bb50b18b5215642668417216142de85b851aa23f02340aa483f826e20fc069900ca057030c075902b096d447630e842aa23704dc7c251198aa6056a88bc8071051445609b815aa22714cc24c5111897a3dda887c3b902c24282886c1392129442e2c38186819f04dc067510980a60862883c3df032d44162848523220700f48095101900e21a43a95005882e16b48028518a1ff00f421350fd8e163d2287dc49720aa1d3287cc0db1f0943de05280c0a1eb154c0cb50c589ce4312879c5730ba543c60278096a1cb1c7c87250ef87ba43b63a18766a1d7201c3d349218aca047449050e99eda1c4428b50e78d2e1d42872c6950e99438e2c2874ca1c316243a75013814e03027a9cb8d202e404c7a9484d8ada213286fc5fb08fa1a8c25750dd903e20d286dd0bf1e31436638f874ca1af03141e4818d21ab0e143a750d382e20672868c033012d20464088516a19f02b47c841518abe0542866c5330895432e01880c10026025a864c73d218f1c7c3a744ab8cd612ac24050c5886612c2861c1d7043143062178498a17f00dc21250bd8b6227ca423c145108d1ea63d4818ca1772e3441185ca9edf3dbc28b50b98a3242de7b688250b95122620b8519091242d63fe8814924316a449050af81a603fc05a80bb215d42ce24e90550ea142c628c8f6d104a1722842c5ad082e421428c47858f0a213a857cf85215b04f401250ab832a05c41f150a98a823e12822c1131b511c7630c84268e2f1c742f18716a07b16c42e950018b0e12627efc6031e8d24862e488251eda24827e4c13d022d3eee31781d686cf0d9c2c54f8b8c1e109a7bccf790e71113e31c844e9ef314c42244f7788ee125a490c7110a35218e020842690bf1a5424b485d8c1e108a42dc43308d1216601980370a45215e0a2885380aa1552426c5af0ba1211e09f80248b6b16d481e47a38b6a1e8a0aec1a902b921162d49000908716fc7bb483d80763de2156c2ad124120e62df9044835f18240d748318bfa3f22410c1a11fbd1f860f68f8a8b77068c7dd418b8b76062a0e0c1a10381173e2da85ce838b06840e241c38342070a116c1a3045908a60d18228845f068c117422b834608aa118c1a30461106620584188837102c20d44998b6e126228dc5030a35145e28185168b9b16d42e6474f8b721d3a0c7c5bb031d061e2dd8186831b16ec0c647518b721d423a6c5b90e991d562dc8754893f16dc24f449d8b6e127224bc5b7092d126e2db849a821f1f84087478990a61e223f2c85d0fc91ebe42e87ae903f217441e47fd909a1ff23cbc84d0f2d1e7642c879c903b216442b47f990be1fe22c5c8630b151e6e431879a8fb31f64423481b8fb220e23f5c7d90fd510c641084308f1f20843c7478b90421e2a3ebc8450fad177642d85dc800f216c00347ed90b6210a2eec8310bb9162e40f858a8a6f207429b479d903614da218c7ed0861043e3ce810e8f371e6c08750a78e3e41ae39e816120d5429631181c78342071a2e3c5b50b8d428e3068714a14304cc0c4c5bb031117262da85c8a13f0de411c85f1046e427600d82f4a137059484cc137032d1d4e2dc87529ff3170c7fc409f8356027a7fbc5091fed3f960d18fe49fbb06a47ee4fbf834e3efa319c1a90c65034e2e180d29f0b170c7c24f9983563e627c1c1a91f053da62df8f688d6706a43594423881e108a386c50d0e19045e2878116837306940dc41d5834e07520ebc1a703ad08de0d482368baf16f42eb45d58b7a17522e9c5bd0ba517462de85d083a7069c0e941d1834e07420e7c1a7039d149e28485268a471424291448188261202212c40f0849109e2078426896316fc25845d98b7a176211fc1a9047d08e60d48238847b06a411e423b835208ea259c5bf096512be2df84ae896b16fc25a44b78b7e12da3b5c5c10ed51d962e0876485eb06ac17a42f783560bda179c1ab05e50bbe0d582ee85e306ac1784f4983563d220cdc5c3033506562e181949eb7170c7ad41978b86065a0ccc5c303311d9e2e087668ed317043b4433587b20cd27f1c1a71fc53e4e0d48f929f43095c7d05097817602d484ac025201a04d40ab50538b6216f482950938b6216f42b984f10ba506762e1819c9eaf170c7ab5091886a1552847c0150251402e2e083df2015423601880948b1b0f7c2c6508b8bd6194a844c5b30306049c0909087816a009280ec5bf0866155241fc5c3203920b633f87e7907e1f9a3ffc82d0ffd400e2178f6b0896400c3fc508590221122841c13720a1172e2da85caa103215439c507f8b7604bc0c4507d89b21b3a3f9c8590fe5218643185b910c21d3a83dc73d0b720eec393874e9fff3ffc296852b1ec141e628785549fe3170c1ef8ff0a0ef20043f745198a06146278fc4171e3d41d6217844ca0e720043c85071882e1122807c5bb201d3e460d48f909ea716ec1e38f529fe717047f9506f840231e23ccc7e10f3141b602d80e09003218c400492185760ae449048498b721c7c4244fad83523eb2424c6970d9e1d4c80b8848909721344254f639c9a08047b147cd8fc21f327b3c4e71ecd) (ReplayFast.packedGroup 6 0x84c01a81b8a4bb1e2c3da52578c5a3fbe3728fee985f197c1164c2595d62e2c34d8b7698471a545804c2180b2073a5a2c3c91689249e57280c7124d2fc632e867e806700cc04c4bef97de07bc0ee81f517e12fbe61281d91846078c0fd8c2124ae2fba5f8c1d9184a30bc92b8bf0a4b7014c0e9525980a6073a92bc0530c5a074a92ac6970d2a294227cc04500e10d9e21e84f886cb0d941b3524580924912929c20900a618bc0e941c78092071a928c0e901c5493e360924d8c421902925c04d05364912924c4bd10c1491e1678774a48b18940e2524381460b02920c6df0d611ace05686b2a2bf15648af5239890a29da7edc64110361efa788c04f01bd0b0691c82c09e1b1adc3584ec78c5e3efa74acfdb04593a0e2ba85d498630c3c1898e2a984b309461881f7184530960f781fd184909f613e8ead1cd20a4c7634e2f9c5e0c54786428786de0cac178427d84fa3c441408e8284fb09f41438e94a47f054c0a3523d80523d1a130c61704c21a3212dc66904b63f7281bc6630c5e1b5c81b523b88b63e9a91cc7c3045948de026862305060b143e781c4a46b1fac3c652338d361d42918c699098e126a917c57502b1385e18982fd1c2d48b63318684a45734741898d66a4531a9421c84aea44f1a4425b51458982451289ec55b227915862b085ce907717f441d50e78e7a439a912c14307a6066a24bc86910d6201c81684970a521722880c69510be1c9c8804525824a16cc2b885230a4a186405d80b5084e023c8868156a44702a411f4461806e183c23084269bbb378c6cf86c71bb9261e1aa834306ae261a910c2cf0d593a5e09285229ccb07740fa8c7e98f7212c41448ad851622b2635cc7b03e6079c0ff8c6a98f739940fc81e118f5399674b8c6e9bfb37f473b8e2504863a826fece65048a093c6fe4e659c1a0924732489781fa042425848938da63fba447c637003200442078893112e02542378639111d487e3cc882e9c2300ec7cb4e019c02390c1238e10a43b0da46c7521b8cde08e274bc1ed1bdd39761078f969bef37dc72e8e970486385a72ec247049638126fbce6f1cba09446fb5219a432386c18b8d22a4330c541898d3ca42f185c0db52158b5e15b42ea46298c521cca909c5630b95484624d857b0b91483e2d585c8a41b16ac26985c8a417036c06c8024a41303ac6695207906e1902902c1a7034a086a901c5e10d5d48062d98520a2d345a42e5519da33a20928ffc5b3238547f62c28496a3f71c148fcc6130e2947de38a86190a4547d62c98595071147ce31881d6a3e311fc01251ef8cce12028f6c56f08e147ae13f82891b1547a61418d74880b1dbc1eb8404a3cf00e401e8522a1fb0e2487e8382a1133dcc8444473a3a6066c0cc814108e5021e043807b0049466e01d919aa3cb029407051e3856e36728f0c5650b95477e40d87b6a3bb1cf443051db82e206628ecc5410aa211ba8ebc5f10e3146ee04891baa383475c8e083070606355a8ebcd0f1b4a0c646aa50b78b5242da843c0bb210d3f268a1841882db05b47e451d5879e066209ec13d1055474e09e8f56a3a305940c151cf86862ce28e6c64100e21e2c41b51cb895213f287ac4bd215b11dc24d503b828242b242fc4cf08ee10bc42f49bf8aba159c4df4bc58ee240ea585cbc50d322c2a81dd0f50baa14fc2a0903aa1eb16542c983d721ea0f5c3b3505b8b6e416a8e4c4171b9d471e0b391c5890216928b7d16f031d470e0b5839b030544f62d684172279470668883011a0d46fe0758cd0a37b039c27680dca377193c27a846ca3731c8438f8b40a36f090c128824f1cf146d6124824b1d45051e0888146a11f002484751b3807e46c630d8fa8a35f18e442451ad8016006c09449d78ac6275a8d5c041085546a62be85caa34f1d4c80c85c893af15742b589d6a34b16b428d445388c6114c2aa51a38c5618a42aa51a1899e40128cfc9d90aca2f4a8cec7f9091d464e2d6848f216a146a8c8c249049e39aa8c6d18d2325218643085c8a31b46341829190a337185c13a8fa8a32736f48c98daca3332ccc51e83c717bd146620b8518a32f105c78351958e0a3d221c3c3871f060e0a8c9c3011ac9464618d8d54a31b46346d2518f89d6175a8c6c3091aad462e1328faca31308d42fd5187807204a28c2c5730ba91f4638889da8f871f0c3e8518389be17328c0c09302763dc27fbc41f024e3fda8bfc53d0ba145968b28468a2fb1e0c33f517ba21e2ab2430c861104545661e4869722b241fa8bcc00b012d12262ad8488a2ef1a5c3a9517585561a5c3675173815a00928b8c2ab01ed45be875849ca2db1cf41df874ea2d702a411d51699ea6208a8b3c01b001a03028b2c0370855458e20985a4a2c30f248a9515f8b5217228aec6a7095d456e29e84aea2b30e143a95157818a03da873c3bf21cd45561e19153818a06323a0c7410ec942860b08823171a42828a8c673016608ea8a7c3bd03153ffe0b083c10e7a3ffa8a6c617229700ec7d451498c8e19342fd51478e860e1a885c0c72216126a8a2c0c701e5061e0638186a2871fac3db51418c2a109a0b7c16f01b20652897c6390ace1c7c2dc8477085e1a5424b8805100e44bc43485830e9944fe06390c0a27b145c85a8490a27716b47b590b50a2d418628b90610e7144be3f9879d089a04ac8975113a226))) (q (q (ReplayFast.packedGroup 6 0x96498e532f8c324cb601e842a830f04bc0c34e179c2e349c17d8d3aa6571cbc3b4532984e21a2a993c53b0b494c9630986150a4d4c8e2f185f10d0949ee20b927a973315742b38b98a64311dc25e869b092e1d4a98fc6171f514c7605480c0a63708cc1c44b558bbe3f0a588c61b1f852b7658883c107922b72588cb1116a94c663098712a62f0b6420453159cfe39ac1278e02a62716cc2d2531186ae277a987c2d907fd4c3638f906aa61716fc21984aaa40f16cc8fbd1f71f392c461de8b10881b1034903530987d20ffa8b6ca47142e1c7c8b65109a2120882979c5630b564bca983c3bd24c14c165968067125d4c0e1ab8980a6031dbc203440187aa100297fc3bf10c14bf60d48278a5f71a042fd4f9f8a7e3e7a884d109012d4be63b783d108054b369668e8ca2db45b450552f787a243b28a9c12f22a54bd639e84d510c14bce3888f6e822305947ab8199014a0442978d04d16754bbe39783d5027605540ac857725d54bb60928e970b6615c49509295202a00f430c871d0e2a4a942fc8f729e33105c78c52eb80620ffc19d81050412014c04c4f6f899a105c7b785c8a5d3186c38a52e7896612dc2198500a5cb014c0eb52e386ae278c970906917ae04ec5f085630b56172c4128f6d0e22469428b8119082e05642bb8ba2a5c30d0c59d4943899a250a96fc57125414b7621b92ba80fb01f423852dba01e1d3a8f0c5ab23c1269e1ab8343134d4b66169904ea5af16240c5506b825e41aa96ac69921594b4e004800b01b9401e2b984e5200d4b4615682b314914b3e15d82b5149141fe09081270049213e863858920fd1ffe26b867b09221b443ff884ea53f159c2d684170e2241828c3c477085e4a7a766c1a90152009273cd1870305399e70791551ccd338e3888b7c99b333d466c824919c539be7378e811daa0d8c76f4e6f9d9a39e41af8e6e9d9b0da41b08ecca59b1cdc74852cb8822142c2aa51c78036143c8e346cd8cf61b32964c5e70bde1944902471d9d2e15c438e92a0a21b15048864e019c024b2412882431d214b26761824b1cd14b1e2f085e90ca94b1609a8116a58714e42a38158a24b14fc89252c18272018295fc5e70bde46ac32991d8a57b1b948cd82209d3b151428682f5067134c674e8ea70a2a34c295dc47108d6183c21552b98b6615c495152b7809e4ad60188098a56715dc74b812508b6055a4aac4d709a612fc4aa52b190ca1f4c1b64811a15a1e1436740779022112203ac075000201da957c4cf0c724012956c71f0d2a4aae3a9905521594aa609d808d02b54a9e442888700494a9609c808102ad4a8e74b92a10c32479c21352a1824a3e728ebc5e123ad4a7e38f873d0d2a43ea94ec72f0e520bca91bc57309ca174a8dac4ed0ba614f42a084b10b42065228cc5ad0a3104460a08111004946860f39236a33f156c8d040af8b2202ba802c55b200942162ad9084a0630ec481847bd8c1a1ef2130c66904c130c618b8c30a2ab090c8da479b93ae467a283c13322a9043e283810e8863141c3cd440d881a10c293ac5b124e9224e3138892a47f014491f4e5d806a39724dfc56b137d441e0568236835f050c883419f833e06ba7e9c1a91fa54a6e09b882a8a4715b429152938e7a0eac86351f1827648ba7bdc4b5096610ec8f845c78b8e1364414884b0da110063b78400895714247bd40af815e12aa8b8c06722e149f620785f70bca16cc949502f87da40ba721ce4306223bf418a8e269ccb0e7c93e48cf9cca233c88f4e659cca23c2789c8a711aa19ec4754e439c860c3477e4e6586aa226a471c71111bd233e08c840f1d2e237c46785a911c6239a467c8cf11e21c4428d8f6d104a238c4738e65097249e446890b111a9238e2d8891f11aa418c4f987711e2623aa467c5590aba156c47188cf21263c728a3c39b02d60f448a35299856e3a8a74bc5b31d2d4a5e2b685af0a414a2e20985f3082217b4276928a9e3b103c20885ed0bca15cc279846908d602443294f1391ea23c420785f30bda179432888d1099e105c31c8f1309da236c35586951e394a5620785f70bca15c4949c7150a414a463a485a4a51f1cf4463528d81264a02793cf251d621af479351dd8e3e4772945c6ad095d4a263888c30a50f4864942c2fb1a514a0e35684b6917322e4476869b116522e634c869511714a0620784110aee11ba93fc74f031314d40c4527d859a10221bec37d0b4938663978e18a2470f04891527b9d3a33bc13f8e729d2f15c474b519d8b5612f423b919d22bd49e62078411011e15dc235527789de104c208915c9d9f08447d14e1982761552470c8e105f60be471448e19c320c3476748d79f520b247e148d391ae234c20b88e081a3034423f84b0a4eb13b42eb4e658ab2172242dc4e710b531ae706830d1d412a7e6358e65153e07ec63a4a9f9cca3832291c5af0a45247e2d88e829237246c54f80c5123d246e06580c71235403e2be8589201d2a961e383c1154949b69368ad0a4e7002400980c0a4e300f4937c615085549b655f86951591311e45a88b70bf530ee0648a36985b311c61d8255185949ae6068c1504aa30028c5c1ab03520e2a3f0c0a9231506860d087e0a4d317a411d41b98bc206e2932d2651801499e0548236a4cb30241218c04a4c7300460a825118113f567ea81c0a4c3058483f525f8c22) (ReplayFast.packedGroup 6 0x3ab459c82af02fa2b7454b4e3186760ccc39582f495bb04ec89281550676081456e8d45062638c278fc3f90a4a1c5c1cf839b028e2f545a98ac50e223c7c5f3876f25c6124433d91f31e1d3c7e388855d0e7a0f04863835510ca2a5c7b6911f02324692292c14725da14940a38e970ae24a8430c812502b2153478f4525828e3a5c2b892a10c3216cc94a87150bf2149278fc5b3073e44d488247ff86aa2a5a3f7c5b3252a1492224c1251d2e055404980370e39051e0a3931106ae43a435b85b113b615742d6929f0ee2175c8c284b9138618e420b844913aa49d447f87ef132e0e7c89387ff0cae3c7a3ffc2c908111fbe15b87fe8893105c21784490fde268c40086990196127294fc14726220d5c87485b113d24a7c85e923711fe275426b80c7255a0f244d1529f828e4c441ab89e90e3e276c87489c30c724a7a54ec0c507923312547c917153a4d04547533b88b61164110911d808644725e1c95d17be4d045e14f1f8c723c7a94cc639082e3722874c357253216c44f189db11fe1dcc849918f0aba16b42eb89c313aa12e420b8477018e10bc24c90e910054a662d8906313c549560338c68a27300fc7e146d18cf61b427cec43b0049212623386568ccb059c17b44a1814a03720a3c147262216cc92a866502d648543b985bd0a121c3c94b93670d1e12e43b88f9d22720a7c1ab89e909420b244c988491345128641e84a1132d44e6332904f26bd3e7690a877326c93d7604f918c99b348fc9a446658e1e495433292970ada3e749ae936f242a44e41fd868f00823e2c3b8927d030a4a6405c933b04f206a483f8f5d19b14cee0208f8b034a48ec7de933b20fd4a661ab89af132e23fc1c9867b25314dbe2b68f9d0d1e12e490a8771217a13b405e898709424de289cd25526ba48543b9877107fe44e49bf535da42a1dcc3b893768ccb1c3c2b68f9d252e48543b985bd0cc94956387856d02fa3e7291fc5e10bc61d228f9c3bd161d471608982f49ebb44240418220894319ec7214147828e4c42229c63926dd051e7ae84a1028e114c89cc2c919b1114e90a84a11eba051c1fd839b02d616cc8e1812726620e2439d877326521dc406080a508a646cc41e929699b30d5c9bd4987a3663e9c94b44538c521c7c4c38357132e23fc22989a2930f278c4b28b150e1304bc86b462997d62b4458d896b08a719ec66c41478b66470c0908127073605ac90a87730ee21a3c0c283ff209e051c05c8453246e261c093816b0ada49f42de85b30a1244e431481a504be06cc83f8083086e087c02e81cb0aaa3dfc3848732a27316f42848f8b0c9a4a5c89a9347238918a61108219247e020c8f9445388a618a48848986a187073c0e8805d0c6118a67d392971fb24d72229cf8b22724a5a0a3c9a7024e16cc34785bd0a12061480980c10e8a1d1c1bd8013028e4e0491b86b121863e5c04a81cf24aa2a7c3148452a187049c060801d0ada49f428490c322924a5c41e845b04414e0609380c10026432c9c086571f2e073c54f835713254e06093850921864a5c7c58fa722114db654f8a4914fa18e46fe4f5d8b6612841cd868f020e48543b991c3024e042427680bd217a04843b88509209e269c7ae92971f163e9c11089869ebb1ac49a391b31fb24d247ae91350cae177c0e88a9f24ab2a7492a88e08ccb16cc284866489431a3c25c92150ee61dc4250829f07fa0fec9b2937f05920d5c4f489af13264db44d1537f8d160d5c4cb89e9135e19ec1e083931dbd4d961ab89e2894312849afc357269b0d0c4d55341818e4ab2853c45b10b2109a250c56d242a1dc4347927d0b664dfc9c0812702fa4d7c85380b909424a5c7c5835711020d5483f899303924d9410f44a182ee48543b8868f0b7a14249a093470b4a4d3424081a50c36128442387150e023e1a853c1270b7a16cc2849013263a4d0494b883d1c02429c4cb535fa42a1dcc2de85b30a124d0c94b8665a6be18543428665270705dc2d250a7825e429a9c0c56d24fa1a3c2de85b30a1240fc29186192702060c8f390ff02d2114438a85f90e02211c2aa53818ada48542d985bd207e1dc41cf93412209429e56890a715594dfe90a87710ee64ddc34784b9217a13b41ab89e9135e270c8c389d4a6fb186487f537b86aa264a9bccad1155a2ac48c38abea6ef2fac4f1930d16b1212631d83c910914dd6059823e9fcf178c7f35373849e39129b8c1ab05d20732248c39f0d151236246857b09213d7611082170c5a3d729b7c2ab10912c7e1e083c7163d4db631d83c110914dae20483ff07a21dd29b4c40907fe0f543ba5367a6be18542d287470d094d967c5923b08b644227c5c4591f154d8e0b5874307114d8606282ab01e9129607184a50b494d7e30a86670d094d7630d825f226a0e2a861d347236603049a48013226a177c30690c2a6b702f43455359873e1a2c6f250438ace18e42679042a6af17a434253558cd208fa9a9c03f02514d466349209a412368a9a7c773059e102266cc0c519b14d3611f8278a6971c0c3a453498b6216f40bb80a70b4a03042768480a68f17842f88714a68b031c24c5343a64647e29a0c7030e92178489a533f809e025299ec2750d15319668c814f18c94cee10f81c907d109ae135868aa67317ac0e952e584324b941105337a3ea470a99ac2b11d714cce15b8ec2a663)) (q (ReplayFast.packedGroup 6 0x5e62ba815b0272022c091808902f23e5c05c820c82f3247c3b8877300aa022404581250b7a16c42ba85d30972048c0b489f3246e056c09c817908eb1c5c7ae417982320e7c24881791f2e4b8423a86370e6911d62a3871723b246ac2ef923f03aa169454f8f9314922a4c3888e0082d3022c092871700aa027c0918089123e1dcc3b8865702fa05a454b8a7d163e0fec6ef82690e2e1c4423a4b1f923e1dc4045805502fa1ffa56ed3230e662a3e2ef9356908730d41888c4082d3195c7cb92e114fa1c5c0b4420d834a3f0c2f2909482d32e8476c8ef7060238f20afc1a703522a7c6fe8a488117022402a85b10aea174c25c891f0ee61dc42de815902aa4b0c09a813905de057c4f9923708b6119c0458e970e2e05a480d85a3202608347668f730bce17bc0d285f50d0a1aac13c8a9723e6210c38888e1151e1ae46a44a8fa512210a106c5e51f8647020b4c7170ee61dc41cf83fd092205a454b820d11a71c44421420d9a6e352c3638d4882d33e5c106415f811215d40ac813902aa4ad42ba81550b62041c2e9408980aa15d448f87730ee216f404488d302be054c049807f101205a405c82c90a4a40320b4c09300c6046422487170d164b843ff83fb041e08540b448098bda17dc39992ca82d3390c23a867b255e2ac20afc8d300aa022404f8123089216c42ba891f0ee61dc42de818502b6057c4f99237101219340b48a8e953b17dc2f9841325212a3e38b92e11f522586358868b1c86238433d926c901304e42a3812310124a048ec900d0f4b46ac05c923f2025057e2ba815b0272048c48f87730ee216c42e985bd02be246c4b088d7201a13ec05c87a492c3179c2f786508f4b15442a39013018248fc05287a51ed1246e2f285ed0ca1235e0ad8139119e425a0afc91f0ee2057c0b4c2c92611057e2ba815b0a8e048c48f87710b62174c0af82211f523d3466c415f901215d40ad81390aa2048c48f87730ee216c42e985bd05a613ec0b488b302be030446b80a5043a3eec25b48d382fa0222459c41308fe403223acb9d08ea18e471747358e6a210e23a8bc28e6b157438891a51eda46e48404475830a46620afc1390a8e179491f900d08fe1692044c4490e2e015448f87730ee216c42ba85d30b7a05640aa92c3223e44a40958551026a018c044809305de109427d84752036057c2d1901305920ffc29283a31ee617942f688e30ca237346ef88d30e6a4a3c7b044758ee61dc42d885bd073e0ff41fc849108ea1c5c0bd931d2026030491f80a51f52210c3a485eb0ca2083448d8b9d116618e46a1491b8e224abc7008ab091672c7c5ef420d8e2e083223ac5b10b7a1c5c809923f1f522f5c90c820d0e224a12106c2fd2431015648f87730ee216c42ba85d30b7a04ec83491f102b61c5c091820d073605ac1e6904f02164ca49988383071206ac2cd859f0e8e11d402a92370102115423385550e623e0416f88b3017240344718de51bd223b635c8dde9167247c3b98771030a0b7c07180b9201a23b44598a9d10ed015608592b7006613ec975801300aa1cc40609221096d11d61e6839b209e4cc41c181ab02d60e24834813b23020b241078215224e4bac060861f0e62007c7be420da3e2048c08f90690e2e04ec2ba815b0b62174c25c891f0ee61dc40be820d08ea0fec0858e3100a6026491b891b0d16397454b885790ae390c33d8ad107822ab248dc1a7017240342f681d288eb247c3b8877323e208340be83ff0746047c834813b0aea056c2d885d3097216f40bb810708ea48dc54b885786aa2a3a314c18501c61a2c98e8f971c8619ec55f862912364ab223ac10702321c5c25c865700664adc27d805500a63a7442b88430e621ab425b8475152e29f456e855d0e223af479d86bd232508362ba891f0b62174c3b8877323e205f4091811f023204ec0ad90690b7a06148c092a900fe13ec864852517aa3c7c060931d24f60814106806312c237f455892af158549ee74e927b014e468c91f865092c318e44b0527b9d3a0864053923f1f5105a60b48f73237a3ba2864c3fb041238c25eac91f0ee646042d885750ba64aa427d90690ee247c40be91270276056c03f8123030a14945ea8f1f817246f48068ee98bda10442f9841325052f56060931d159202945eb8b5917462c541c9927a97431c4456ec355152529f631c863b14f92a5e1aa8a9892c32e742ae8711234a203c80b8af51696439c5d447ff87fe06141f445258bce17bc0d381a50ca2086216ac2d525c6149438b8ba115ba051c5ea87110ffe048c1aa840912c22a5a16acba115ba0d5420482d5152d351e25b86df096134060528f1e8b0b16142454ba18a4a2f5456e81470e2e1c445d092e30eea351c0918355152e25849b491ce92c30b24169868b158a2584587867b018a43dc6804d4795ba051c97791ce974314945ea87110aba2b743b78be70ffe04648d283550686203c54b8b39202e0b5482783ff16a60e8c86447ff8a4a2b740a38ba102aa024c3ff4ba197aa1c4438b91271742105c774830f1a8d4a5609d833aa3e705549948e4321d309a472e4f1f809e037256ecadd0a4a1c5c0a38bd50e220d541a18a97167246045d084171e461094091808902a92b762928717073e0e6c0a383fd07f23c7c5ea8ac512c21c4456e876f25c6124433d933295bb2d4c5f383c10686) (ReplayFast.packedGroup 6 0x217c34a8477085e201487d85830f3945960b5918aa2af0d5c1aa8988a27f092c6bf512389b2448a89bc53d096144d66d183f31b7d448e41185608fb31f643df507d8c7241f2890c3f31b21444621785611046200488850d180aa2a0a864d1370fb9431e01f8f96a18731a46b381df1af10ebe09983af031931ee63d86cea12b079492243ed87da0fc46c942bb8c760aec367502fa05e36c281fc1ab03520e0a427c03f16211b3634886cc8e730d445328351212a2df481f89bb21862db439c8b8520ca2d8c67185168e7315d49548a7516fa2db42d6884f17161c7c8328b63082e18fc6718738a18740fc1a889bb212a2e0c5be906516c64bcc5b650658276419284ad03f06a226ec46587eea123018c08c8154a10315d427b903ca0e310bc25d844aa0c3171402a50438c2a184c290503f86a205244b04fd1898610bc0658fd09fc31c7c1e492da9fa30ef434c916e9ef3016c7f04f658de61df246bd30f0eea100a03ec8d700f93d764ae8947082e254a3ffc7ff054e0aa44b247ff8ffe24aa7a7c5911ec906e601d80a904be06e411d4f3b972a03da78fcb01018e24aa77bc2a113453b662f28024855b0ab496892cf12253af60b091229d3b016406e47338e661a9c27585910b2612bc2a787649c7b12ec8904d37904634dc7b04e2fa11e43426f4cde9172218fc5424de98c7618e453b4d49854e455a6a1c4f30d1d34de2bf85ca93eb3fcc4fa877c97430ec41d78ad8968f1abc899484f89ee1db42ec4517899e145a0afc6a7133d01565d0815f0aea01542d892a30aea049474b85b10ba640fc30c90a7081e14247fb857502ae04e42d885bd109d146e31c836c80ab01541a8851b16f921561d78b20909f44d438a85f91ee63d3c886451b80aa0d445328ba102be215448f80550eee2e840af813b0aea056c031815902320d442d6855d0a2216c42e984b900aa13c42758ce30a3620543fa8b63082e213c225485580aa0d4442a8a648a2f16b420b86390a2d29961a18b2890ab0d440af8ba1123e1db42d6855d0a2215d402a813b19c605640ad811900c6146c40a8f6d0fea21545c28355208629d48c08b628e9f299431d8b468b0b203c40a90170ffa16143a74cd98e624242576c0c708ee2bb2635c50d0e561552620c25f263930d615382b914a92f561209012978718ec97149f58ef21b7c4cfc72f07b644ca211c6150845145e2b3851682bf0d440af4865886613a495d481d818a031c4cf47d388ee031c4fa47398aba41821b6c71f02c20f0439e90c710ca219c3e9881d0e720c4417f836c9743015456e4b9d885e421259ac4cf20e12cae2b984e50ba1123e13c8677091d2c7e1c290c691233e9c448842695db063487589f48a2f145c40a8f6d0fea21547bc4add86a2258256bc67309012a5e2608f6a95270a9c07a4a7d89d61a3a524c6391bb527d6260849893e7134423b913e92c30d5c4dd492d873a060a476c56d207d23862b9843309ca11aa46bc4111fa1234e26880f89123185413c486f8f2203da42bc76d1fe5213e2178b7690871394219857322ca401a3ffc2bf16291e9605c88468e671db48c74629877a2bb223ac4ed0d1d11561218e2c86f71db482942d593ea0572106c60b0ca105e605e863282d32e3480b884e82bf01545c141538b4a02ac24041478c72133c367408b8bce17e438a4055828e015416a40898bea1a1413c405580aa16c42ba85d3123e02241cd816b2386048c04583fb021205a2045c08b0b6202248e18123023e0e6c0b592ed00aa247c3b987710aea174c2de83ff0746057c0bc81531012083405c8a9708ea020422a900d06f6069497e44758e2e195c27d809914fa10ec1bd88430aaa11d47e185df0bc61cca23ac84304f2390c635837906fe1af42d284a311c10dee99187e115ba0bcc2aa859b0715083638b84b90182004c01992e1246e18a20bcc08907364bb4045815f0b62470c09180550aea174c48f87730ee216f40c2815b0a8e04e48618179017208348de84750cae13ec1bd8a9f1dd229f48068c6b10de0aac444447582464afc886847525010dee32b84fb153e3ba4448900c82f30ffc38b85bd1f2e4c74809837b25c205e491b896082f3195c9b6415f8b62470c091839b123e1dcc2ba85d3217a02f408388d70cae3e5c0d3815f153e29f4448408b81120e6c97685b12386048c0b580550aea174c25c891f0ee61dc40bc83ff01160e8c0318093011a046497083430f4a4abc59647a596562b5c59a845312591cd63888bd682f30fec1698169a66243f2045c57502b604e40ec839b25da1c5c2d891c30246174c48f87730ee216f41f58185011627cc91b933b23ca1ac48ec864d0c8e075c10b81a51f524cf412f8241017244344718c6719a237a46c68de51b4203ac8f5865d2485022e1cd83ff02b604e42a88547238605ac29288d709f622cc2d287470116128425b408b8d5a3f04317821e811301542d885750ba612e448f87730ee216f4044808b023e0494091809f0e2e05a44f9923702f2054c0408467101205f43ff9329152e1cd405c80250d62069472188d311da238239ac7171f2e215a0bcc5b102d227cc0458123024a022448f87730ee215d42de815b257e04e439a8475212a02e47cb817888eb17942f6865282f3247c045812502f20ff402a84748e6b04e42a38123024a4a048ec87a52129)))) (q (q (q (ReplayFast.packedGroup 6 0x38629c5c13910a54e261858d90a48b491448f87710e2e3684671876d0a5e212498dcd9b0e6e0d3454d52fd92ce1c444ae4ce399c62e1a958c5b1208d49162d8852f0aea216674b885908b61c7239ac73517d12b563888b0895a72b6c50383b915a90ca61b4828b06522b4a823c135208d19ae33584a30901483e049807f0a4a22cc27d51558dea0b8255dc6970d362aea713ce27236e455472f4e279c0e389c1238df8a3d3044c7a483cd05e943860128173263517fe351912a86ef009c2ff84450a2a106c922864285ab05ac1bb82d484cf099c72e50c986e60bd2855c5b10306044601c8110a0f70f240b4506d879e100a7fcc4d30b990b9639e83bb05ca4ac483d44978d3611dc24b92328f4743241fa458d9fe2168c0d744a78aea050c2de872f07be06bc2c692fd1ff216742e98555094e41b202fc05f03a514be2ba903c8a571f6c29787a3202e14ac870502f87b2426a768c1431ead38ae09c80811ee1386e77f8e2d049639fa2c5c4bd241e162c41143ed87da40ba3bfc77f104136063af86b09a7b18b47df4d399a72344418b8dbc9a730c3c1888d1a9a471214221841889c71aec2714bf1997635641488d5089c7125427147c986c636c41af83691afd0d8e1af83631b0108be32f822e8613184401d8fc2860f42ac1f34305860a367c8f48cce860b0c14144829b1ad50c16660828519790c0e181830706120c6c1808d3c86070c141818e2b06163852181c303063a386a182cd231a4a0c146944309860e34e41848d40860f0c7c18c83071da11e3e35d8bf0819b03343c787c8a70f1efc3e5822d838a001411653859b7e37141fb8da2a703168c0ce4133819604cc0c651018ae617421e3c3c722014dfe02791e489171fe42454c5f8a22105c8938c5e8b0f13b42c350a7a5be3a5c30c81250b6615c40aa90a70d1d47fe09291fea43b371490e8daea6f734741838dae8097012c0395379994211147755377803e00440605375803a003c060537188fa12da177c6c10d8e3d0208ac2ef013e04540ab4899953e22629b7cfbd1f861844237532389aa45dc90fd21f01e94c869909322a46b18042228075246a1062114c22926db3ebc0e15369826e40e276cc1a51db23f0a245c41709154d9e6cf875f1b454d962fe8623088e1b14320535d8c02068420c87e50f754d5e6ab82431afd4a4e056823e889b01a42688c60829b05342264ea78ce208f22a6c15502b6048c2a3854d02723a9a80cc5cf20324a4a2e7c5630b9d4d263b89214a683059487b8194a67b12bc259843b01b94cee7c8801303a506ee01a81baa667013414181c48137014c102809aa647354c0fe8d5e833305940cc532183de07dc6cd53119aca341c28a8d5aa6130fac1a88f54a36b19c411c51778b5613542e6458b8b6e16ac2c54d4d9a9a0c4c7235171876645da871c4dd22e141560b283cf027a0e6c8e18e79024e04423aac72f0ed5127624e849b0a62438a2c3c0d7236a16442ca84b10aa2065224fc75320aa127a29ac18d031614cc29a85870b12127c82a8754a5fb04dc0cd42938e861d92115c661052608aa977c00d00160dcc12e823d0be20bd2976c44508314bae0518228a5b716c483152438ee2100a8f9c1610752062a296c18d031614b48f9500190022e349214529899240044118528a5af005c00e80dca5ab12fc96a40af8b4202ba5ccc563173114662ad8518a56f03ec95b52a58aee4a923dec6db0f793f3633993749f970cac1bc8fcb1f9a08fa897c4bf225d40ae076902aa20b16cc882488f8822223a844c0bb2111400e25d9002a59f0adc55552bf8e0a1c6a2bdc3c90af52c0e0638b028b6b031c0628afe8af72e3496792be8a53031c26485b50b9e15fc2bd8529031643ac9a252d1815a3a72967c0c525ad0a761d882a7018a0a72885c0c7099216d42e683a310461dac5c688010d22442a965c0cb125146a62ac830f062242da816c4c920011f7626d85608b6b13242e69001104506265c690170ea21d4c2c481888a5f0ed43ed87dd0b6a405c81691a90a5d4afe80b8b8d079214bc8b052b58a0e408c2e652ad8046004409452a38c221e82950c36f06754a7e1759370a3d724540338a7a90d7143c28682f28f5348cc43580cb0f51403e26380cb0d3247ac0c64f618b522f6a2b2c565025e0f1c3939169201e15fc7b052918032007c20880dd096140064008b8d018e06340c5853320014a3e097818c9a6f0d5c1a189a482d3403c09785630e3e05a469b4a93a58e1bea1acc35b06b22632324c0c5152519163248644889f105c2274c418076310258ec3bd163915163a1816b0b820e2416a86330a8a44ca85dc5ab2176453a944c70f25be338a322c6450bf5458e2859162a50b453c5514efd89be173a753cf730b4939f677e8e7d048e3a9a941c5e50bee1c62940c6a70ef949ee3888b3290ab0ea442a526d8196256a930c507163548869308b5ca217488488552458fca20d2885c4c92215490e06392428da30adc3685243a2164886299849ca29f05848a752118b7e48a4825c5fb1efa412a8f9c57f0b91444e23b80c7222547ae3d38b8d100e208c908514f818a453a8aec4ef22b9470621c8838a357191423651a5a5e62ea28ccc2e9022d171e31c85c6a3271c4428b50478a8e04e48234ae78d362b9a8c5c4390aa945be2d59320a23314fc88c4583899e) (ReplayFast.packedGroup 6 0x10c429bc2411aa600d4282d1b102fa368418b8d0c893707649ae86051a16197c12381a318260904113828d051e0a2c173840d0936190441a87e508321214218831f020e366224dc6b70d8a126c1078d591aba359c08283f722a9126e6608d9f1b2a36649b38c868863083c65d8031020a43da206c24118a600ec8d8817d18ce0c5c62842e78c0a102c024939b106620d441b87b90bba001c3f2878b038e14146918601083601cc038813105ce1c9433d84830abe046c07a87910f2e2004218849b0b02103429b539b8092181432186410cf618043f187eb0f721e340e3834b00e54d766858247049a304c33b8241227e364c01d939b03b2083c108820318b636dc6b68fdb051a330c9abc0a526ad3f6e3118445005618149ae81a10cf63f6a9cdc67718264e5489f539984823e5a9cbc2411079342e6098d511a1635fc99283111b19342e9928d8d02fa342a9cac2411c21342e18b8d0aa72718448a55391806a3e5a9c6c2411cb9304e1258677182a0c4c6095389887a43fa9abc0fd01814c96120931b8c36452a932c7e51036106433d8640a27f35446b0824d1aad305660a8255227d30566c482491b71304e0be8d0a980f379439b8dda980b37b439b8de098074d1c34648558be21a3218fcc050482304c9328c03180e21540c0817b063e3edc346485590aa09149ab431f83020c7a603cc0704862ff218fc17d063e34341218d06863f184c60a8da1063e354a809c43d012d3056120868b02fa4c9430a861304864c444ae8c1518a600c48094c1581e23052809c24102fa4c9430a861304864c444ae868b0182029465d80ef182b35743758d669807304c9328241180a300c6bd8d51049e35fc0be818102f6342c7db868d0c260c7c6c64c13a3363016120931b180a30546098d89048a090c6dc8d6102fa060401d8d19202603048d8801b1bca4e341858daa980b09041298251048e35446028d7f180600ec0be81810182404c00d91b1271a4e246be538d86ea1c2c17a53899a160c2c6c6531b848235ec6ce8c09180e092c1268d531b2600ec0c080c12026006c0be8d0d00764c6c8a591b10bc6368417a9388a63705f4686803b06ea46c46c8830b1b41409e069908690db1c74212449d8f5621b43d38807018e1a5424e438583160e1481351438c12106c8a1819ea5db016407052c98062025a894d1290a314ace6ca83fd1b614ac603384c501e5491681d8554a43f1cbc19d50b38d3642ca907c2a707e946f609285711ff945c67c28019003e03828b7c71f22e144a640788011c79441621e841709a2449c6e3418b818a0f240c550f9a43e1732855c3b322dd411e30986848cdb19b42404fb1923e3b361578776892f16ac25e84969d0b05941cd83cf215538ce886815a990f12a43584c198c363ec41c148218356069c19946018c024bb2330c1710e860f741c4422d8c4a1984147822c8bb71ee43e08f890bb62082589c71f0ea529c67428445190d24de0fc886b888a38ca42acd7b1b2609246a947ff8c161a12387c86b1e921c2c2d244a781263dc2252c13921f10abe2ba8937123e1db415788550ffe16c429784a5094e2912252c967094a2d6c1c78b12894b2eec5f485c10e8612943458a71159a1c5c33d8de4894b1d0c0b5818512ce17044968b17024a031438b8cd118321292157c93710aa0abc14f852f0972247c3b8876d0b621c3c96f92fd1d9a05ac8418743141e0b84496839d162e048c062933101ea0e243c883db171a141c59e4ecd90aa1c3c96f89370ffe3b3450784a7894e0cf459e4ecd8ffe24dc38792df16b60e3c42a92fd162705848188b1694e30494882493786a21ffa459c50d05e921562978109055d1ffe2e2891f0ee22e1c5b68055144605940d78a648e072e1c2a6cb6d00aa288a15ec13b0676056c0ac803380a600ca158c13703290abe15882af0a9a247c3b8876d170a24ec1558aea856b0af453a42b1855e247c3b88739170d0abe157854d123e1db43ff42af855e153448f876d017a2a8c1548351158d0abe2a682b50542247c3b6835116250ab61568aaf055e29c415b890a855f0abc15889368a9b1704381931b271e21542a688b31d9a02ac24085f520193b3642a81770b821c0c98d891f0ee216c49c9817d208e338a459c57500fe49122a6c575248a153403fc13900fe056a2a6c5c10aea1c0c98d852f09da139442a817d271e247c3b88ce30eda49142d88ecd259222cc2a690478eb20fb2766c17d0b82483c29283ed201a1d7c3ac80a5096e150c05348558aea21540ac492d82d624b242ac5c10e064c6c48f877119c604dc09d8855026e151c2ba924522521704381931b271e247c3b685b10a5e17140538ecd01764bf482391bd1981411e5079391018a2c5a766c1350aea44a42d88ecd208e179c0d285f50a4a151c2d880a70a5e42f427280c10d0a4e340bd82788e0716c429785751d2e49f409292df23ce481c9be85f90e064ac49595393980e16929c8ca0f0e2201545d848558eb21d0c42a538f91c623c298dc7171b41283e5228a038e2228f242acd95074b21541d28a0f074e280a1d2c3a5075a2812335c5c10eae029c33585a4a48b491448f87710eda4c6a9c6c54722c6411c05385a50bea120298dc57502aa049438b81231b42338c0ad855126364dbc18a8d52a637195c98d406f8fd61e340374e198b82)) (q (ReplayFast.packedGroup 6 0x6fe56685c5114e229481281bf13fd1e36562856323fe0e6c56187170e2242dc1878dbc8a6b14d4553478b8a7e40223c2c4d5156d051e21784bb05521a640a387851eed1e263f78ac28a0b0d44566429d95a215ec55141bf80aa2ada0c6c7cd0f562abc39783db133e1a4428289ff018a0ec414e818d037e04ac19d450587b62abc84d85048d130d0c56645358a0e2a8a24ec69f055e2b4434f8ab1093a2abc34485b1246e42f484985350b6242f43c489fe8a6b14bc25c8ac9124a14d455f449d8d1214bc25c85b1246e42f448f85c50f761efc3e289ff0f1a1e2c24e8ebd15520154555478b8f162aca3c6c2af0f1a2ae23e2c13721360fe411847bf8b8a21cc43887bf204a2402344c7c521262b240b585b1246e42f4849852f055e247c2ba85bd0d121f8c55791c3073647fc345871702464ddc9ba80c1263a02ac3f290fd07f62a8c92082ab1576367a3f2c13b23020f347b88f970712116c233859b0e8e187c66c904a8fc70fac3914535876a14d2344c52f0b6248dc85e9093055e247c55c8ac10f1a1a2455747c5a17a24923dfc91d00aa248a3ddc5c521262b1c55a88a11146015481289fa8f1b0abc2e288ab11522b3c812805514011e2e2e2889f113a2af4812805513f11e2609b8f850742474409190f68e4b38ac8f24723a1263ec229ac695093a031c29a469f8d3e265a344c2bf1546490417086891b3d1a7e1ab8acc8d3b14c486a468989262aec34c8aca8c8715a4814453787be4caa0c7c12f018a14dc0c74601834e069410c40778ab6105c25d842f00ed17766b881f71a9d16062f5873105ea0cda203c2d9080d14de5ca90e28a270f342014505869e265a099c3c3026513e67258ce5051a397a270c4172005126e28785090b3a39e2218c0410849106e610810c86ef139c89543758bd61952118c165268200e40c141a3818e400443740cd95a20f7c4ff40758d3644a2036c6630db21a22016d33d01c5009e12086771826068c89f817d1a0e01d41d0802706de1032013c6771826068c89f824100ea0e841ae8d0b048e354c0168d5b02fa341c0c08c0117fa197c20d8375220603a408280fd0212314c65d8bf11aba01140a78027014603341188d630f8a0ddc3c4806c8837304c0d18677227e05f4683840d85fa355203acc13034619dc89f8d0b048e01d46a940cd81460a5424a80cd04610dde0ec820105ba1b746af41a3805a068c9cb8241007646c46e6817d062e344a0d1c02d1a160934120883d1b6501c6310864110661ee414781a0805b00b460980711abe068c1bb406f808a00ac30284431a4603b403743779a0e0bf46aa8fc7044f0c5c6b241a382fa4d72003c1a3014601140034071805a4d74023817d048200ec8d88ddf062e345a023c241272500b69ae817d005a11149ae8d0b048e304c0238d0718a2099c68640479826342c038802d26ba11042228d5d0482091c6a980470e4a359a0dac6f50ef901c6016844526ba342c1239325062e36841338c66808f04140848c60805b4d7468582471826011c01681b51aa500b6023935d036a00b2025c1ed1fb500b6023863726ba10546858c130482012c6a78071005a2fc41fb82db020a04246298d5d08da080491c402d8c6e089c0e9862f0059089e20a80090026014c06081091aba11b42428aee805b00b40388cbb1ac6089c2428d5d02120b7c173c6f51acd089e30284190c421ae432f87e30fda1a7c7af8d670e9612541fe87770dea357203ac3fd1acd01c605280fd1d3a0b6c8268c208097342c32f82470346304c311804b00e2314c0f6849b1fb63e24113828f05cd01c60258c131a1604140188623048207ac24d8f8921ee32ea025cc1326ba00b60168642808f4d746858c13008e00ac01686430096083c206404b848e14dc62c4047a6ba342c1238c130482011c6a9803b0a09011e023862326ba09040388c131a16091c9ae80470096188c2c08045018618840ec86050482358c03a84191a4619ec6ae86e302120b841fb8bf1162901d63f5878d00e6053c321404b8c42188c302804b0b0201d465d8d4f1ac603f402c91e5092612a46ae86c5090a348c7cd880d09c217146b383fd0dc21df203ac623048201c6101803b236235dc0be83171a11012e31182411aa633046b581a50076029402c91b11b420c5c17f914b1a1a36442f281130049011e0ec935d1a16091c6098241008e354c29b803b081a46c46d0873706ee05f4686404780e210c41208047040632f401d9356808f304c03884310b0207649ae86051a16197c12381a3048232ec6a780fd00b2479402384190fd220dc32086b71ace0ff41704047892632ec5fd8bff0c0a102c242867b02fa35743208d07095220cc41a8837029e358c3f685dd0fca1e2c03a804b0d3a106c03980f50e46144c02388190f2101c60ec849b26ba18142058d0b048e068c60980a31f1201c44198835106e1f943c5841b09f216040228073000e046c30082030c8705f4683460182fa342227cc1d91a16091c6098d531ad60c7c10280e909f23162038c1d90c0a090432186410cf61b1420c87eb0f1a01c46a9803b23621cdc6d0407183b21604022807101d218046b38d5d0e4b0ff48aa460184061cdc01d91b11aed16062c08c550406314a2c0c209041e353a24dc6050f7649943df443183b2126c7ed935d1a16091c6098241081a) (ReplayFast.packedGroup 6 0x40243b988cc87b30f6420385410022008c2a585b124fa174c27b81290022007c49680c08a97152c1f588db0be617b43558777117237aa2a5c887080e154c2f985ed07ba43b4899876d0d5d101e443905111e2221c2e188090ada15cc2ab83d911b63d6c1d185b71106237c46088b72372234447a850302621a6c217879d10ce2c4a1ecc8870b8604dc1ec84070a9615d480888088a97075c4734407910e420c1ecc88703ae024446185b10aea174c0b281370aea007c00c819501c2040488a42f3900a219c1ec41d7910e173c0eb88cf0fca075e04888c7079e007c00c91db01c20f3c2a590110b8a23c400885f7004617943f1928305e6238c95684070fd60b641ff839903ad101e1e788db0be617b487784070d6a22e47a247eb8be617b45a387748fc720ac2a0927c8ea7024446345cf8122221c46385cf11ea23c446d871f11aa233485588b68e9b1a6c1d987528b9f171446d840f0822235425e90510a82154c87790350efa1a4436f86db222211a446845a7804e36722c5c1fd03ee31ba285c6950e4e1d3227fc63d20e910163768dd887af05c48ea4091812223c21e9c73d21c90dae38f85630e7a4bfa146c28d07ae4262146d02111450246453840501221dcc829869f26ed075e7d487c48123239c0488563080a0f4c28584ff114e1dbc60d835d004617dc17b8daf02c2061446d85f3003e17b400c823f01ce075c6c78cd31af20dac146858b1161142e048840507a6229c285835d0be617dc011801f09fe0f5411f82f52439142e3b784ff910623d41e08168880b23ac46d8405098e02441e985cf10462e3444193070be617dc2f685e5188d101620288e6892f18e44684405914e02441e984050ee223d438f906b1105101643885f70bca1c4c2d89185123630121e9c8a7119e02440c288db003e006406f840f1d2e4a0c9c7887f06bf031c6684091910e024445388db003e006482688ab06be101416c80e103320f4c1eb8496880b41340b285c306ba142c20285a7153a16cc27f45a787ae4c02202c405209a05942e1835d0a162a743f185a70b66275c47a871f1182239c46a83bb2491125e3f188c111ce235447a83bb092d15e673a8e63049e37ea1afc8a702ca170c1ae850b0b622f1454e4091914e0d7428580910b7a16c44438bc51141024644388a7003e006482688ab012215e41eb927d03320d7c27f83ff05a6038227fc5f70bca1c4c1ae802305ee00441cf8fa9255a1f121afc5e50bda194c453857910320f5c81c809106ba008c2fb904d05ee103c00880190fd602548ec84ff127e21d47848f251dae0d7c789839f1dd921d66f48bc3111d1fae40c809124fa1faa40cc5f30bca1a123f5c5e50bda194c2fb8713017a3c4c60345798bda15e42f28653012217dc3ba927d0e2630122bcc8a7209a170c1ae80230bee0bdc0b2850b0eea2a742bc82d3030210222bcd04d11b613f440c857910ee37622bcc8bd11d21fac43a4091914e41341ae80110be6007c2f685e50032150481c8f850d56075c070890105a624742bc8091042e1dd47328fa8923b150481c81650b86142c48e490182ca170c2858901123b16cc54e4901a50617942f68653209a17cc3ba8685271e3cfc4d348ab914e233c3f248a986b6220a43bc4c9098e21da453c8cd06a223c2452c3471181228e09b88089143059454e489f8286066a44ece7f1d52091c77f45238a4646cc94b487382c23f42438c56d24f920f61ef8ff102864e0240cc019003e206241bc5591edd0d8e6d883631b4d1fae07488db0be6007c2f6801907a6032434d86b501c2075c3f5418782c2061a40cc0e103311f163e282ff24311fae676832519b91f9609b91708fc71cf447a47dd8e7a1a543a847cd8b7a16c40b591628f8b486417e92868377084c0dd47bf982a44fa3d8c65d0c0e19f43d8923c8f770e6c1c1478d8d064bea3c4c61b257d1e162a090088e6716c42eb469f873e4d3a24cc42f082e11dc838907709310f4e1e98b1706862b62344cc7103ca37c21c3c387047617c4179453583de393a282c1d71481130e43488071c7910b6311822887b310bc261869523fa436214ec4171d5d0336066869e837f1db4399418d89ee1a3a066c505037e2b1414e8aaf031a27fc5668535085a0f640669019155914d60df8ac50d121e14492442d831a426c4ff429d831a41344ff418d885a06fc5628689124a3d644118b8d0a6a06fc3c48aad031a1e34566418d885a06fc5628689124a3d644178823053a06345514789885a06fc5628689124a3d643df8822885b1a2449281bf158a2b0c28485710f7627fc55b84d522ee208c5c688010f8a2ab43c48abf205a031c23b9345085a47fc55783af076a2a9c70c8ad08f1306fc5628689124a1eec4ff8ab722ee208c5618789156215c428487cd15a23d4c553813b203a1cac2b88125240d1f3634489250f7627fc0df8ac5156e45dc4118b8d158615c43c48ab10866142470c85348f8b06fc5628689124a1eec4ff8ab722ee208c4008b8d09aa16ac5618789156215c428481611ffe443c8898ad1154e2afc2198e188f7f2e3494247bba37a2b0a3c4c689124a06fc56287dd10462e348de89ff0f1241a48ff917b154d1e265578acd024a0d1c8338aa68d132b343448ab1037e2b14452878925e62ada344c577011e44b4282c689154d06fe0df8505155d))) (q (q (ReplayFast.packedGroup 6 0x4dec3078d2a909f3a9c2d247c98c62468c3e642238446090c3e447d79a9a0c5418b8d2a847b17842f1909d04791f261898d2d049634d23e3cd2f1a5a094468f448988ee12223decddb1b9611046e9478980060ffa3b5c0a9047617848a5473f82d60e22349c3d5115517762ee81eb03ba357a28ec06713dd10b612c91f487971cfc380876a833708ac28e819b1a7200347ec400380060f2c1e683f7059208ac216851d1a722a142d987888a3b08ac8f491950bc644e452d442d925a09a48ca8a5a8797000c1fb838585920a2a161d215123e04a2148c16107090a2e115828b14b62104542428b8f9208ae1458da504560c341888d55109e36b2145c2fb05fe0be417e8dbd1aae213c688422b9b4a0c3c687419b9a722c44542417181b23da2026c3831fae0e22001c19b05860ff400191d32022013412b83831fb2298a026c19b0006404416183fd02e22a1412c90fc8007066c16183fd14c6299c54280030a3a1c5a001c25912260b2416183fd0336298c5338a85232a0c843c08ac506ba0b34167824100060c346a882911a9e0a2c4848a57149e135c6ae804d1976407c4cf8d6314ba08ac349936c809b0a2c9758faf00990a46161819b1226299c12082c906ba0ff45628a63150a1e048ca832100060c346a8842d19760a441e5442d859a02e474e43cb8586066c4898a6704820b241ae83fd158a298c5428781232a0c84001830d059e295c1668909149e135c6ae89eb116e35446008bfd022640fc1f58cbb25d6031c3e38a510fae0f2c3a5842d02d60e242cf84b7017202fc7ce442d8c5e128c4fc8f7d2705000e6bf8d571b6618240cf87ad0f8208ac6dd87bd1b6e000c6b68ec719860a4497540038516000c2164a85950a355c1898d10950b0c341878d0694cf0ff453182571831298e1348a5ba0820c441868d649227066c16183fd04b20e0a433c8671226134c487486789be1354542419b84d2066a3e4c7c91a723e640068b108f9300fc8e285e31f850d8e1b187c910ce0d846be43858e7a0e120cdc2c9158e299c531819b14b60ef44fb4a6394c60edc52d4ac785860ff456245819c3e160418a83131dc2210469f4ac59b620c346ac45819c3e0bec76542c3873e100a0cdd1d30286066c16185811f7d2b0e0428154958307d40fd8e0c957f03248594abd8eee175a508c13702ad23b64119176889f424422748bd8d761b0c6ce43c385f60bfc72343a5874a22f447683b707862852476cb1d1421218e94b886311d91f3e3e78c61199203ac6cc47cf8f9e03bc0788c488f9f31640768cc08ecf1dac37087668f87180c0fc8f46858b091c075827f0f9e1f0c16249d78b3e164c8ad85d28f371e6c4eb85590abe277255dc6230efd2ae640691c52319219e3e48da48d4f3b8c76983691cfd152e2a58d908c1f0bf470e460d8822024443380dd0d4e12da290c60f0c1a148255bc34116792ad62b1855917b5063e1de818e956715bc8fb4ab18ae247da459c50f11652abe22d90be955b30fc39b8c4295571b5c9164aa9840a496a553c5470a72056a551c6eb0d092a763119332948300dc9374a018c060784311864093ff10f404e4297850a42520e0c6eb0a010136026829703811f6629c93268d4305f4012817b022d138e076848509c51896312924b0fb21a824fdcfa7109e14824fcc5df0bc21ab24d3c0a51d39265e26d84df1721255e284931281bb006400f80dc927f20341b787c4924b249426b84d31281249649e84df171d24762c884ae8c3f09c4134861e901b20346188d25062a3502480c01500360372406cc31061a0c446944073a4ba01ca2ddc37d0d650dfe0e08faf0b750df61bf837c89c7228c2218f9b101a138a137c26f05c123a678f80c524d921be153857b018a21ba471c4451959236e3749328919f029407f84a925d920c62fe86211062437432048c38dc6472a295c3b50a5522f61d28ad2917300ac91a444f899e113a33fc02f0cfd01de2d68076916300bc8a148ab8276487a453c39b20d9228e3028d22906f16ac41b47cf848e1f3a450c0fb1a0117fe23e85fe813700d404d480988262022447cee90121221e9458090815f1664057487784d23b3a43ac275242d02ce0598ad690cf49dc04841cd904207322c1c5b90b05113e2ae844e905712fc8c34811897e204240cc6ed25791b4626b86d0891316b42444809a52202423f5c35122ad14b63c88797171a20a429647e58b6610aa33fc6091f92067a002c4d109ba19fa001c00500063f547a347e3807a49c48f691408f9f09fc0518c2e83d307a47b181fd03f631fa0f4c1e303d607a464947cd8f9a07740f181eb1c191f363e681ef03ee39323e6cdef03fa37ca3d4c54703291e7625e89568ea706a4005801f015a11ca355c6072479173e6ee85cf0d7a1b046ed45cf9b3a1ae46cd42c3828638c20e1c2c30f9e070a2dbc5b71aea0a046b445b7850a09ec6c5454b85f6354a194cdc31b5636241948d728a1737ac6ec86bb1bcd101e2f1908a87b341442a9903486bf0f243d44091914e024447883571105024646787530122061447888db003e006406f887f0bee17948ff871311c60d7a0ebc5732011024604888c703ae239c4439011110e05c446d84070a820f642d890090f9a174c39d874309721ddc8ea80c3118223d447586950a1621a440390ad11a90f661ec84070a82) (ReplayFast.packedGroup 6 0xffa499c0c51605242e573890b00d624ca573c06700ca29a2572c06719551a5657386970d2a2b92573cae716e530067be8c008c874334321454f89ce153c985469b8d36130406492aa980f1c445f64c0581922f621d6c3ad1425300e1f780f68f8f024406b87c7111d1e9e1208243229a355a3a6c74d0f4d30068c48388932b019c034899490631ae4418428d8b860a325c8d29b17212b2e5638f7a91870fac56544e38056138a081c1031185126e2c7849a914707b49b247c380521f0a2ffc02b1145165e27385fe815f165c057448b8b5a122a288c51122092ffe21e8c5e80e307b403842d5873a0b5251ac613180524de22389368a9f153c39590de8c4b125414d8624900f19543e6474d900e2f621d6c3ad141516d62da8a09019228d2261c69b09861d325fec34f13c921965ec9073256108d6351823510c92fee2df873123152f6623b8bd885e7104420982f2839305140e4833897e302442778ac697b312ec8604bcb8766282a3eec7dd019912f625e8bcb21e92f5e34d84c324652f4628490431f712f2e88b85cc978712c404844998ab612ec24c4bbf869e25fa5d1c69522512d3e1d882a10f452d2e1d983ab14092cfe2bd8ad896170a842d34aa1827201e40ad4a599e9e2caa02fc5550c62017a514c67b1775245620b8a28857310bc25d9084854b0a9415382b914b10a9649482a51229248e49182a705662a82491c9290542248a3b3c72f0e860f6c3b345159a2236cc28a8dbc8ed31cbc1ef877d0ed12c166728ea51cbd154e87783dd0aa6434a57ec30904f11836209860c8be317ac2f846af819248c22f8c5f10d5d2a6603384c501ed27ee2d5856325e9219623e8674905715dc0478864900b09c46f345af8b5e1ac47a047c98cf603320c7c161031d16be3e485af177e1a5c57e47dd8cf62f5a3e4cb0b17b116be34d86951609160e2f785f50d5d114e26e845289ff137c95a449f874e483a1ebd25b02a90f4e28390231df90f1e3f0845485e712dc048418987921a5c0c442cd871e0584818414d953219ec544410b81660df2067c68f09da16bc83193491a8605345d28bed17d22eec5e680cf13ca15a40858b3d0e4e160a085c5af20c62fa49a48bed17761a3c2768bcd1a862e9442f880710d2042c522901116b6439c58b410b8d1e12e46a18ba50b5e418c5f484ed179a4d245f68bbb10be20143f989e502162a6c4038869059a4b645ad42cd87821f72085c56900d613fa067c5af20c605345f4934917da2eec34784ed179a350c5d2808b110e15b428485bd019e29141e38b3d23e204ec89692a913f601e4085884915361f240e987cc829b15b40a6835506ae0d0c54489cf25522cba0a6c3d30b5e418c6a1856d26921a3c25c84ed05e605345e1849f1056195c1eb82cd0d62173a32cc65917a21a6458d46598d2e308a1ebcd430b5e418c2b693490d1e12e427682f3029a0f4c24f882b0cae2f0c44385c5019a2e4402a865913ee04241eb482b8b5e418c9a488870d1e13b46a185c517224b6402a91b9148e28ac51b8a131302159c2c1c1310b05127e2d790631a8615b49a4868f097213b417991ff02990f5e33d933487a716bc8318d430ada4d2434784b909da0bcc0a685c517d62ee438f83d300aa290a1e9c5af20c62ee434784ed179611dc6a18ba3085e4d245f5901107ae2cec58a80c30d360f1424f42f38b5e418c9a4868f09da12e46a182f317d62e8c5dc8bcb0e3e1cf4217847721f61a6c58a42f39a86022c2d790632692221c34784ed0ada17141e982f3177a20ac4f491bd10c70154523482ba692350c2b685af0d1e418c276888701160f4c1798bbd0b8a015459f8a4685e70d5c17943d38d1e13b425c93491a8617145d48b93172e1a541e98869100e0d0c8568b2d0186489402a8a2a85e718e42b3836d05e6033c4e7882b13a9022e2f3808b10c50bce518882b146d05365ae8b4b16b22d3c5a6871f0ace18e4179912f085e160c3f9814d135d2f0e2b693432086218a59fd04d17860d0459f4bc386862d025c8d05507360f3c81f4b8f8d4a47025a3c7cd03d200d47e24561899a158258ecca11c5a07e477c4acd95860332181c5e70bf21c540d281ab06052b2e3f5834f069a2642389c7130f8915e63f58f54878715e41e1824915950f0e5668e2286eb0f0c70e83151db90bc617885e306e92c4e1638df6953b02ec0478577212e1fbc96e42c785fa088a141c283058e2a72577c0490c46473256bcc8d04923202569c53d0a7e18d2144ce7b051233823e3c4130f8d14d60ee853495a32b4470981fb18f12b460fa81ef19292b362bc82451c152b2e73a82431d3d2b265648acb0492093c6bd4acb9aa609146a84ac99aae35fc1218d9288ab4c5456484551d512b268c882451c252b1e2088413095e0242561ce2715862b1c12282531bfd2b1e707824d1be92b0e71391b704aa399a455c4af219e454425847c788222b0c04842238f8e088c4558d20958b0a0c724470d8bf21cac01282ed0e19242670189091c252b0e27784b0867738c419d81132249299e7cb90c71585298e26784170919295e0138a5d14ae367252ec0271b11295e1218d60816308dc88380b1032929462b185c893df00d41028f9693d70c5c75641bd847208dc2f081bc847b08f49778fa892273b5417f8f0e9213090c1238e4491571f1c1238d268c1f)) (q (ReplayFast.packedGroup 6 0xd0459e904d18610ade1fc85c521360adc17290a717620db602a8a3c85cb0adc1fc909b073604542e282e501260d54544805513ed0b96388855d06da01541728b4c86db28c428b8a2a85cb01541b6863917250ade1fc909b073e03341cd83fd022a0e345ad8967148a0adc1e0816105ca2cf483491f102761c5c08f8e311d5a27bc18a8e0882570d5c5b5411593960454218812b1f622582218c11513962e1a08ac12b0b8a0fe41cd8771073e12740678491022a10c44be496980aa2ef2218c5c508623b44567891386ae1532218d0bd12d104565f68be9217a04547688acf13ca2e945dd80cd16b62f6c522867b082e0f0463284311e0d045608a83bb956e279208ac7170aea04545dd80cd16b62cf433d83bb122512761fc89e1093925f69708ed1159e0d5c4be4983930601544e849e186ae17144f08ed1159e15324f0cdef269925a61a18dca893b04ac5f4812b09220e7c1fe8969087a127451491e312cd25a609583f907360ff43b8839f092227f44b4812b07f20e6c1fe8771073e12444fe838d156e3b444f049fd93fa2794567c575225927f64f2909b12ce2eec066867b13f927864b389e1148925a64b48ba7159e019c15b8c5893c3382c03389e1185e2d22705cc5d18b20f04967451b938626bc28d89809a6f34dc7aa4c3197d22d6c4b38a4518622fb24fecdc323c627f26ffd03b1ead362e6c58b889beb178491f91c6989331245c5448b8782122a624cc49144537ce6c480ff033137be0be8154954b433c8ed49fd93fa2a9456749e1856e27826f4c3a714192786033849c92fb25f44f04ddd8e961dda4e5cdab07d604ac7d843a184820e824bec97d00aa272a6edc5ad152d372e5968b2f23262cca6d8d00b067a2cea2a7ca4300aa2ee22a6c9cf00aa260220ec41d0a9d04ae0958773170e04ac3b98db10aea44542a64db182561dcc4b0479f89d62bac1d1879e89c316b4270448b877e281a095c3510eda1dcc5f68dab0a5e1c8c2ba84b909ee13ac5d28bbb12ce2f3423b842f0256291488d92b901862f6c5ec848b100536ae1a88bfc82570ed4576812b02b5369e2ba91149b230d5c4f4486390c62ef26c5ca2500aa2dba62fcc5f12e536262d88f570a82174a2a6c5c50a9935f62d890a90ba535d66ba84b4927324e45b084d116d535d6259853d11f716442e948f791f623da6b4cf1b1c6a092c7434991a3d626426a6c99514fd243626a890c992f325c6a64b718bbe2dc26b1c61704ea1a326acc79d12bd2dc62f4868c88e7130426a8b7087c703ec9bf430784ca3502119c1a908e60c1c11983e29a9b3bb464c84451dc92f0e20884131785350e00991789a8302a482e4d1184f606820edcd1103b6392a672c4d514d5323610386111a811c0638092e8960b097c93341ff83fe2c120f8c1f11c0e32340fc8ea099bb33746728c8c9a8318b43294d3f8c5e4cea69ac2410475214e125885299cb339474f42898512364a451c6ab23be228a697c43d0a01214e2ed87ad0d5513e6028885284ff09fc27c4d2d806a2c42688c1db1a22381a147ce551cea0a3c778492589ba249216ec2dd017a0b8a694c61d00863f0c1658fa89a4f38a41258e7a931b243c53b80671319293614a8a4c992f349c7738447192d349e22084431935349626884d514f132766388c9d0496320a68bcd171ddd0d4e3f588c306a626e2691c1cf03a2004c9344d218bc21f92149c765052646d268fc8e91415345e73a824b1c45344e5dd8ba517b612645e64d1183be3232672c0ed19c908ce119903a8473090411c4d0d8b864912562d03b1f09067681d819c84ff09fc670827b19b509fe13f8ac48c4f189c308865499bb337464c80ef1895342e10c862f25c90a261448cc2903320641104741908e0ce231ac53d0a7e18d43a04cf7818e126232ec65d0c491a260788db4845b1f041164297852e0a147da428981d6316a0ffc289050209fc67b41f183e231c40ff8e2483e307cc0f88c9a83b71a240f881db18f9124e2498d09887a13ea33fc4410cfd340621e842699db477c9274cdd81e203ac6784cd98cde1f9a16fc10505bd32b622380708fcf09648b5478f8f1e00bc3f384189403097c3194943809e250a141c65f04f645f49c341c58d960a0a000c1f304f6180c3118a01106620d43dc87af038a00047a3467f890a19fa26cc4d9132f13544cb479d8f3a253a643c27b0c46190440d9386990302f411d4c7f8d7249325dfc241263d250e080809889b313642698942927b090434544d9929e136449e49b38c2a43fa193c327214925d61a88bbe92db0904060493580624cfa493d3791df119c6338929291f3133c4a6406991f226cc03489888a3b14744ba806912d91476032851c9207240c49380c5019624d2481c903143a03245034c79a1a22a5251dc4f51539245651789151475317e4da8055137123ee47e805511f531464ce8055134118ee31d800298930f041da8b42928b254420b894498873f347a547c997c21f245db497b939225ec02a89dc8653009c1944c31856e30be1e092b2984719c43a4479f8d362dda321c0271a3115a603385690fe61e7c3214c19804e36e2170c24105c120660189108841b08845618819041930569c88f97007e055242ac5e310a9304e4f1867b139d1f463e889e496e72e1433d8b6c889f113c28c4b03a48e100a573c399079a) (ReplayFast.packedGroup 6 0x16a45d8494fa5c6253a4fdc8ff13d227944d789df139e1c7c4fd4a89824a3fdc5444925924a28fa54ed2e317712a269528f72947b473c5f14a2f9b6a1b2c6db474f83b21d3a514c5c512f9260e4c189e6940715cc95d49fd83a2073c2f58fce93e328fc5db805517c526fe63c89f0936325ac83d892a91db15ec476442d873210b48e14913803e004c005801b122525965098055165d2586483893580aa254a492c055176d248e5f68b1717d22cf43939158911f03744474913a07e4382469cb2f125e42ec56c489f8af62b7a3a7c63f0e9d21ce63d85ca90c7172c4118b8d10c645a49304863967e2d0242ec2cf080121668a789a2876f0c5468342358f1a08d41db48538ef63cca40bc697234d0d8678583611d151ff65d290b117751fd66d783251af116de2db90328e531ae475a46618a7e1ca48fb43b7836617ea1c3c3c5076e26c2026c38700990f661ec8aa50cc1138629d84e0852f1afc65641e583ca0a5a1a9c1d906a5000612180008fbb156c59a47dba61234da0efc1df10a51f4607489248f4717f463f42358e8e08d23cac0770ef91e1e07d89348e6b01dc80d4711820e03ec5e180bb016a2b12386c1ed15dd17de93c8a9c897b16ac25e45698bee1c322afc1d9168d14ce4d182ab11fd112e1da844a89871c7c261452b89922d9a245c4d506d50eae1d5848a88971f6c2958b8d202e15fc2be927e86f70f7c84d4225a06215fc3d1418f8482248a0a8c3df113d04760fe81e31ae104060138de680ef14cc1cf80cd0896063c299839f06f61a2c0a893490e2e0e6c08081d7123e157c112811d13c627544e189db00ee279208ec10102a214cc1cf93490e2e0dec345818f0896157c08e8be914523d0a112d0090b6216f493a893112ca1384495867b044a3a4208ec37b020214cc0eb87330b8a05449a48bc50972063c2258055147a241c5158a43148a49d431c811d173a28da2afd349123e4bf43e893490e6a19ec93a87330972075c2af8ba517b615a45e6455f978a4d248308a0e8897063c0a8853306f604045e2839b03ae247c5dc8a31139e2e4c5a68953025e49d45d7887315f5063e0c781010a6605441bd81d70e6612e49a48bc50b8a112c02a8a0f147a28ac521867b2279063e0808533073605441bd81d7178a247c0c744e18a7205748da8a26831f2ee457d8a31139e2e4c0c78b4c86f714cc0808151037e0dec39984b92692075c48f84e125fa157c4b344e18e2205440df837b0a662f14080934903ae247c27081510a664d242e2805508951c46080891f139e05442998bc50f0e05442998bc506f606fc9a48bb101c61c5c22588e90e2233423c3c357145d01de31c80768e0701544e945af80ce400a299c533170e14cc080891f17f914ce080891f15b9145e48989ba89c326044838a2b148a019c28b442390ba108c37e44318ab613820a8c10102a210c490a927520a642f45f685af0a662f6a2d7c91f13c914ce5dd811d179a2e945d18be882a305442994569823a12222afc95d137e254c7ae913b12b505460809215073e247c0a8855f20a649d4248856917621f742d74569a42a1c5c06683570e22304c7a1455f8e2e4bf46f645338a66040448f81510b8a1ce447b835b127514ce0b281010e6640242a0819501fe10c608090090ae615b489381510e2e4bf47ae8f2282a3040490a843102a2112e080891f177604044f28bdb0b62075c1cf811d0abe175c5d280cd0a3212e40338417102a13843fe8bcd091a13ac5148be8886310c4080891e8863112c2e2805502a210c4981444b977a112c0a8839b139e4c345a6444b82a21c5c080844b140637b2225c101201215041cf839b01d23d5c7c283f7220e0c7c06641518202247c08092151b562b744dc810103ae2d8403380e912722dac5bd855f082e047428c8815102e1fd43c3844b0a66054228dc5690f2a126603388d2822b13ac3994101822a040442c89fd137614bc27b8ecc822b27f442c81011512218c28d88630a5e216408081150b8a3ec439184eb0e06018c88d80c316fa2d8c5bb849916d9218e4fe8859020204542e28c5f12c2218a544c2af137506662768f14830f061c5ca819893fb2164080891386ae2e1a42cc91310b20abc4f0c5c513970d3c4bec54d13c90e761ce80cc92272164157900b26112166080877710b2040408a876d122614bc391851b155e2ef438b8ba917be105c6038dcc92c3424c172491390b21db45f6835b13d1218e080877690b321640808ddc90b321641a884f70a5e2ff204dc09b067121663a581010eee21646d5852f06a20454031909309d6146c5228967174a2eec5e68cf717b521666d5874b06a204043bb911b018614bc08a8063212613ac689851b8a5e15d42d888590229145e51e8a2b146228dc2ae84e0893b0ed45a543c1876a2f2a172c2e500324b22172d2c91a86002400b804f15890ade0628cc08333132c7fd41018b8a0fe43b9810117d206644f1834125e2153a0cccbe90b8a426c2a741018ee20fe40808bed1b222fb42e2909b10c504061fc8115056e42f4067810103320b944df839b06ae146a172c115056e041c2974199873e033408a83f9056e040406790bd07361dcc5ad8ba517b629141e08491217e2eec5149196820306640808d88856f0e7c1cd87730ee20fe42e2838d019a0adc1728913086341349af42e593ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x158c46f88eb11aa483426982a91052212c15d86cf20fa226c31b88d1251a248444140dd91ce23c42b1816901822b1c17984b90b92208c80b88eb22de23d439c80dd0ed222920b4c5a911bd030606088e682631cdc76140c181220044011801f003223c446f8ab50b52030447a871f026216245f888d50d2222dc3e392a7079205a48d38883099a20ac46841318182237c00187750b1223ac2f985e50d0e02442078f1311aa3c8426984171e6213a446840c191be16a455a8003019a03042c488eb11e222dc78988d50546171c90684d311a220a4098884b0d99162600193768183000c04880110826104400f915d0181153616480cc8a67110465343918722231a292c2551c2514861e791f485930b2460c44ff80ee36f227dc0c3244d0dae1b5889d1cd6093476244d9891644846d2448b85f20bfc6de4453954a1732200c67b11710f660138db91afe1e9c6c943bf9a8a0c3c77043b38766281457083b515b50ece1d983b116890ece50c83b314290e7e1d48de88733158c8ee4387a5021de21c2c3dd07b10b3e14f82cf06050dae44e824504a63a4a1a4ce1b069239141268e028693092412a8e928683098c8b5433b86763ac475c86bb1d750cee19d86c50d7e3b0219dc7291d650c0e79386c30d923cda167c6c10d963cb2164c5a7048a2972121cd67270a090c6c742bd857a093c12a8d9c857b354c1298d608523499c561428d9a9a2462145c13b06760cca0cdc189224504e6006802302261d02098c09109d22b1a001c0bd0005022604484d9128223e44af408b929e258a044c9970519000e0458139057a0e7c34f85b1209a000c5228089246e2d1c1d181308113022c826800302721a7c15e8a311486291c5058697120e0aac5228a3701c61ac406488110c7633a2001c39f02721a7c04582bd0516413444780890592066c00140898b8a0af4167869f15ce022458b8be905222d6a044c39f07fe0e8c57385c5057a0b3c34f904d0a9e015438f8afb169a114c39e8b930e1202242a642cf92d22fb2145c5c5126a259a02fcf3b251d000e145839f0936000c16485b101721a7c2de83cd02d60e6427f80bf04b209a40eb83890f761d1c174929f1cf215b429085dd065e017a15ec3d51669066e164839f027202e4045869f209a47c409d8575123e0abc2979069159e047c1fd888f0e2e2abc4248821201a38ac02982bd1c621cc4395816b0c3e3002044c39f01721a7c05f91f1230238ac08f900d1db2179c0d4808880ff15d403f900c8273066c045904d027229120cdc19b02722f8a146c7d1173e13445d941d7817e1e920cdc13912ce066c5dd88ed162d066e0cd813917da022c4b3839f10ba2fa47a8882f0f32137c9b08b16833704e4045819b0e960e7c4f2906915de3d841e68fff16b5066e09c808b073e27945f6906907aa0ffc38b82c914b60a2c12b93628273022c826839f027224942b18a9d059e10041ff904f0746066c83481d7154a0a341818a31148e282c2458a168607172c41183031ffe227a181cbbd163642ec5ae428d9256254c4b58947051a24c20cdc19b13f60c0c4119177177a05a45184303971a405c8b681692441075e1cf8139153a0b3c045904f03ad0a36266836a83af4604145419b920e26c447f41398d6e04e43ba808b07320e7c1c2413981160e7c1ea813186aa1e22045c131167a066c34f839f0b6202e4098830302ca060c05f81d70272046459d808b165a4c1459792af166504e60cd85b102620c0c5e29237027224bc56c8b2f168246e45988b21077e1a6a0ebc1d7051a26aa0ebc5b1246e075c4d5430382622cf40cd81310b8a2592098c19b0d3e04c405f8341060623bc478902513c90c0e1a48bc50e420c0c14688811106278c4d189e91386273c2998e8509ae0e1c8d743038b6248dc0eb89a313d2275418189ce869323fc43e887f2049022e438868f0116048455b84fa851b05942ba891f051a059484c911b0a5e369c81283fb0a4a250a0ebc725223504e62d892370122075c34f839f09fe3a12098c19b0d3e04e4098881712ce29141a4877117da1c9c58b89230b12435a40bc34b02710c0e1e2869a82730e7c0cd80b90d3e0d0c47788f117d2279405f85750a5e38cc25c90a71776018c5ed83031c5604e403f8ba5245e2a6c31e811920090c0e8068302877717144b0896686930e7c1a483ba86071cd41818f7289ff179c0d281a90bea40fc34283fb04f1112626f8816885b2a2480a4385870a10221ddc0030811066e0cd83bb03364d7a203d1cf166e0d044ee419b833610b422484ff147a0e7c164844907fe0e8c2038aa5156a2fb44b38b5b167a2eec39392f4880f158c224839f05920ffc1d191b9080e0d0c5a08b21166616a497a8b2e90c72f7c8d28bbc89ff28f49b4839f085a0b24204876f10c63d845228967167a2c5c27f8be890c74da40cd85630686284c4698b20885b0e7c145819ba3fe4a6c0cd82c9160627c4552842d156a218c5098343148910b64b38407868624ba0cdc39f16960b3c20387750336100a203c003059e05ac1cf91470e860f444fe8389085a095c7a484070bb92d2e1cf819b07fd2d1e4838a471456290c5058453148908fe621823e967f07a469687cc8a2738fc0fa8cb487330e642894b3580ee490a581c39925f24daa577cb0307fd2b760f58d6a956f482c5624aa58b56) (ReplayFast.packedGroup 6 0x4242fb42f18516000c06682f1049209540fa8cb30fc23222178c00303b230546af42ed80063972150c51303ee41ba145c105010908ee1228c6c810b07640018c1500f20ffc00c81d90006021400e80a9047617842f486530f9a07441e681d4810b0064001868a80f300640ec800314ce0a8200cc1d900060b6400c904f182a021403c828b05da18b40be83d685db000c0ec82d9182a4c82148c0031c21006600c8084850f49ec59e408585b207640018c15010900661cd801883ab000c14880cc839f308492c8d23021a1bac00e401985b207640018c150032021698b81cf07fd006600181d9182a0b64008800f03b205f451d815524b2006417887cc80f3073c5688011039e1024007807900060f34042906517de04ec1ea80cd24ce421c0c0817d016a1a8495b82ed02b20a1c29e87cd258e1d248e388391fda14d448441cf800603341fc81cf079a499c00e86e51bfa1f340fb81fd0656381c17c8e04839f075404781cf0bce17bc0d3880683ab0fe400181d5092202a411d85e906ee1bc42004377800608ec339866f021a1bec88392c725360ddc71580e683ab1b94375841b0f99073e047807907f2000c08381d50036073c248823b0cde2a4a0e7c6e5039e1f320eac01100f2417c054801d0dca2dc40ea87cc867f0cfc1aa8b268923000c3df80cc88270eac3148a24876f0e5453a4227876e0c4c113440d88260c4c20644139a1e0bec68343b7876e346a208c613257d103e3f588c314e510060e887cc87ef00446ff424384d2080c0db42098746000c06682430117359c1248d8e811346040a481d900061a2c0de80cd07ee1dd41ea869307fe082410582d325fa0224280808b1e523c5c7978401195d0fde8c081bd08120b4c97e80890a023cd20dec2a100060e6c0de8003019a009c00182a1263605f42489359062e34621b4c369062e0bf476d43699a960bfc69d42df80060e6c0bd42a187360a82151cb3b0cf62cba150c3f702fa0a8400182a305a6459c1fe841085470fdc0be8003019a0a8c0d6836905be103a208cf990fad103e001840f0822041493942df85be0552208c40f020a4232207c491000603340138c6513250fde00180cd06d2124452b42a389220a8c6b04391862e3802151c00306d2009c06642a189220da415183fd05410a8e00182a301990da60019266864705f43e2417b9f2602a40bd8181109d0c2e191830b06d213042648bb286d33564191c9550646131c265894c864725544a584df17550c2e5e3879d09aa2eb2179c10101990a760138dd2801f003c465829d069e220214ec5f9053a0bcc2d98ab085e717e40d285e703561c4a14ec29d0232049446e905711dd0a7614e88e4858f1d0c8b2429d80ee17e40d285e703561c548c64279801e232a0e6c0fd021235f20b4c5f50bce174c55185d4803b09e4566400f802217d40108169053a003c00e85e70bf20fe40e683fd000606940d382c70d0e1b9410c855f112a0d0c44542c782d20a741fe8003019a06a40d281ab054737dc0be82c6854305f4307429d853a000c2fc85f50bce1c543468169000603340d481a5035637dc700830b02fa088a14ec01102d217e42fa8021001e00742f383f7039a22fc0d381ab0fe905a600180cd035206ac151838305e617d40d285e705760a840b4829d0d4e38541258fab1cdd0a8600881a903560e0c2fc85f5034a0084007801d0bce0a842c081cd064622ea179c39311890a8e15d82f3000603342fc81a50bce06ac1fd82a3231a0e4c38d88e5118a47fc45383d1079a220444288f30aca22fa179c5f9034a179c0d582bb231a1c6c1fd92148577000c06685f5035206942f3868d15850a8e0d281ab1c5a0bec76942a1835206ac1c181a71d9639b44568e50853b05a400180cd072606a40d58383034a0da42c04169800603341c981a9034a06ac73682fb1bf102e605c80cc81bb16c403b91d0817b02f406640c18bbe480a048c011035245ca011c43b01aa4b0200cc01100f202147b98018803f087c951821680334b14843401191e202442078011119a3a5c45440118022024443888e68023024493e856f11a200442b088d48023024493e856f11a2103c74b88830006033447880110be6008c00f85ed0bca006441180c11182413495380dd11ea08ec306802711d61a1c3288a4881bb405c4788fe1116d0306048840f1d2e220c1a588f08123024406080dd24ea247c00880190b622cac04b85e50bda05a432888eb053a0a841518067196a125c47842a381ba024406085b116562342150c0dd0182247c441429d8122030406e927510fd05a604880c109d61ccc06ec0c1012217cc06e816912363c742728809158e3f046c4416981821794048884311a2037446a840f11e2237c94c88ea81bb1794060809109d62b1c36d884301ba237c46a88d1017a144443f40dd81ba03042f28091082617cc20880cd0d1a05a427588ab158e1b8458588b682d317942f9868d019a03741f580c100ee024420984111e261ddc9bb84ed158e22dc3af82a1112e16c42a283911d45037606088cd000603743b98771110e4dda06ec0c1012249d42c488cc8183030446688b7018202442078413082223c406e88df11aa1ce443f82a702d212dc5e18d47218a1b8c14e88d082d3030447388f10e7221fc46a84d5054e05a406190f881bb037434888e711e2)) (q (ReplayFast.packedGroup 6 0x1dc1a789dc85ab0f3416a818500ee27c216ac34f07ea27a42e08509067a0fac03b89ab133e3fcc1ce85b30efa268c16a87670daa2c2a1fac38d076a112c1fa8ef70739183e7db861508010f361a8834f1359049e03b8b52822f045c012405b824e14240e582a300b60aea112c2a7044908ce0b285c31f9a255c3388195028608ca0f6c5fd0c4607b4320433b86760f3475582451d010f3612983cc86773b7c73882471d350c0e1068194859f0cec16786c70605090630886fa82f709040bd423d848208f21c2c241070905d6120817483af090442a40cd83ae033211ac2350199183648980cc8bf7090460a4003800603322fcc24121ed0136120804c89c3090427045f7848234fa2f9c24124e50a4e12082928bdf09046a04233846603322f6c2410f9117ae1208fe68bd3201406645e584823eb22eecafd0199173612088aa8a47090429140b1848202c22e4c24113dd171e1209266855b0904156428b851603322d3c241146901b6120806c84630904118448f891e03322c4c2412295160649680cc8acb09048aa4561848246d22afc24122a1156e12091b08a9f2244066454d8482261a2a2c241263914d6120925e8a6309047d145138482486a282c241219d14061208f9089df09048d944cb8482432a263c241213d12ee12087a0896f09047ee4497848218ca240c2411f2910c61208f8c885b09047c1427584ea03320d8c1b1019910761208fa884ef09dc066427384e6033212fc25f0199098e13180cc84d309a4066426d84da0332138c2710199099613280cc817f02fc066425d84ba033212bc2570199096612c80cc836f09040db42db84820b6a11bc241046d106e34080cc85a30b4406642cb85960332200c2410d1906ce0d980cc87f31a0c066415d8482057205bc0b70199062e58f818a829712ec20b85ad0a0610c47b587f70ff6416c409814b0a310fa68d4920e87af3ec43be43d5801e05221e8c4c10d3614c455f43cd849a39821c9c24504a63a32179c00305e508b63dc822c857b05fc9c1407f857a36e46ab82511b250046008807e86ef00448134371802210b20ebc01103ad08d6008823486db0044905433780221072119c01104650bc600886348577004468642a380222b120cec01103390a2e008878c810f0044043422b802238ca106c011207507fe0088b9083ab004432241d180224842088c0110221073e008910c8397004483f41c98022211a0b9c01102e506660089088829f00448a4414d802242ba0a4c011201904c6008872c824b00447b940cf80223df2044c0111efd01be00885fa804b00440124019811201bc2e2801912fa0d5c5dd4089824a022403780cf217a449c96d85c50006033433d84cf0262105c0a487f1029a18e43ee842f00aa1a2c0cc8a36829b02240928003019a19ec09881490fe2105c26780cf217a449c96d8019029a279c0a78bcf09da1a2c78a414f882e156c2678003019a19ec244814f20e1053600180cd0cf60524401885f082e133c00180cd0cf6033c85e912725b61a2c0cc8bcc82931fe45314131819e2f6c03780cf0b8a0db2092d0bd172601bc85e8a2b0b8a015485e8ba481134b6c5f485c525b6153c037cdf3079e073406e80d3209a42f496d807700061a2c15d81d50e2238443d085df0a09008e1158a5b232a2a1200fc37106de2c4a00cc0110262047c0079087029204c4092801f00062a8429c853b0e2e05dc0bf801923363edc34685e3157100660a48019003e0754098800f0046007c00187a101123052011c1490032004c00f8003019a08dc9ad806f1585006609881250e2e052400f80190006033416982d9182a008c7f38ab880471c5c011414982fa04c600787ef0006447c60a80858e2e089a00fc003073647fc00f911f182a1c5c406401f873647fc0078085003e1c5c00182d3182a0b643458019019a008e0a68e42803f00448ff871707361024827800f023e05ac001936b016a05fc843905f15422a9c29d815d003e30540e7801d00463edc240870f2319007e0088003001e047c1cd936b016a417c553817f210e2a8429d815d23fe28ec0a48b9907fe0f441d18409209e05ac94d80cd003e072c02c820d021a3d3425c84ef09021f6439d8130829300441cd800f023247fc9b58a3b17c61ff45ed413193e246e4552886110c5022600885e3011a446488f811f238a02240e490868113004488f883f02fa4c5c987876f07d101be00880032296186c3088617034a02d43f7911d010a033407481bd00de01e40a48155201a30541698089043e016409881ff1cfa2b5458b4131837a4dac00180cd02620e4c5ad4131800603340e88131048a4b32098c1311d71074600180cd06860a8a0a4c1bd00f2000c8a58617019a04141644085802215d481e8aa1020e425a03cc0030ed501be00180790c6601ba03cc00305a63052037c0030d1606f42a6401980220bc4007828b00f2021400c81d90292000c06680fd021238446df83fb2232055401c80b50fde17dc08f886d221a403471986570a7a0f5403081d1066e47147cc8fe7035a390c6388e2319aa01bc71041d183a2177c2f5871915710bc60ec80031c220214084800f0bee0ddc1788019000603341c983cd07ab0214084852f051601e400c800302aa0a840bf83fb0a8a1dd21e6c74f169218f45ab43778032076432b8085001e) (ReplayFast.packedGroup 6 0xb9404d85c5046215321afc5c506b61902118c71f0d360d6c47b418f82d601dc80a8717141e3342073c0e701360fac0e682e502d601dc0c7852f21261cd42759015001e08c2152c5b512b24b2c482423181c6048c436831f017200441528d97198223a448a418f81ce1cec04d83eb039a0b9403b85c5031e13ac071835f0b6a33041f98cc2831f0fac0e682e5013617142a683c101ce1cec0c7835f0b6a08c4153864114122bfc097928f0d3a2bb2118c0e30b6a339c2608bcc831f0fac0e682e5013617142a683c101ce1d143a3859f0e7605ac2d88077046248a427084b30d221b543a8801d10d206943cb81d10912063c4be896709322e92270d22925ae4b4c0e885f909130fac145801d03660d4a073c59f0e76026c1f581cd05ca15342e286ed0dc21bd429783c1091214f42b9856d095e449c07180e706be16d46648cc7090a3332244c6f520790d7e47b8959120a0d7c49440e780aa28dc5158bd71415026e03b85b1039a02ec27b903d0a7a05ac0c1868f017a42040948113013602441c5859f13ae225c36a82c88137420404d82d71185026e03b83eb0e96073417285b102d6060c05a80bd0b7a13dc81e853902ba122434780bb210204a4089908f01ce1c5c2a0853f217a043404d918c85cb01d480890810fb507362d8874b00ee16f42ab80dd02ca01d42c380bd09ee073481e84e10a7206341bb8df505c9155e4f0874b0a5e420437a80750aad157619e82868aaf0fac03b83e507d915361a88bba89130f9c87e42e580ee16f425d8ac31f6e10020c6c5e7034a17d42008ac28217063408542b986b625f2118c43309d612c425786db1142401a03ac0750462157484982b186a22e9203ac2310aba01d4119c35112cd01d6085814b0eda08c42ae80dd023208cc29784eb06a22eec5ed8bed179a01d458b4233821608c42ae909305ca0d444f28bbb0b5a2f6a0cbc00f02ca0ac48d682a28217052c3b6823101ba00e42d8909300ee16f42b6868f09d61bac37a800f0222065c4b6805b0216153c00e8701252d042e284810b0465065e03b80b90152153400e414b846215742d892151d06052c0cb835b13b5065e0a582310aba424c15c894721262e4c0b285b10baa15040cb83a3231e424c244871f172e1a6c57a44898b623a0c84989c321262ea4849858d068a2cb215cc5b101ba00e48498e8305ca485421282b9239216c47419255139d0ae64a985b10baa15047c280c301ba463c08c8519101e20045ec895a8297037401c85b10baa15047c285f90186424c74182e50bae12e42ab918f242a04642c2868b0b5e254447e895910f221ec20b814b05721224894913b0dfe20ea345d093174916be2d79255139916be28c880f10022f644e985ad80ce2ffa2c2c95d13b22e6c5d88865178108c62d8807700061dcc3c282308abb2e1c49d80dd0aba161438f8b6d11962df4088879f0d1d16165c58b7d0eda48522aec93b212615742c28b6317162db40df82af0b5a105c5bb85af137516168498b630e3e24ec06e8119212619445b688cb0b5a146420b811107461612343cad718dd1a0607486811a3d1a0e327820f1a5211b21afc12f06bd1a064748c3a8cff3dd440e896e8ce701840124069921601a21c0c381184519c65b784d116c9194e5d884d116bd19465b684d116c514762c8913683ef157c280933c812307dc056809109d601dc2de852f0b62173428e85a1017a24043478e788c8b194458c451d8b7a13ac0fb80ad0b62173412c851c8c77194c257451d8b7a13ac0fb80ad0b62173404888a1017a3104968933d231e13ac36d821b153e1a3c2e290070a5e02f448b851d224e19141538c910c76324c2208c8e8b9b157c0ae85430b9907de27581f70abe125c25941f783ee195e27586538a7a40f20fbc4eb096207dc27588fa8ca325a450646458b8a1904211c357162d07de27580910b8a15cc2b6857503ee02f4320835712522be45798511160d0ade15382b683ef13ac25a84230db61b54370856d0ae602f462081f68c8736646ce84851b2d07de03b91270c8607dc6cc83f31b69190e6cb83f31b6507de3218d531b3a366c0fb867e8c870a9c7ae442389d6024493a84230b8a15d4320856d0ae60d5c4948af915e62c1c03384d1082e436c658464198a225ba211c0910aea17144be84eb012249d412c856d0ae601dc211835b0c8219141f982a70c863baa322cceb1d5e0314321c94512b919064828915054e3aba048c4eb00ee16f42d88d7d01ba174c05680db00721a3c29c815d01221c5c12f863d8226463228ec51d131a01544c8463b94f60d6c4c5463594d213445354241883a2efc1204633814a016401244a382e60e2a207c4a30cd90d4e1a9840e8c5318cc3148d650c670c5417d8dac8c530bfc6aa461f93d634ca309c1ef192517260918149271608aa225c22d0f590fd64fb812714e90e361cd85c6867309b4013833904da0d062c485e106810ce6136802702c310341b985c6824f049c0b0835d07d60e341a883a1162e40c405e896685ab0c5c321412785aa049c112833902fa449219cc39d02760ce48348717079a17246f743cd82fa089a19cd2a10671089619e83511679049e093838d079a2d6c498856315be0ec411243cd87d61ce45ad42d5879a0b541a783f506a227621fac3f5073a0e342ac85a9169e0d3c4d143f586a2))) (q (q (ReplayFast.packedGroup 6 0x39a412682f901723a6400885c9065a0cfa0e1c52f1f6213dc1b8872325721c5c03b8403123e1bac24883cf09d601d4253828503fe070a142c2531bc9070e1b88fb10e464ae438b80770806247c29786eb092213ac36f84f700ea1adc15780b900223c440198d0519be0f9c0fe8621050a0c840e144a78aea32dc1158253017112460d281a9003911ae7d88723055e2d8c04d8ba888ab0dc439192b90e2e13fa1b8cfb10e464ae429784f700ea0abc2e28ce3141e026c5de8c0700aa2f72172c5b100ee16f400e817701660b942d2428da5be3a5c1b8937c80d7060c8f3812480d3349420484cd12210196034809b051a01ac4a48065138910e667a848519dd10a601d85f8881329e44868a768493327429082550492322a035c28d132a01ac47f44038a5e1bd448f43ff9516134453f43fd987230ac12a8c44826304c43b243eb9c461bd4716434d9a4e138219fc33f069a0d4419e8a60867f0cfc539834314bd0bce26a80f90f2e20a48bb42f19ac205f419c429399ca29ba121c0230ac908e600180770be616c41f541b78f1606dc04f85e105e64bdc11c8002836f003c03b8409036e027c03b8243092106de0db900884874bdc0018513052506de29c800300ee17041218877007606dc17882d312da16c40538761063d0fee1c789ae87b30c14199c66f0cc60072195c09d01c6240c0348c4a863f100c01183fe85db013c01241d589f204920a7c13b03aa1c7205bc5470a72053c0ad80b70a1a126c1cd88b325d20bb419c919b06d10bb6284850f26a5053e17680b784d24e3401d85090a1e2a9c0948aa704d221dc01d919b0a1202dc214832b0672156c61e8c3f17ea2ab422289c0816f02dc284911c81ff02e401240b78a8614e407f80b710ee09a49c6846e81ff00ec284850f0a8e04a425385090a1e00ec09481a50a8614e49ca936f017202040a440b7a33600ec0d2859b0b3214342a18539063e11bc235936f0c9e18440a782070b12097c33a833301fe02dc2ab43338666472c25480dd01c50cce05c8556863f150c29c81bb08d2041c18f8273065716742c78182863f310418f43298bea100213bc63d101908ee23692710fc610dc0cc42098d0e093c11d8c6e813f1f84104919b013d08263f0919b04ee0822185c2b9043d0826104840284ef09dc8cd83cc85eb08042c5409f8046027c001818f88aa0f6204fc04d04ee0f32026c02314ae000a011c023009a0fec1fe818e8047013404f83fd05ea000c2e382d319b2267c01142f587fa027c02682d900064d6c3df404d813e0ff4001804d06521dbc99487be83ef12c425984390dc21ab2026c3fd0006171c026800301520c2c2af8cd905ea07dc37a92e70be61282185c00306521dbc17a809f07fa0cac3f0830a86570fec00183fd06521dbc04f87bf000617ac9b191f915710ca604f83fd0652000c24887e70b8e05ac054842d0abe49ac4ab91d714b50c2e27e830b0ac10ca617a86ed0ee90bd63b9809f07fa16c40019329065612420ffc68111d2241a04fc09f00762efc001409f8522080c2bf83fb07fa000c04f81ff266e10c419441ff85220b4c001848900060a4410183fb0666027c2bf83fd266e0bd42f18588813f0a44101820f07f6000c277803f013e0ccc7cf8113225a4e5c9008128813f15fc1fd83fd0006027c0ff8382813f0fec2bf80030522080c04f83288aff000c3f385e10b1115f64338be11506135c488457b9c6e095479245619aba374c12a8db48aaf151c2a1850f0ce5150668b8541049a09546fd45419d12092471c452198da093463b451b9b1a09246b244e19d1e3bec1248e408657171c0b5832a898724cc51c80c9141912ee2af837d046f157c2b08fe9046d126633482b68913006c006896c88ab0b2422a824f048a466c6a844559af609248cd8d52827b04f422a43cf806200e40aa41ff8976178c7a4408b811636fa0c5c3c9031507260e49079004904f68cd836a809b04f48268165000607fc1e785210ea601321f5c1250305062e2bd8823242615fc2be818a878336fc6f382551acd0e060548d3486bf02cc8f7801c866f146485a8a628657060c01c854483ab165c284856f26162fec395833703aa216a193c5ab1ff105ee0bd82628273006c09c41c583ce0712182d223003907ae0f5832685cb1c2c1c042b9834e18ca11ec23d04b909de2d38276856f34d400141ab83561c14037428389a2146a118c247050507360f38c86831f006446b40e78e9a4a3a04dc09b123e039c829814b12e9039e073809b0b624164829814b123e17144be835b174a2eec03384d110de2c5a073c09b20a6052c1dd409b81ce024404d83eb039a0b942a6909302d616c403b85c5030600e499880e3031e29145058a37098628aa0c7c055162e0adc4b340e787d60734172818f148a08c40c783eb0e960734172807701ce1cfc1f3809b0b8a259c4e585750a5e44b427586f507c60ada118cb17031f07341f582e50a9a171402a8a0b07d61d2c0e682e500ee039c39f83e702d60e2c195818f0aea14bc89686df09d61bd41f18304831f17140e683eb05ca0ae2073c3eb039a0b942e280e7031e13ac29782b8831f17142a680e700aa026c1f581cd05ca063c51b8d1f0b8a153402a809b07d6073417280c9120d063e04d83eb039a0b9407185c50a9a039c02a818f07820d7c51b83eb039a) (ReplayFast.packedGroup 6 0x1492045c00d01150b560068db4831f00340c742c58dc23602160c00d078d071607781c484ff01d41dd4231801a08c473b8ce11c9239d407791a08463003413f803b03b206b432f82311caa0b041628cda8583076416a80a301de0b041a88928846300341188eed19e603bc2ed8fb2846300340d6865f0bfa188c0e682310efe10f4678854f08710b560068cdb1552312a164c00d1c523bc477a88a3193d0abe0068d6c83b700340ed42a5801a36fa14ac00d0709007e0df876d00ea007c00680e3054a33e200fc351055e007c28b426d80461dda11fc01113c50646056819106fa08fa11dc53104bd072e7d3911d039612aa0d6c00d1b7101b600680bd00da027c08280fd0212162405d800f26b6236c20082d70dda08ec334866720a6109c25981ad1cfe33e47808c971de60a5424a8af0846f003405a80bd058616241fe834904da34d411b855f085a255c15e91d710190b0e00680bd001e178416187e705ae4e543df800d020a03f408482d70bc21f9c16c9053017a1b643748615047606b473f8cf91e02325c58e8a4c835b0e541db8b8316da2d8c0d684cd1c6e24dc63042c38586178405a8c808587003409e80bc80d301a4204890f09b62a0a13bc00d04ed0ade0068db68533003401d841d0bc20e040c7427d801a0b2203ec00d1591004e00681990242004c03e4273801a0daa137c00d00fe09bc99887be84df003401c880c84db00346164267801a0f0211bc5950b3a05ac11b417d801a1efa03fc00d00fd058626b84d517c10036006817d04cd00360be816107420034139922a82c305f40068d1d02c21c5c08c800d04da466c3eb416182320e7400685b302c2149c9cb87d682c30e740b0800d0b4e0402136c39d001a05840804267800605840068101233648aa131c031014a0bb212ec10505b508e611c8f3d1e721af475f416184c60e340b0825d074105860be932502c10976133834104b9099e006837306e908e61778ec50d721b1c76441ff8bce17d43428490804f16c423a8026839714fc8984181872a2e1200cc019002101de829848880d70e545be403f8172072c03540198046000c03b8181007e007c00c84890585060603b800f003e006401d823880ef027c01185b100ee3a0c24d800300ee16f418f81810f7d07564358c60837b3cc479586c71d6d06de0db8c611e06111478441b7836e328c2238f04836f110c299418d835206320c0c4bb000505ee0de810c824f05ec73e81271d8505ee73e8253048a3a42093c24d1cd1008e0bd80a90046000c006849900fe00ec09382b682f7008c001800d031d049e2f0841c804f3e3c0c181131cf100360be800d2336089c8fd840c801b00340118003004e089c2068a5724c61c14864850f05bd009e9928181036e009c0bd400d801a05f40939325030206dc013919b02f506060c08d1b05fa36b20c0c2ff062e343a093c273001b05f40ea8267030202f40ff80bf081a049c006822722121c14559871683ab099c0be81d483ff07fc1fa826d04ce003459f826d04ce00349908b1125d2002499c426d84fa099c0be939503ab089c20691fb03a907860f08aba84cf09b40be826f04ce1e5437083a100ee1de438b91330b661982137c26f272a0f32137c7950dda09bc0be833905e20c4c68c426f8f2a1bd437086ed04ce049c0069397271a080c341817d0672378c6e187bd1ae6319414c899a84cf0e841b7817d04ce09bc19c8e1684df4c9419c836884cf1bb49ad826e83ff099c0ff428588e62da2133c12702ca06bc3ed423d9996333c35c8ccc83cf10ec0b9412783ce01dc3bc8127044b0dec112412783ce049c111c3511489079e0f38b8720d229920f3cb87251201dc5c1871716fa211408c82fd06aa089c0aa8dad14ea099c0db82051b4236346bb827b15d506f628286fa836f0dcc11e417b85aa379200fc771036d003600f800d04e605f4206404d86da0a8a00fc00d02fa011c3e2804702fa013403b90a302f60e843bc877d0b4e1b6c00f83ca82f7013403b8f64809b000c02381bd0736003419193471fd60132006cfc7001a0e6c45981e7047a05f4111817a83cf00340de802300063f1c18a400d9f8e01dc0ff828505ca0dcc1b78f650efa1bc436d86e522664a74006824103cd0c5602381e685cb0e84142cfc704fb05f413982268447088c614831317f1088e18a831717ed07fe03b877883cf05f41c88222837b1b940de41d587420dcc52b41c387461d541d240738766104c1d383ab0c8900ce01480732479004648f852f055e01dc7d8872309ee100c37584eb2572124400880330e2e0dc46208077231a0b9461b830d184d00ce2ba85b100ee16f40c192c3224a05541e781d4802301dc7d88403123e14bc37584910aea16c42de83cf0022060c961912503aa0552008c0770e464ae438b83711b7a3ec420183710e464ae438b8da10a5e3ec427b80770806247c375849103860fb436f83710e464ae438b827d079e13ac37880750aea0a1405c822b00223c4401981ff149633f40f38cde83870dc47d8872325721c5c03b8403123e14bc3758491079e449c37885750386018c22a822b08d6373419680b9088a0e4a0e1c3710e464ae438b80771b7a0dc47d8872325721c5c48f852f0de20cb41f981c31bbd0cb61b88fb10e464ae438b80770806247c29786eb092215d42de8ec31866)) (q (ReplayFast.packedGroup 6 0xd2600189988677000c51042eb8006287a11ac003140d08c60018a2283ef000c4b941e780062e220dbc003164d042e0018b80819f000c5a1405d805a01dc27580b70df61a8c03981a5021606cc0d8805d0962079c0e8405d80e600b403b84eb016e1bec35281a5021608d40d980cf037e1684500809680a3014402e821e821700b4275810b017a000c15880b7005a13ac0df827f01a206dc008863f089a2dac04d8bbc8023000c13f81bf09d600440328c6107fe026c31a41b7800609fc27581bf002201946498c4f01de32aa068c0030022027205bc4eb037e01cc0db80b70b7a00ec13480d117a906de2cf8747096207dc8bf40d189d6414c3708d7480e701cc27580d10dc2175a068c4eb1ae901ce03b84eb037e2c1406880030b8a35f403983e50675034601684eb01a2042c7d38003056206fc27585c5002202f46be809d0159042e21985731f7a11a2068d09300063e9c158802d00ee13ac37d8b050d4a06fc2e286b7002202f46be80730d1e02b41f28717155238bc30f83bf046100b627580d1005a042c13f81b7042608443e741b78c221954313862b0969042e01680d10c2213ac5c7865505ae084c086402d89d600b436d85d6805b042c27580a50d1e01d4480802d0b42000c00884028217011c05e40d18c9e0c2203bc4eb00ee1b9436985d90bae14f448e40ad80060f9403981b6812f000c1a4838305d60f9a03bc4eb00ee1cca043c0ad096501de36a86ed00ee401c27589b3010e1f841048d630cce18ea043c00300ee1b5437684eb04ea021c05280970cae12bc2c8859f0b4202fc05e801100ea1a3c0688183021610ec145908f0e2e15a221dc9a715a5042e03b86ed04ea000c00882210af1034627586d50cae23ec2574097834e481444c408789d61b546ba4077800613ac01880770daa021c0688011012d034603b86d501a20fe47b3884302162282068c4eb010e00c426585f91ecd021e07d8d7480ef13ac426843b0a3a210c0d2827510ea132c03b808701a214f42ec443b89d6179c1fc807704c6296493a84ca812f025c878843b09691476275852701f6176428e85d68a4f000c275884d1086132c138801109d6213442188190139132e29784ca896f000c3bc406b80d64e5c216406b80d64e5c3c08411830610340b3816b1f3100fe2d9803e83af16cc0bf919b081a1044113406b800616cc2d885910a4e075c25b8677127a1b6437786ed09660a941ca806b17062db48ce8b76896f149c2d984b723ae4c943f3817c896f05fc20441d78a4e075c07e842883af075c293817d01fa12dc28dd34704dd075e00185270b6624f40eb919b04b61bb498c82a502fe49c4035851b06364c42293c52505330a6403f45258fc2063a032c00300c9023e04782b084af000c16d825684130824290c46d0561024e04982b08a2f000c35888528a2b1264375800c8a27000c574450d817a01d227fc0b907ed13e605f83f689ef0ec48a944d9871e0b52158c2b109b108fe001809b047d13660018b6282bf000c7f9815f0ef903fe05f80fe85c3000c17043fd80061df415243c780061ce21e1c6e50dce0f1a104c3c307fa111c104800c88ef05ac3324089835602221e3c3c705e2110c18943bf86220efa1f0c17f02a50ca60b2819c822f049408b428580060a1426a852a863b000c5c142d980062ca2139c1a5035209cc0be42d3800615e2148c0031849004e2b7801284e7179c1944251800600444e7409f80060f8203cc4770d5d008e41b831d2161000e148809f0046000c128807904e50a4616c8023013e000c169829104cd0b06160825085b3008c00184d904ce000c26c87e10115094627b82d904a20e4a16cc2d926e513de17282d91d89138643a827c89b3008c001803b013e151408040ad815a00b2006c00d192d009e0068026899b0034517418d801a0632093c00d024d07fe00681fe807f003401f434d801a0d3225dc00d22691246006849087b300341ec4209801a08221f5c00d07d50cae006832a86670034199428d801a0a32255c00d0ac10926006824886bf00341af44a7801a3372251c00d0a81126e00684a2893300344934495801a1cfa19dc00d06750b1e00682c6891f003426c448b801a122a1dfc00d077d12260069362851f00341474475801a18320f8c00d03e10a26006828888e70034698446b801a1a2222ac00d183111160068514887300342ee442d801a296a1e1c00d07850d8e0068362884f003424d441d801a123a204c00d1a710fb600683ec8807003473c43fd801a37f2182c00d06090666006819887eb003480a4089801a02221e7c00d1be10f360068e568797003467743c7801a3baa1e0c00d1ce50eee0068db28757003472943a7801a3b921d2c00d193d0e860068f00873b00346dd439b801a39621c9c00d1c590e460068df8871b00346ab401d801a00721c5c00d1b490e260068c0a870b00346064183801a060a1c1c00d07110e060068c9a86fb00346de4373801a388a1b8c00d19310dbe0068c7c86d700346c94369801a316a1a4c00d07150d060068382867f003473a4339801a3382196c00d1afd0c8e0068e7e863f00346414317801a312a18ac00d19850c4e0068ef285ff003477c42fd801a396a178c00d19410bbe0068ed285db003467c42e5801a3aa216fc00d1dc5094612881ac827b003409e42d984a6) (ReplayFast.packedGroup 6 0xe8402486230bfa038c165813d0f4601c441983230f72071c0f5832505be131c177413d80d61262071c1ad05e21adc16d82690f620faa014c10905ae0b4407481270d6e003424080e305fe0bc417e83130726111c30180290e19038e16b80d4803f007c16b80d520a5007e00f8072805b0dbc1d283710cba0c5a00fc01f024e1bd4006843d1f4e087400c8352803f02340088127003216c40a5905901c60ac409e8fa7043a0cac04d801f005a130c18b413d8932049e37982a481af17246f640d3896e12ea068c72f04d902765e89270800303540698875011a0dac1c680010512035c1b4846b00521bac1568265065a027415b86031fbe1eb43db87b90fda206c68882af206e0e743608281249e124c7af409d81aa034c1b5808d00020da423586eb055a099419680bf01ae21d41c68f8b0776067c3d6889324ae0e7411682ae80030354069836b011a0004372809d062a03bc42482d4813b1b9401883d7267d000606880d500020ac404e80b700320702068c0d500020eec43a838d056e180c069836b01a210f409388b1033e1edc40d924f073a198c36a813d208e111209ec6d5070a0e2406a817702fe04f43358a8f080648dc7c0413d85aa43cc2be412781a617bc08a4001856e00c443a838d01a60dac04689b314820c1c21e845b065a0b54266800101de0abc18a81a7051a4cfa06ac0d5017a045409387e100fd049e05e80bb27310456270807c81f71814242882d0bfd03961e084e30671035e43a81db24ae07c206ac109020a02ec05a80bd05ba0e141c486ed0de611540ae800d1a421f9a069c2db04e103461c681f3056d02de16a83bb08820ada058c3c30a290036236800d0561011e05a80d3016e034405d83f705460ddc07e80d70e2205341068199017a011c8cd85e500f9011e058911d0b12011c2ef85e108da1ad41588241059e060400640b18a1e170c1af801d032202c41bc817f02d9034613980bc816f003c1bb850f016a02ec15180fd01ae1c440a6820d07ee034c0cc80bd052a171c0b281af0b8602dc3ac80d10b1210c42f083e1022d034605e801d26b61b949388208816f02d405d82a301fa02f414a85c7027902be13482db09020424082846d056202bc05b84431b9102de13482db02123742057c26905b6041463140ada0464782041c0830561029e0b281830b260f74163829508ea13e2048c691097902361198584810f10cc158407b8ae60ac202dc0dd0b6216f4284856d242a1d643ae80a700b501de88082b080cb12dc1524027806a2d54554401189d601dc008802700ca09fc03d903d02f202f429e855f095d01ee082801c80cb0194039d09305610196074843d00e60244032854480e7009c008807709d6007426582cb01a1019607480750b8a150c02ec0550461009e0df84eb0b7a1714013809114fa017403280190b6205e413f807500e601ec2f582b10ace019c630862109a2189c21f85030b2a0efc2dc871f025e03948b0407b8562187c293851303ce0cec03380c507922fcc6268ca5015e16ea039c02700ba05e413f8073003201941588027012213ac3158ae50a3901ce02e84eb0db61cca032ca7d09d610cc2b988e1007a4aea02ec02709d616f42d8805d017a40f42e689d7144d01762d884eb004e01d404385a1003229f40c18d75211e1282013c4eb0d1e13ac0139127007a10cc50140278e2e004403b801d004e0b4408a86e10de6238415881bf09d6171400c80b9017e01d499e80ad0b3e125413b8129127d00b600c8064804f2384158801100ee09240088077003a13ac13784a301fa111c2218d750dba35a2008c5b1034a01dc0df84eb0b7a1714016802700ba01cc13486fb00ea1a8c05784ad094222844d38057200e072c15880ad02d607440d981e9002101ce05e805d804e00b427581a500ee017406a803b01fa03ec3479093224e05ec0928183056213bc03d800c80bb10a4013c02d09d6069403b8073016e1bec351805d004e09fc01d8a010be614bc4b6817308fe3fd46a181d11f4e129c30d852300f7049c1ca85c8804f0974016807709d602dc37d8073037e00ec0d28a01021a161c046807b02e6174c29e84b10b3e126c04b802684bb4e5402ec50d00b9000e001825c8303000c0c042b580060ad20e1c00303850cae001832a8527000c149462b80061942313c0030ce11886001865286a7000c1a941b5800606d21ebc00307ad0ab600182ac876f000c1db44138006104a1d9c00307650e1e00183868c3f000c49c461180063122095c0030255183600187da8bf3000c6c545eb8006317a16ec00305b917760018b728bb7000c34a45d980062af22ebc0031f4917260018ce28b6b000c94445af800627d22d6c00314dd169e00188ae8b3b000c44642db80060b6a171c00305c5166e0018b6e8b33000c535459780062d9a2cac003143516460018b6a8b1f000c591458d80062da22c5c00311911616001893a8aff000c5ba457980062de22bac003143915a60018b7e8acb000c592456180061df22adc00316ed155e0018b848a9f000c5be454580062e1a2a1c00316d9150600189ec8a73000c5364533800629d2295c0031369149e00189b88a3b000c4dd44b5800626da259c0031349113600189bc8877000c4c4440380061dea1ffc00317150f9600183e487cf000c57543bf80062b8a1c1c0031495)))) (q (q (q (ReplayFast.packedGroup 6 0x3bc1848dd107e60a4a077c5b100f6174a05dc309056d02d62988253056d014e43a863704fe014c05d80bd016a140408a40bb806a21d431b827f017604542fb82530a0a0acc16a82af038a0c5205dc25f065a36141f980f101de0a4c62b8107197d014e01a88750c6e09fc1238029017a014c05d8d6f07e603c4077829318aa32f4083c0190f0d02ee763862f0175014e16a82af01de3b1c18a40298cbe00a201ac03503b2041c08a80530871004e00988bd1b3e1b246f1405383b221d40294159933e033a083c10700a504d6230864280a7014c09a8d6b03de353a09ac1e303ba354a08ec13502b1041e01a81d90475014e0ec8035061200d431681d900a6354c0fa925b18b102ee92d808d8f9e0232029c1d900a602ec03f405383b200d469e862d017a496c0f78108806b041c01a8d9b0402014c62c4035a642076443a8034820f047456e8d9a80a7009c990403583b207f499081fb03c6318c6b8805303a600d4317827f020e18bc13f8053181e304404a8099038e18c409d925884ff0b3c37d801e84870d8c1a080ce831f0004152417d8b6205f203bc5b10eda01da067c18f019d01de0bf8076831f09fc0c741c98e5e17040e44037806e090a0bec07b02f9063e4d7818f00322d4a0c7c281135d052608f814901fe02a4086818e8503003c1468717051e0a04204428f801e0a345a842818232415c5ad408f8162023c0ab427f86b62d6a139c00f051906861168087046d0666165801e82fb06042e9401f8aae066413f8b3b034209cc201855702fa40bc00f82a484ff0cf42ab42738aae36c40be426f894a0f5212ec07b2011064639e83d082fb155c0c88b59148605f41668b14832306440d0833d167615847f941a18342155a074c0e920250266074809884af03a4684425581d234ba04ac0e90129093e074896c849b03a427e40df81d2037a070c0e901c1092e07489fe849303a4171410d81d20b6a046c10d01190826104808c811f023c04640bd817a02320fcc4ed011903f607e808c820f041c04640b5816a0232023c0470119000e001808c82f305e415b417782ee0b52013c205004d00a63638028812f1d1404b413983f2228a016c559005900860108138820b041412c414b829609c203ac04700e9026621e8098848710f4212424188e20ac211bc469056108ce20f82b0845b139c158422b88b20ac2106c45b0561082627482b08407117415841f388a20ac20f8c64f056107ae32382b083d3108415841db8c9a0ac20eac4630561074623382b0839b115c15841c788ca0ac20e1c45f0561020604082b0838315bc15841bf886e0ac20d7c435056104460078110834f003c115417d82fa2fa20c8c5570322068600c8199869e278a0c8cbe117d2290c5f5817d03162c5209fc13f2331063635b856083030ac4279808c82ff13c4158417d878e02320bdc24f1ab505e66af824f1b3505de6ae824f1b31041608285ee82eb0e542c64173872a00320aec4e50561053606389f301ce202c1f887991531049e008876d179d01c60e180708213354c62980eb1975039663391bf1b410356186830f1a5502ee3f08114816315dc15840af9b4637643658de080db0bd4560861318e9004e6e98dd50d7a3662001c06d0dea1bcc37086ed05a20b5c07e80d5000602bc0d48fd30fce178400940af80da1bb416882d70dc21bcc37a80fd01aa000c240817c8007000c23682b101ca02ec0dc80b1015d0396001846d056204240dc80af14e20934072410988da0ac42bd80e504aa0752072c8e31e2902ee05d8447088231cc12a8ca8817702ec12a8e351c7631d42718cd6817732cc2218f1a8163111c2208ca9049a3212009c0bb02d643fc21587e50026060a036c237058601b2038c611093a0e7c1d9402d8b5242e200fc38f16b100360358071005a21dc006810905c201c4016806b10ee0034084801f05b500b6038802d19b202c436e84550c1605d2058c071005a01ac00681090dc60b82016c07100d600b4006810901621f8428d87e6805b01c4016812705c100b603880fd021202c40a681d904161f840d680e5005a0e9435d837081cb02c40388109029a1f9c32d87e1035a082c0ec80fd00d60e7407283a707960eac35d8624829b035415240e5835a03f408482d509c60c52058c0e5016201c417080b126b503961c68071035a0d34125832301ca042412140e5835a092c038806b04920c8c006833f0de6039407e82e0827b03a417040b180d601c437786e90019007e0ec8203003d01c614c80b124e214244d9803d127a063409e80710fc61b943278531058101c614c80b1136613d4038413d8c2a1f942a48437024a183a071c46f056102c614c813d26b604f414c80b1056213d48d580e3237600347f782c0827b04f414c8071127a0a620a5c6e7127901c63758070827b023416a836901e20daa071c00d237614c2038c08d05ca0bc416080eb08520bb2034c2bf056900a612385fd0399007e093802900e2003400f82db272e087200fc127003e00a403882a50dda06b437086b70596038c16a843d00d1038e071836f07020e943d18833045a096418f40e381c60e6c1e687a3106a1ebc13486ab079d038e15b81ed106620d43dc87af03421aac071828f04ae0dca071c5fd04d209641648297072101c601481270d6e12e437a86ef0dc60bfc17882fd035a) (ReplayFast.packedGroup 6 0x13445db40138ac20012000c0ef006a00140128013005e005400b804b0002014c0b080210dca04d2029c0ef052602fc05c8a8309be132400f8a810db62a1c565835904c602c40d3404b800a00940f88083003e058404684df00b2163410b83ed15ee097c2eb85b6805f004c0778025005e07c400f81610093137c2c68351176900be00980ef006a0094149802f00420d445434021811a009401a829307da000400284d502c21b944df8a950c86064c1ad820302b6263a009c013004200bc007804901620d4a024c0ff0a4200fc997911d04ed00be05f8095001e0524058811d01fd0086009800101de009401a8293017e02e400b8021009e020415189bf09aa0d645434021837e00546cd8c09004a02342908c590572015c3f18d6b0396367409c8d52802702fc009801501060c2c046401380261804010911d038200fa010c0ef004a14840498021003e058426f858d069e2722010c0130a420814049860101fe143c05f812504ea09fc12f81b301de02e400280250042068411b803f050a19b42a88549035e0fb43af802f23ae06ac044811726960af2017c4090226123a010c53f03821c5c20480210c19004e30080ef004a088404180ff00260e346af8d530d960fcc00f828504ee00bc0d081c10e2d00be0e1803f265d004e05f86010442020c09280ff043203bc13b801304ca09fc1ec8fbb005e0ba43c0807f0a9500be685813f07b1004e00e81d7061a060c08982fb071500160128733054a00146d1801300020124017805304ea0c346b3402f9b4603c46348035042611846b384bb1b9e067c304802f0f6a1fa4025841903e20582025c4d109b61632024c005002602f2002c0050092000c9944049800a000c00f80b30179001602582711bce012c02482a5004a09a412c8d671b1e197c0028c6901f60c6c6e78ded0f02022a002c04b04d2359c05c8049003e0b2c152800519a622843c383e304de022e18c8d1c800b379c02582591b1e197c1348d670c0e012400f8025011637ac37b8fe508c21f2c6e78783000a02ba045c6dd24a637840f08d788093012c39980250d6e137426f84d70116379c3628de104d2359c3038049042a0922024c2691ace163463480ed19a63f8c6bc90c300922ed41ad8032811709c4025c733004a012c00f84df011502ce2858cd90201022e49e85ed1bcd012e39982a5004a012c26884db02e9012e045804b00d60414290408b8202466c04540af8c0e12143c7404b8026000c374810d0422099a009c0131b450096012804a81431224067403b807a00dc68085e70519009601d802501420a74202826a814309a4012cd990026009413a8dd318c200040d880350076361416a80a1040e35bc13d804906220c3c17c8dd71a2a36a4420919506ba0c841bf40a1811a366400082d5043e0ae418782f9208a3452012cd99002600040d88035034a00ec6c282d5040a084c6b78dd104f6188c188830f05f2375c68a8da9022621048ca835d064208a405080a3004a013c664403b807602ca025cd5d061a0b5201dc04b0152096412d80fd095600ec127404b999202cc057804a81670b546cc801304be0c346ae404b84b2012c7d087e10955012e12c8d6f0fc2374c255887721d23744630804b00d6371a057c7e104b233642558dd51f420a6c6b7407f8026099413f8333060a00c4000808300a602bc1c3807e815f1d0c25b407f816606a409280a9004a143c05782370a7601fa057c0b30a1e152403fc2bd027e342a029c0af0dfa007a009c52500a6000413e80a90a02004c13f81f1003d014e00080b500a601f403f8669127a100432580ba80a70a6405a82610c2e00ec68080b7048a014a05bcd830882110c6c3853518ad02d616a817704a609146e982611b09014e05b85350019000602980b500fa01fc334840100a602d40bb807f0002182c05dc61502f202dc220817a816b000401a80bd016a136c07982a70b3a02ea079ca4f11121444529828d049641244c240b5816a0a9c61a8a4f0d1e144452940b58b5a166434785110a710006029803501de0004083801d016a0a9c0798115149e135452a411589b2033a079c2a7149e295426a82d51aba0fbc6e08379060236a205ac053020e124401a80b5017e02e400080ef0b5a166414991771aba374c41786070f3204541ae8383031e03cc06180c5054615020c7c03501de0a4c16a923d0f661f541cb4115806a03bc2d68053000202d42cc9177105e1e644118b8d05260454083801d092202fc05c80cf031e332407986b304fe375469e81e51add063e06182a30a82453c1c1411580a601a40004107806a02d4029800101de19dc1328107003e0afc15585ad0b320a4c19385ab1aba361441287f9083a123423c847b1d2a067a083c035031e02d405f805300020fe408392710fca0454067838f0a6504562c0851f0859041e0838d5d1bb2371c37286d5033e18246e88ced1ba9041e0778293054e30d426a8a4e816b014c000803501de05dc1598292800300d405e807f05820edc0004053806a21d402981ad1ba60fcc05a80ef052602f40dc8114816b21d46e980b5017a13442cc40b590ea14c424087bc80a7069401a8053016a02f4298848104a602da05ac0b505aa0fcc05dc5990a2214e4146843b0496412205ac6c909a2136c262801f150600445404053806a014c05a80bd0176)) (q (ReplayFast.packedGroup 6 0x25c2036c00324a219fc660808b19a500f601e8351134100f600f8003006e13541a889cc806f0ec400180c50a5a192200fc00b12f5004600589df0006273c8bb8823171a21644c0400b803e000c00c806d00ea171400585eb047e260c03b84c5007a0044928867f19f5002e2e28037001601f402a8bbd0136150a03ec07d0136151203ecbed0017007c0018037018e01b400c8075002201dc01e84c500ce32c40058cfa806f01d4518806d003e000c2608024803f01b403a80110b8a000c03e80890aea28b404d801f14721344033803d109a32c451980371e3102260088bcd00fa00442e2805506b6165a03ec01900ea00442e289790e06271a036c06d00ea004451b806d0b8a03f402a8011179901b6036807d003201d44ba406d811210bc03e809b0b8a000c06380fd0fa601540a6880b0f5647cc1d7801913ce01b44d440fd84a20d3c03ec01900fa04ac295407d802201f42e2807501f901f60448075000601f44f98c05046901f6044801900ea1714405879900fa17ac0018067228901f603a8230800702f403e87e100060a6203ec00304fa000c8cd807c81ff03ec17540fd8aea01542bf40fb8b1a015408540ad8a3a08c4056930681e706fc07140138d6e004a01ac35d006903c635b825481db1adc1b340538d6e095a00fc053003d01de03b801e81d71adc12640cf8342007a053c0a7019d03a635b8516812f025c06740e58d6e0ff206fc15f019d036635b81fe81a3053c00f409b8136007a066c6b70b0501d603a801e81831adc1eb40bb8d6e24f205bc6b7191902d635b82dc81671adc2ee40af8d6e176a04fc6b717a1027635b85d8812b0d7494940838d6e1ffa039c6b71b0101c681780ce80db007c42b80ce80a316bc06740498d6e4ca2021c335019d01067f980ce807f1d0c067403d8eda007a017c16b019d006e35b826c802b0d741f2400b809e03a400580de800300540e680170b6217540bf800104da005400b815d039a16c42ea80dd022201040b280b9003616f40f984270051000601f8015039a005c2d885d5017206040ae817f0b7a08ac0f98001008600f4060932d0a1200ba01ec03d003d010e021801e807f00540e680170b62175405c817f030205742de81f3041a0004028935504e201b42848bd10b4601240ff803f01060594038807281070514068855480e7494404f807280a305ac04e404386be173c1ec86b1018205ac3ab8957265900f63409251047900be2d885d5017216f42c186b10be2103c1628cd90eb61d5c2aa85a5019a11dc12140298eb21d740a985f50575006e00c8017800210b400b85b30002147c2084017802e000438b803d044e09dc0944017a65a179c2f180b9007a1c5c00a820d039a073c0ab912d1e92005c0008028802f005c05e8015041a0004116932d24a2186400d82e70211006e02886f506e9005e0008015002e4cb430c81e90bce178400d84ff005e18a200dc015017a010c00d932d03d2020c11680c30972105414f82cb01ea1e4c3cb87f91052114c5468a831bb62a42041c5e702ca02e4181402f803a0de4182401b817a09349968165002a179c0f4801b0a8e143c1b681948037158400a81e90c32179c2f1820d02ca005c05e822b03e60734000802f010627e441e8553012a006c17b8374812b0aec3b1819c8107000400a81cd041a07cc11580bd002e158430c81e9005e179c0b28171060500be2f385e309520db406c802f0576092404187d71e920dd2041c21d06620cbc088816c80a30a2418d80e4802f005c0288015045a1582028c05124e10166331937080a309c400a82330a12005c116801f0b7e185402180bd0456083400082650b664d4402880590572059c7dc4059843601a47358ebf192a384c7278ec908961f0a00bc03d24de142405e8001002a0734106822b049a1bbc375803d24de4d4492885c3083602942d98165237a03840a9801700b23de410d870705161cc416940739b2a31740758cc480db49c400e4051815e040c36b801c809318545554043817a0054115820d0002010c0008015041a08ac036404383b2092437a82a0805315841ba401580024e2430c842c80033ef4021861d1a0209d412f826900021adc0f880150dfa48ec01780bd26a2233c0248d8f1bce37840148d7880933b1475f8e6b192a393c0f685fd0cbe20d440f867c802b3ef430e80431a0200040f880b9017a09d40ec81a5009201cc00a822d0dbe0a8c3408ccb199e20c4666401584d2005405e40499f7a18740218d01000207c4134911d03820694024923b007e016410f404983e207040d2803f037e020c120400180a215840288001003e09a405e8275047201240578094809301240de40af8952093204ac0510002007c05e8275015e02cc04a804924763cc2059c6c70d923cac67f923b01d632d2057c051003e09a405e80491d6e48ec9048c94812b340c0758cb880a318740218d0101de18747de8043223a340413a8269003e00040e081a503e64854136803f00a23e1c3ad85ce800318740218d01045609a400080bc8093135c02440038006007a046c3db019d022e37a801e811305fc00f4081a11e46b407040118022007a03fc6b70491015e2e9802509ba01ea029c07b0b6201d403b809b0ba228e402a812680971adc09e403587f61472017c2390df2007a010c49704f90056012800109b6) (ReplayFast.packedGroup 6 0xd2c2b240178216005c01f85c500ba151200bc03f0b6216f40b280dd0072044400d807920121d640408f85002e151c2a880ab0051020601f80dd0222006c03c90090ebe1d7402385bd014a03847bc8c170ab600bc1f3407981ba00e402380190ada020200dc0470b62026400d805304b900fe0858079008e03fc01f82d90ab608c40688823171a04cc1f34079863a042c2ad80d11046200403c83e680d30434085403f80160ffc2ad8069007e03ec28e80310a8a0f9c2b5812f01220ef4020403f801600fc2bc900b0ae900fe085803f0462011c80580eb052203a2034c08f0126040c04f837b096e0194148804700fe01a4764409f86760d542a04093821603b4012c03d0049023e08580fb0076047408580fb007603c4007828d01f604ec04781190a8a153c2da884480ef02c404980e280e3042c1dc90a101a1002e08f82730a9e002c00c831c8017042c005803700e2457c411901700ee0f9a005c10b008e1d2c038800b0a3a104c00c831d0b5600ec1cc854480e3027c0388047014e002c09140718016048c03840a781fa03fa04fc0a7013e044c038c11f019e1514038831d07ce062c11840a78216011c0be80ff0a8a16ac01d8a5107ce08c40538822813f002c04f81238032147204fc74b096e027a067c11f063a042c2d583e705b223b439383c50462033c8de85590a9d047e005851c81fb08c407e83e681c7090400080e2813f042c01b874b01d6027c0328f32823b03b401240ad817602b46f34117821600f4001c003004904560fc802482270574077410d806e03c2085c54d0a85042600d921481e703cc07040818102065a083d201252e000c0e04105971a13da081c0b1012644b2080c0f501860c0a078c0eb0049000e078800281db03b4001405380a6000a075c0eb000501e603c800280af015c001404b8096000a03fc07f000503f60cd800281d303a400140e581ca000a06fc23d000503661e9800281af0364001406980d2000a069c33700050336066800281a30c9c00140c18182000a05dc0bb0005033e2248002818f113c00140b790e6000a05ac187000502ce05b8002815f02d400140ad8166000a053c1890005027e0578002813b027c001409b8cb2000a04cc09d000502560a380028107020c001407380e6000a048d00f00050236368800280930124001408ba55e000a044c8110005021696a800280fb45d40014077a1ce000a03ad19f000501b68c1800280d740ac00140659e1a000a028c2bf0005013e33c8002808719ec001403f897e000a01ec4cf000500ee2698002806f135c00140358c72000a018c18d000500be34c8002805b1b3c00140278552000a00dc01b0005008e01280138006137425c80ef0025007e05683e680170d5c2a2400380060d5c0058544801b0c4c04a836080170d3c001c00300160d4428e400b93ca000e001874b001612dc00691bd0e2e007c1888dec803f000c3a5800b00c9005e0b285c30f520af2008c13702de09ba001c01100061472008c00307fe00341bd82d906861512001c0110006005c00f8bbd22ee20bc3ef800d21360e8c8de8bdf07d22c6a00fc2250019005e00b80030022273c4d19177105e1f7c01a849e802f0044006800b2612010c06189e901be05644e7809113a9004600589df001a004400f802306a2005a011c155223602940588011237a002c001804f007600c404c824f0332034c0538717071e0d44005800317a62c341538472803f00347fe911b023e003c1319114802f446c091800f023e0db4008909b0746002c0018bb517922c3419e8b37201601c40c88be48023002c18e400d802200bc00f82230006007c00682cd06a22c5a006c01f04e60034058801706a22f6c0118bba802f000c00680b109b6007c139833d0e2e002c152837d004a12dc01b8286801b007c139800d0e2e1022006c00d0e2e10b2006c119002e000c5528027156a172c4178799001a018c0dd803d09aa00b400180c7180614a2016c003023200f45528ab50b9620bc3cc802d1a922c240119057019e2f3201ecbb120ae2eea016c00309aa136c0678bae801b000c0918717001a02e40d34027804e1c5c896855d06f9009e08f871700160a941be848b067a12dc1c58287253a02340139294801b0acc1ca800d06d610b410785fa802f01ac0058017007a10540018119005a2ec426a8024807b4474042402f801627c200fc00b01fe007c289801f000608c4017859122ee208c5c68507036d00be00f85910462007c0178e97082a15c42d9800f000616ac8bb88250ff2479c54b80d10afd00be001800b154a16448bb8823171a453c017872f01be00fc885857e805f000c2c888ed03cd007e00182310016158c00f8aa50b96208c5c6802f077e062c283914f0b36163c39780df007e442c2cb402f87ce08c400184d5004a158c00f8aa50b96208c5c6800b229e00bc01b8717096e035a01bc00b00a100be00182310ac6007c55285cb10462e3428382d8803f158c001828d07ea169c2c590bb005d004600580030022007c25a81f7089a14ac4768348803f002c4bd8003002200dc26a801e806f00dc1a8897e806f00dc4d1401f93a225dc4ce818b1399004600880030016007c01e81f70a560d2426a9177004a208c5c6850700a212ca01ec01f0022000c005803d12ee25bc26a82a7004a01b406f897f068e))) (q (q (ReplayFast.packedGroup 5 0x10c0854015807a042a008c395001500261d8800a800f009c00540058016001c002820900a205740188da2800f0014104804b000a0824008800902ba021c13482590016042c0008051097201fc0ec8077002a039401889f10bd2373c6f08c1f1836359c6c785ab22ee4c8c027840b0056120c45887c3104620bc02280a30f5a00cc3e08007045e04b408d816306ca043a00ac10b0016014401182f301f2277c58781050f210046005810b000a057401880490412014400880b1001e039400a80b904d200a499180c3006a035200ac01502150046085800502ba00c40248011002b010c6f34011802e002404380e300c6002c085800502ba082402882f300510026005810b000a0824028815d010e12e42df863703a208ac0ea80150022002400f814b10ee099c03f81eb03b600740a18c6b0e2a041c007879b005201bc2d59323016e11f427d401d80fe082c12c88770016042c0288dcf18d217a46b38d8f1af2121c20381df21f1002600a8087001202e40b880bb0041002606b8015000a0744043802d0012050406d8061006a00dc012801c806f021c00281d1002a036c0a080b300c1007606b8015065200747e5840c805b002c00281d1005a05cc05f402d802a035c00284b9010e0574104863703aa0744008802d01860a8a01ac039054500460088a10805b002c085805101ea4c8c3cc8b0f13be214403e8345011a2f9c59c80bf039100a64ef835717c5009602c8082803f00140ae8030802b002c00281d102e6002c0858005041218dc028815d010e12e40128259005207ac0ed81b513e216ac036932305e620a4425802d00d61a442cf85a108fa00544428a0b026201f45234015818a22d4623801f0262371400a8096805302bc012c025000a08240e8815d00624d42012c00b02160014104805102ba030c99189f08047002c085805105e628fa002c005004600940be8030804b0094085401f80160e8c1da83a901422c6a006c00d01b9005e0088ffc801b042c08c80d30225002e2a2801f0b8a00342b18017001600c41ff80ad00820b641f380d90179007e085854500aa003200bc10b0a8a0034830810b002e00340c2801f01f5005e00680170016006407d8029010e02c41ff80c100e2307470c82d88053042c2a2800d003203ec01d85ab14a2209c3f988251eda09e414680c70a9d00362a280290462005c018800b07fe00341a182d8801b042c0238037008214dc1ef81510d5212a400640298216005c00585c5003200a42fc81e7089a011c06e8119022600d40338075021215a2014c2310032005c02380dd2016046408881130052003c02d40298a8a147408580670116) (ReplayFast.packedGroup 4 0x400a8019000500160008005022e00aa002c0190b8a000400a8005022a002c0148009179a279406580368017000400a8005022a28dc0168a44800b000400a803f00ce002c00380c50009002e00f8a44800b002402f4001800a00f40be8013003a0004031800b00221a0402080f70f222e34400803b004628da008c00b000200f40be807b0b620044002802501de0f8c0b480cd11b2074406480de80170004031803d02fa007400980190022001445a89a3160200943408a0b0346017c05a869101360564005402581ba02e41f18034800300f400c80010037108c4d14001807a05f400280010086026c032801b24a21a04667401b800a0004021801b0079000601e817d003a01ec00c8011000a27544408041019200bc06e802501de02e401a8637000203ca021c03d02fa01ec2de8011000a010c80480dd01720444039875d003e23bc5e68035005e038460b8f78808700f40be80050d02007c01e817d000a29145e6803b21d6008a020c03d007f0064514403d800a01a4015c0110179002e015800a8023005c05d80110359002e1d6800a807713dc005403781ce042a019c283021500c61a7800a805b042c04a800a80572e84005402980aa042a013c51902150096044810a804702140854021882e042a00fc35b00150076028800a802f)) (q (ReplayFast.packedGroup 2 0x6a001c00900550006002800b01ba00e42d8804702ca170c000805700a6000c2b68121013a003c02680a90172012c13e4003800e0014001803113b5001e00280470002002c2d8805700a6037401c8119000605940038015001a008401380170066205405c88810f2e0402005c0470013045c0004003808e) (ReplayFast.packedGroup 0 0x180190002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26461 : (runProg 6 (evenMask 217) (s26461,get4 s26461 0) p26461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h62 h64 h70 h78 h80 h87 h90 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26461 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u28 Z1009 28),Z5221,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R Z1673 u92 92),(R (R Z6236 u16 16) u80 80),(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨(R u49 Z2525 49),Z7421,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z176,(R (R Z4114 u62 62) u126 126),Z176,Z176⟩,⟨Z1152,(R Z5390 u102 102),Z1152,Z1152⟩,⟨(R Z1939 u102 102),Z6806,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2764,Z7608,Z2764,Z2764⟩⟩,⟨⟨Z386,Z4769,Z386,Z386⟩,⟨(R u26 Z1312 26),(R (R (R Z5570 u62 62) u87 87) u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R Z2101 u102 102),Z7168,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R u113 Z2921 113),(R Z7795 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R Z4935 u62 62) u126 126),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1510,(R Z5780 u124 124),Z1510,Z1510⟩,⟨(R u45 Z2305 45),(R (R Z7324 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1041 u92 92),(R Z5274 u124 124),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1773,Z6296,Z1773,Z1773⟩,⟨(R u49 Z2576 49),Z7454,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z194,Z4354,Z194,Z194⟩,⟨Z1203,(R (R Z5428 u87 87) u124 124),Z1203,Z1203⟩,⟨Z2023,(R Z6855 u64 64),Z2023,Z2023⟩,⟨Z2810,Z7655,Z2810,Z2810⟩⟩,⟨⟨(R u78 Z492 78),Z4809,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1360,(R (R Z5661 u62 62) u126 126),Z1360,Z1360⟩,⟨Z2202,Z7190,Z2202,Z2202⟩,⟨(R u43 Z3009 43),(R Z7829 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4976 u87 87) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1567 u90 90) u126 126),(R (R Z5809 u62 62) u126 126),(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2326 109),(R (R Z7341 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,(R Z5307 u124 124),Z1095,Z1095⟩,⟨Z1849,Z6682,Z1849,Z1849⟩,⟨Z2651,Z7483,Z2651,Z2651⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),(R (R Z4508 u62 62) u126 126),(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨Z1222,Z5493,Z1222,Z1222⟩,⟨Z2053,(R (R Z7056 u16 16) u80 80),Z2053,Z2053⟩,⟨Z2847,Z7682,Z2847,Z2847⟩⟩,⟨⟨(R u107 Z556 107),Z4871,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u28 (R u26 Z1416 26) 28),(R (R Z5707 u62 62) u126 126),(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u107 Z2230 107),Z7263,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3145 109),(R Z7850 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z957,(R Z5026 u124 124),Z957,Z957⟩,⟨Z1588,(R Z5840 u124 124),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7371 u16 16) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3517⟩⟩,⟨⟨⟨Z139,Z3880,Z139,Z139⟩,⟨Z1128,(R Z5360 u124 124),Z1128,Z1128⟩,⟨Z1879,(R (R Z6773 u16 16) u80 80),Z1879,Z1879⟩,⟨(R u49 Z2694 49),Z7570,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z349 u87 87),Z4692,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1251 u87 87),(R Z5541 u87 87),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2070,Z7098,Z2070,Z2070⟩,⟨Z2875,Z7774,Z2875,Z2875⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4896 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1468,(R Z5758 u124 124),Z1468,Z1468⟩,⟨(R u43 Z2247 43),(R (R Z7303 u16 16) u80 80),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3252⟩,⟨⟨Z993,(R Z5051 u124 124),Z993,Z993⟩,⟨(R Z1619 u87 87),(R (R Z5864 u62 62) u126 126),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2507 113),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1021,(R (R Z5232 u87 87) u124 124),Z1021,Z1021⟩,⟨(R (R Z1677 u80 80) u92 92),(R (R Z6248 u16 16) u80 80),(R (R Z1677 u80 80) u92 92),(R (R Z1677 u80 80) u92 92)⟩,⟨(R u49 Z2532 49),Z7426,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z181,(R Z4258 u87 87),Z181,Z181⟩,⟨Z1158,(R (R (R Z5395 u62 62) u102 102) u126 126),Z1158,Z1158⟩,⟨Z1964,Z6813,Z1964,Z1964⟩,⟨(R Z2783 u102 102),Z7619,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u70 Z395 70),(R Z4785 u87 87),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u26 Z1316 26),(R (R (R Z5575 u62 62) u87 87) u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7174 u16 16) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2934 113),Z7803,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4942,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1516,(R Z5787 u124 124),Z1516,Z1516⟩,⟨(R u45 Z2311 45),(R (R Z7328 u16 16) u80 80),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1063,(R Z5282 u124 124),Z1063,Z1063⟩,⟨Z1781,Z6344,Z1781,Z1781⟩,⟨(R u113 Z2603 113),Z7458,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4366,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1210,(R Z5456 u102 102),Z1210,Z1210⟩,⟨Z2032,Z6865,Z2032,Z2032⟩,⟨Z2827,(R Z7659 u64 64),Z2827,Z2827⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4823 u87 87) u124 124),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1371,(R (R Z5670 u62 62) u126 126),Z1371,Z1371⟩,⟨(R u43 Z2212 43),Z7200,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3037 107),Z7835,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4999 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1575,(R (R Z5816 u62 62) u126 126),Z1575,Z1575⟩,⟨(R u45 Z2330 45),(R (R Z7347 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1100,(R (R Z5325 u62 62) u126 126),Z1100,Z1100⟩,⟨Z1858,(R (R Z6732 u16 16) u80 80),Z1858,Z1858⟩,⟨Z2666,Z7492,Z2666,Z2666⟩⟩,⟨⟨Z310,(R Z4558 u102 102),Z310,Z310⟩,⟨Z1238,(R (R Z5504 u62 62) u126 126),Z1238,Z1238⟩,⟨Z2058,(R (R Z7062 u16 16) u80 80),Z2058,Z2058⟩,⟨Z2856,(R Z7686 u64 64),Z2856,Z2856⟩⟩,⟨⟨Z565,Z4875,Z565,Z565⟩,⟨(R u28 Z1421 28),(R Z5722 u124 124),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u107 Z2235 107),Z7285,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3153 u126 126)⟩,⟨⟨Z970,(R Z5031 u102 102),Z970,Z970⟩,⟨Z1592,(R Z5844 u124 124),Z1592,Z1592⟩,⟨(R Z2457 u16 16),(R (R Z7378 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3524⟩⟩,⟨⟨⟨Z160,Z3884,Z160,Z160⟩,⟨(R u70 Z1133 70),Z5373,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1884,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1884,Z1884⟩,⟨(R u113 Z2714 113),Z7576,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z353,Z4708,Z353,Z353⟩,⟨Z1292,(R (R Z5548 u87 87) u124 124),Z1292,Z1292⟩,⟨Z2082,Z7115,Z2082,Z2082⟩,⟨Z2879,Z7780,Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4902 u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1477,(R Z5763 u102 102),Z1477,Z1477⟩,⟨(R u43 Z2251 43),(R (R Z7307 u16 16) u80 80),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3262⟩,⟨⟨(R u28 Z997 28),(R (R Z5056 u62 62) u126 126),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R Z1624 u87 87),(R (R (R Z5869 u62 62) u124 124) u126 126),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2511 113),(R (R Z7395 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1028,Z5248,Z1028,Z1028⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6276 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),Z7432,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z186,Z4298,Z186,Z186⟩,⟨Z1162,Z5403,Z1162,Z1162⟩,⟨(R Z1969 u6 6),Z6823,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2787,Z7628,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z4794,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 (R u26 Z1320 26) 28),(R Z5580 u87 87),(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨Z2155,(R (R Z7179 u16 16) u80 80),Z2155,Z2155⟩,⟨(R u26 Z2962 26),Z7815,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z764,(R Z4949 u124 124),Z764,Z764⟩,⟨Z1521,(R Z5792 u102 102),Z1521,Z1521⟩,⟨(R u109 Z2315 109),(R (R Z7332 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3392⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3765,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1068,(R (R (R Z5290 u62 62) u102 102) u126 126),Z1068,Z1068⟩,⟨Z1807,Z6476,Z1807,Z1807⟩,⟨(R u113 Z2616 113),Z7466,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4392 u87 87) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1214,(R (R Z5479 u62 62) u126 126),Z1214,Z1214⟩,⟨Z2044,(R Z6873 u64 64),Z2044,Z2044⟩,⟨(R Z2837 u87 87),Z7673,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4857 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1404,(R (R Z5691 u62 62) u126 126),Z1404,Z1404⟩,⟨(R u43 Z2222 43),Z7229,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3045 107),(R Z7839 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z921,Z5011,Z921,Z921⟩,⟨Z1580,(R (R (R Z5826 u62 62) u102 102) u126 126),Z1580,Z1580⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7362 u16 16) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3832,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1108,(R Z5333 u87 87),Z1108,Z1108⟩,⟨Z1864,(R (R Z6748 u16 16) u80 80),Z1864,Z1864⟩,⟨(R Z2675 u124 124),Z7513,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z330,(R (R Z4616 u62 62) u126 126),Z330,Z330⟩,⟨Z1243,(R (R Z5508 u62 62) u126 126),Z1243,Z1243⟩,⟨Z2062,(R (R Z7066 u16 16) u80 80),Z2062,Z2062⟩,⟨(R Z2866 u64 64),Z7703,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4880 u102 102) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u28 (R u26 Z1426 26) 28),(R (R Z5741 u62 62) u126 126),(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R u107 Z2239 107),(R (R Z7294 u16 16) u80 80),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z984 u87 87),(R Z5035 u102 102),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1602,(R (R Z5852 u62 62) u126 126),Z1602,Z1602⟩,⟨Z2482,(R (R Z7383 u16 16) u80 80),Z2482,Z2482⟩,Z3546⟩⟩,⟨⟨⟨Z164,Z3990,Z164,Z164⟩,⟨(R u70 Z1137 70),Z5378,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1888,Z6784,Z1888,Z1888⟩,⟨(R u113 Z2725 113),Z7597,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z372,(R (R (R Z4724 u62 62) u124 124) u126 126),Z372,Z372⟩,⟨(R Z1302 u90 90),(R Z5552 u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2092,Z7139,Z2092,Z2092⟩,⟨Z2883,Z7784,Z2883,Z2883⟩⟩,⟨⟨(R u109 Z660 109),Z4925,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1494,Z5769,Z1494,Z1494⟩,⟨(R u107 Z2272 107),(R (R Z7315 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3300⟩,⟨⟨Z1001,Z5203,Z1001,Z1001⟩,⟨(R u28 Z1630 28),Z5984,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u113 Z2515 113),Z7402,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1037 u92 92),Z5267,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1754,(R (R Z6286 u16 16) u80 80),Z1754,Z1754⟩,⟨(R u113 Z2556 113),Z7441,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z190,(R (R Z4306 u62 62) u126 126),Z190,Z190⟩,⟨Z1166,(R (R Z5413 u62 62) u126 126),Z1166,Z1166⟩,⟨Z2018,Z6850,Z2018,Z2018⟩,⟨Z2797,Z7641,Z2797,Z2797⟩⟩,⟨⟨Z459,Z4798,Z459,Z459⟩,⟨(R u26 Z1324 26),(R (R Z5585 u87 87) u124 124),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2177,(R (R Z7184 u16 16) u80 80),Z2177,Z2177⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7822 u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4969 u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1547,Z5802,Z1547,Z1547⟩,⟨(R u109 Z2322 109),(R (R Z7337 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3800,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1090 u87 87),Z5297,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1827 107),(R Z6598 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2645,Z7475,Z2645,Z2645⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R Z4420 u87 87),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1218,(R Z5487 u102 102),Z1218,Z1218⟩,⟨Z2049,(R Z6880 u64 64),Z2049,Z2049⟩,⟨Z2841,Z7678,Z2841,Z2841⟩⟩,⟨⟨(R u107 Z547 107),(R Z4865 u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1410 u92 92),(R (R Z5700 u62 62) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2226 107),Z7239,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3073 u64 64),(R Z7845 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z932,(R Z5018 u124 124),Z932,Z932⟩,⟨Z1584,(R (R (R Z5833 u62 62) u102 102) u126 126),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7366 u16 16) u80 80),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u70 Z1124 70),(R (R Z5337 u87 87) u124 124),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1875,(R (R Z6767 u16 16) u80 80),Z1875,Z1875⟩,⟨(R Z2680 u124 124),Z7536,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z341,(R (R Z4666 u62 62) u126 126),Z341,Z341⟩,⟨Z1247,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1247,Z1247⟩,⟨Z2066,Z7078,Z2066,Z2066⟩,⟨Z2870,Z7725,Z2870,Z2870⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4886 u124 124),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u28 Z1431 28),(R (R Z5748 u62 62) u126 126),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u43 Z2243 43),(R (R Z7299 u16 16) u80 80),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3241⟩,⟨⟨Z989,(R Z5044 u124 124),Z989,Z989⟩,⟨Z1610,Z5859,Z1610,Z1610⟩,⟨(R Z2486 u80 80),(R (R (R Z7387 u16 16) u64 64) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3613⟩⟩,⟨⟨⟨Z172,(R Z4037 u124 124),Z172,Z172⟩,⟨Z1143,Z5385,Z1143,Z1143⟩,⟨(R u45 Z1898 45),(R Z6792 u64 64),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2746,Z7601,Z2746,Z2746⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z4741,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R u28 (R u26 Z1308 26) 28),(R (R (R Z5563 u87 87) u102 102) u124 124),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨(R Z2096 u102 102),(R Z7144 u64 64),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2888,(R Z7790 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u78 Z703 78),Z4930,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1503,Z5773,Z1503,Z1503⟩,⟨(R Z2294 u124 124),(R (R (R Z7319 u16 16) u64 64) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z1005,Z5215,Z1005,Z1005⟩,⟨Z1655,Z6228,Z1655,Z1655⟩,⟨(R u113 Z2519 113),Z7414,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3682,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1016,(R Z5223 u87 87),Z1016,Z1016⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R Z6242 u16 16) u80 80),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u49 Z2526 49),(R Z7422 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z177,(R (R Z4116 u62 62) u126 126),Z177,Z177⟩,⟨Z1154,(R Z5392 u102 102),Z1154,Z1154⟩,⟨Z1949,Z6809,Z1949,Z1949⟩,⟨Z2773,Z7610,Z2773,Z2773⟩⟩,⟨⟨Z389,Z4774,Z389,Z389⟩,⟨(R u26 Z1313 26),(R Z5571 u87 87),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7169 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2924 113),Z7797,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4936,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1513,(R (R Z5781 u62 62) u126 126),Z1513,Z1513⟩,⟨(R u45 Z2307 45),(R (R Z7325 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1042,(R (R Z5275 u62 62) u126 126),Z1042,Z1042⟩,⟨(R Z1778 u102 102),Z6304,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2579 49),Z7455,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4356,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1205,(R (R (R Z5429 u62 62) u87 87) u126 126),Z1205,Z1205⟩,⟨Z2025,Z6856,Z2025,Z2025⟩,⟨Z2816,Z7656,Z2816,Z2816⟩⟩,⟨⟨(R u78 Z496 78),(R Z4810 u124 124),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u28 Z1361 28),(R Z5664 u102 102),(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨Z2203,Z7191,Z2203,Z2203⟩,⟨(R u43 Z3011 43),(R Z7832 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4977 u62 62) u87 87) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1572,(R (R Z5812 u62 62) u126 126),Z1572,Z1572⟩,⟨(R u109 Z2327 109),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1096,(R (R Z5308 u62 62) u126 126),Z1096,Z1096⟩,⟨Z1850,Z6694,Z1850,Z1850⟩,⟨Z2652,Z7484,Z2652,Z2652⟩⟩,⟨⟨Z300,Z4536,Z300,Z300⟩,⟨Z1223,(R (R Z5497 u62 62) u126 126),Z1223,Z1223⟩,⟨Z2055,(R (R Z7059 u16 16) u80 80),Z2055,Z2055⟩,⟨Z2850,Z7683,Z2850,Z2850⟩⟩,⟨⟨(R u107 Z557 107),Z4872,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u28 (R u26 Z1417 26) 28),(R (R Z5715 u62 62) u126 126),(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨(R u107 Z2232 107),Z7267,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3147 109),(R Z7851 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z958,(R (R Z5027 u62 62) u126 126),Z958,Z958⟩,⟨Z1589,(R (R Z5841 u62 62) u126 126),Z1589,Z1589⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7373 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3519⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,⟨(R u70 Z1129 70),(R (R Z5361 u62 62) u126 126),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1880,(R (R Z6774 u16 16) u80 80),Z1880,Z1880⟩,⟨(R u113 Z2708 113),Z7572,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4700 u124 124),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1252 u87 87),(R (R Z5543 u87 87) u102 102),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2072,Z7103,Z2072,Z2072⟩,⟨Z2876,(R Z7775 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u45 Z637 45),(R Z4898 u124 124),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1471,(R (R Z5759 u62 62) u126 126),Z1471,Z1471⟩,⟨(R u43 Z2248 43),(R (R Z7304 u16 16) u80 80),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3255⟩,⟨⟨(R u28 Z994 28),(R (R Z5052 u62 62) u126 126),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R Z1620 u87 87),(R (R (R Z5866 u62 62) u124 124) u126 126),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2508 113),(R (R Z7392 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1022,(R (R (R Z5233 u62 62) u87 87) u126 126),Z1022,Z1022⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6258 u16 16) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),Z7428,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z182,Z4266,Z182,Z182⟩,⟨Z1159,(R Z5396 u102 102),Z1159,Z1159⟩,⟨(R Z1965 u6 6),Z6814,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z7622 u64 64),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z398,Z4789,Z398,Z398⟩,⟨(R u26 Z1317 26),(R Z5576 u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7175 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2937 113),(R Z7807 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4943,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1517,(R (R Z5788 u62 62) u126 126),Z1517,Z1517⟩,⟨(R u45 Z2312 45),(R (R Z7329 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1064,(R (R Z5283 u62 62) u126 126),Z1064,Z1064⟩,⟨(R Z1782 u102 102),(R Z6346 u64 64),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2604 113),Z7459,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4368,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1211,(R Z5461 u124 124),Z1211,Z1211⟩,⟨Z2038,Z6869,Z2038,Z2038⟩,⟨Z2834,Z7663,Z2834,Z2834⟩⟩,⟨⟨Z512,(R (R (R Z4824 u62 62) u87 87) u126 126),Z512,Z512⟩,⟨Z1397,Z5674,Z1397,Z1397⟩,⟨(R u43 Z2213 43),(R Z7201 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3041 107),(R Z7836 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5000 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1576,(R Z5818 u102 102),Z1576,Z1576⟩,⟨(R u45 Z2331 45),(R (R Z7349 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1102,(R Z5330 u87 87),Z1102,Z1102⟩,⟨Z1859,Z6739,Z1859,Z1859⟩,⟨Z2667,Z7503,Z2667,Z2667⟩⟩,⟨⟨Z320,(R (R Z4582 u62 62) u126 126),Z320,Z320⟩,⟨Z1240,Z5505,Z1240,Z1240⟩,⟨Z2059,(R (R Z7063 u16 16) u80 80),Z2059,Z2059⟩,⟨Z2859,Z7697,Z2859,Z2859⟩⟩,⟨⟨Z567,(R Z4876 u102 102),Z567,Z567⟩,⟨(R u28 Z1423 28),(R (R Z5723 u62 62) u126 126),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u107 Z2236 107),Z7288,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3211⟩,⟨⟨Z972,(R Z5032 u102 102),Z972,Z972⟩,⟨Z1594,(R (R Z5848 u62 62) u126 126),Z1594,Z1594⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7379 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3525⟩⟩,⟨⟨⟨Z161,Z3885,Z161,Z161⟩,⟨Z1134,(R Z5374 u102 102),Z1134,Z1134⟩,⟨Z1885,Z6779,Z1885,Z1885⟩,⟨(R u113 Z2718 113),(R Z7577 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z359,(R (R Z4716 u62 62) u126 126),Z359,Z359⟩,⟨Z1293,(R (R (R Z5549 u62 62) u87 87) u126 126),Z1293,Z1293⟩,⟨Z2083,(R Z7117 u64 64),Z2083,Z2083⟩,⟨Z2880,(R Z7781 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4903 u62 62) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1484,(R (R Z5765 u102 102) u124 124),Z1484,Z1484⟩,⟨(R u43 Z2252 43),(R (R Z7308 u16 16) u80 80),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3263⟩,⟨⟨(R u28 Z998 28),(R Z5194 u87 87),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1625,(R (R Z5871 u62 62) u126 126),Z1625,Z1625⟩,⟨(R u113 Z2512 113),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1031,(R (R Z5256 u62 62) u126 126),Z1031,Z1031⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6278 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7433 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z187,Z4300,Z187,Z187⟩,⟨Z1163,(R (R Z5406 u62 62) u126 126),Z1163,Z1163⟩,⟨Z1996,Z6824,Z1996,Z1996⟩,⟨Z2792,(R Z7629 u64 64),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z440 65),Z4795,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 (R u26 Z1321 26) 28),(R (R Z5581 u87 87) u124 124),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨Z2170,(R (R Z7181 u16 16) u80 80),Z2170,Z2170⟩,⟨(R (R Z2993 u124 124) u126 126),Z7818,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z767,(R (R Z4950 u62 62) u126 126),Z767,Z767⟩,⟨(R u26 Z1524 26),(R (R (R Z5794 u62 62) u102 102) u126 126),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u109 Z2316 109),(R (R Z7334 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,Z5292,Z1076,Z1076⟩,⟨(R u107 Z1815 107),Z6486,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2617 113),Z7468,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4408 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1215,(R Z5481 u102 102),Z1215,Z1215⟩,⟨Z2046,Z6874,Z2046,Z2046⟩,⟨(R Z2838 u87 87),Z7674,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u43 Z531 43),Z4859,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1407 u92 92),(R (R Z5696 u62 62) u126 126),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2223 43),Z7230,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3047 u124 124),(R Z7841 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z922,Z5012,Z922,Z922⟩,⟨Z1581,(R Z5828 u102 102),Z1581,Z1581⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z7363 u16 16) u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1110,(R Z5334 u87 87),Z1110,Z1110⟩,⟨Z1869,(R (R Z6764 u16 16) u80 80),Z1869,Z1869⟩,⟨(R Z2676 u124 124),Z7532,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z331,Z4620,Z331,Z331⟩,⟨Z1244,(R Z5521 u87 87),Z1244,Z1244⟩,⟨Z2063,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2063,Z2063⟩,⟨Z2867,(R Z7704 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z593,(R (R (R Z4881 u62 62) u102 102) u126 126),Z593,Z593⟩,⟨(R u28 (R u26 Z1427 26) 28),(R (R Z5745 u62 62) u126 126),(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u107 Z2240 107),(R (R Z7295 u16 16) u80 80),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z985 u87 87),(R Z5039 u124 124),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1604,(R Z5854 u124 124),Z1604,Z1604⟩,⟨(R Z2483 u80 80),(R (R Z7384 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3591⟩⟩,⟨⟨⟨Z165,Z3992,Z165,Z165⟩,⟨(R u70 Z1138 70),(R Z5379 u124 124),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1889,Z6786,Z1889,Z1889⟩,⟨(R u113 Z2726 113),Z7598,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(R (R Z4730 u62 62) u126 126),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R Z1304 u90 90),(R (R Z5556 u87 87) u124 124),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2093,Z7140,Z2093,Z2093⟩,⟨Z2884,(R Z7786 u64 64),Z2884,Z2884⟩⟩,⟨⟨(R u109 Z663 109),Z4927,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1497,Z5770,Z1497,Z1497⟩,⟨(R u107 Z2273 107),(R (R Z7316 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3310⟩,⟨⟨Z1002,Z5204,Z1002,Z1002⟩,⟨(R u28 Z1636 28),Z6006,(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u113 Z2516 113),Z7406,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1038,(R Z5269 u102 102),Z1038,Z1038⟩,⟨Z1755,(R (R (R Z6289 u16 16) u64 64) u80 80),Z1755,Z1755⟩,⟨(R u113 Z2557 113),Z7442,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z191,(R (R Z4308 u62 62) u126 126),Z191,Z191⟩,⟨Z1167,(R (R (R Z5415 u62 62) u124 124) u126 126),Z1167,Z1167⟩,⟨Z2020,Z6851,Z2020,Z2020⟩,⟨Z2807,Z7652,Z2807,Z2807⟩⟩,⟨⟨Z463,(R Z4799 u87 87),Z463,Z463⟩,⟨(R u26 Z1325 26),(R (R (R Z5586 u62 62) u87 87) u126 126),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2178,(R (R Z7186 u16 16) u80 80),Z2178,Z2178⟩,⟨(R (R Z2997 u90 90) u126 126),Z7823,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4970 u87 87),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u78 Z1548 78),(R Z5804 u124 124),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u109 Z2323 109),(R (R Z7338 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3401⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3810,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1091 u87 87),(R Z5300 u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1828 107),(R Z6600 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2646,Z7480,Z2646,Z2646⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z4470,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1219,Z5490,Z1219,Z1219⟩,⟨Z2050,(R (R Z7053 u16 16) u80 80),Z2050,Z2050⟩,⟨Z2843,Z7679,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4866 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1411 u92 92),(R (R Z5703 u62 62) u126 126),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2227 107),Z7244,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3105,Z7846,Z3105,Z3105⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z5019 u62 62) u126 126),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1585,(R (R (R (R Z5835 u62 62) u102 102) u124 124) u126 126),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7367 u16 16) u80 80),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1125,(R (R (R Z5338 u62 62) u87 87) u126 126),Z1125,Z1125⟩,⟨Z1876,(R (R Z6770 u16 16) u80 80),Z1876,Z1876⟩,⟨Z2681,(R Z7538 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z344,(R (R Z4668 u62 62) u126 126),Z344,Z344⟩,⟨(R Z1248 u87 87),(R Z5532 u87 87),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2067,Z7086,Z2067,Z2067⟩,⟨Z2871,Z7728,Z2871,Z2871⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z4887 u62 62) u126 126),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u28 Z1432 28),(R (R (R Z5750 u62 62) u124 124) u126 126),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u43 Z2244 43),(R (R Z7300 u16 16) u80 80),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3242⟩,⟨⟨Z990,(R (R Z5045 u62 62) u126 126),Z990,Z990⟩,⟨Z1611,(R (R (R Z5860 u62 62) u124 124) u126 126),Z1611,Z1611⟩,⟨(R u49 Z2495 49),(R (R Z7388 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3614⟩⟩,⟨⟨⟨Z173,(R Z4039 u124 124),Z173,Z173⟩,⟨Z1149,(R Z5387 u124 124),Z1149,Z1149⟩,⟨(R u45 Z1899 45),Z6794,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2750,Z7602,Z2750,Z2750⟩⟩,⟨⟨(R u70 Z380 70),(R Z4743 u102 102),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u28 (R u26 Z1309 26) 28),(R (R (R (R Z5564 u62 62) u87 87) u102 102) u126 126),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R Z2098 u102 102),(R Z7162 u64 64),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2889,Z7791,Z2889,Z2889⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z4932,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1505,(R Z5776 u124 124),Z1505,Z1505⟩,⟨(R u45 Z2299 45),(R (R Z7320 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3315 u124 124)⟩,⟨⟨(R u28 Z1006 28),Z5218,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1660,(R (R Z6233 u16 16) u80 80),Z1660,Z1660⟩,⟨(R u113 Z2521 113),Z7417,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1018,(R Z5224 u87 87),Z1018,Z1018⟩,⟨(R Z1675 u80 80),(R (R Z6244 u16 16) u80 80),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u49 Z2528 49),Z7423,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z178,(R (R Z4246 u62 62) u126 126),Z178,Z178⟩,⟨Z1155,(R Z5393 u102 102),Z1155,Z1155⟩,⟨Z1955,Z6811,Z1955,Z1955⟩,⟨(R (R Z2781 u102 102) u126 126),Z7612,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u70 Z391 70),(R Z4781 u124 124),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u26 Z1314 26),(R Z5573 u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7170,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2928 113),Z7798,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z724,(R Z4938 u87 87),Z724,Z724⟩,⟨Z1514,(R (R Z5784 u62 62) u126 126),Z1514,Z1514⟩,⟨(R u45 Z2309 45),(R (R Z7326 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,Z5276,Z1044,Z1044⟩,⟨(R Z1779 u102 102),Z6332,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2588 49),Z7456,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4362 u62 62) u126 126),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1206,Z5443,Z1206,Z1206⟩,⟨Z2026,Z6857,Z2026,Z2026⟩,⟨Z2819,Z7657,Z2819,Z2819⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4811 u62 62) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u28 Z1362 28),Z5666,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2204,Z7193,Z2204,Z2204⟩,⟨(R u43 Z3015 43),Z7833,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4992,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1573,(R (R (R Z5814 u62 62) u124 124) u126 126),Z1573,Z1573⟩,⟨(R u109 Z2328 109),(R (R Z7344 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1097,(R (R (R Z5310 u62 62) u124 124) u126 126),Z1097,Z1097⟩,⟨Z1853,(R Z6698 u64 64),Z1853,Z1853⟩,⟨Z2660,(R Z7485 u64 64),Z2660,Z2660⟩⟩,⟨⟨Z308,(R (R Z4546 u62 62) u126 126),Z308,Z308⟩,⟨Z1224,(R (R Z5501 u62 62) u126 126),Z1224,Z1224⟩,⟨Z2056,(R (R Z7060 u16 16) u80 80),Z2056,Z2056⟩,⟨Z2852,(R Z7684 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z558 107),(R Z4873 u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u28 Z1419 28),Z5716,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u107 Z2233 107),Z7270,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3150 109),(R Z7852 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z959,Z5028,Z959,Z959⟩,⟨Z1590,Z5842,Z1590,Z1590⟩,⟨Z2435,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2435,Z2435⟩,Z3521⟩⟩,⟨⟨⟨Z158,Z3882,Z158,Z158⟩,⟨(R u70 Z1131 70),Z5364,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1881,(R (R Z6775 u16 16) u80 80),Z1881,Z1881⟩,⟨(R u113 Z2712 113),Z7573,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4702 u62 62) u126 126),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u26 Z1255 26),(R Z5544 u87 87),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2080,Z7109,Z2080,Z2080⟩,⟨Z2877,Z7776,Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4899 u62 62) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1472,Z5760,Z1472,Z1472⟩,⟨(R u43 Z2249 43),(R (R Z7305 u16 16) u80 80),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3258⟩,⟨⟨Z995,(R (R (R Z5054 u62 62) u124 124) u126 126),Z995,Z995⟩,⟨(R Z1622 u87 87),(R Z5867 u124 124),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2509 113),(R (R Z7393 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,(R Z5234 u87 87),Z1025,Z1025⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z6260 u16 16) u80 80),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2550 113),Z7429,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z184,Z4274,Z184,Z184⟩,⟨Z1160,Z5398,Z1160,Z1160⟩,⟨(R Z1966 u6 6),Z6820,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R (R Z2785 u102 102) u126 126),Z7623,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z404 u80 80),Z4790,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u28 (R u26 Z1318 26) 28),(R (R Z5578 u87 87) u124 124),(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7176 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2942,Z7810,Z2942,Z2942⟩⟩,⟨⟨(R Z749 u16 16),(R Z4944 u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1519,(R Z5789 u102 102),Z1519,Z1519⟩,⟨(R u109 Z2313 109),(R (R Z7330 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1065,(R Z5285 u102 102),Z1065,Z1065⟩,⟨Z1784,(R Z6348 u64 64),Z1784,Z1784⟩,⟨(R u113 Z2605 113),(R Z7460 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4378 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1212,(R (R Z5462 u62 62) u126 126),Z1212,Z1212⟩,⟨Z2041,Z6870,Z2041,Z2041⟩,⟨(R Z2835 u87 87),Z7665,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u43 Z516 43),Z4843,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1399,(R (R Z5678 u62 62) u126 126),Z1399,Z1399⟩,⟨(R u43 Z2214 43),Z7215,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3042 107),Z7837,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u26 Z894 26),(R Z5009 u124 124),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1577,(R Z5819 u102 102),Z1577,Z1577⟩,⟨(R u45 Z2334 45),(R (R Z7351 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1104,(R Z5331 u87 87),Z1104,Z1104⟩,⟨Z1862,Z6742,Z1862,Z1862⟩,⟨Z2670,Z7507,Z2670,Z2670⟩⟩,⟨⟨Z323,(R (R Z4584 u62 62) u126 126),Z323,Z323⟩,⟨Z1241,(R (R (R Z5506 u62 62) u124 124) u126 126),Z1241,Z1241⟩,⟨Z2060,(R (R Z7064 u16 16) u80 80),Z2060,Z2060⟩,⟨(R Z2864 u64 64),Z7701,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u28 Z573 28),(R Z4878 u102 102),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨(R u28 (R u26 Z1424 26) 28),(R (R (R Z5730 u62 62) u102 102) u126 126),(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u107 Z2237 107),(R Z7292 u64 64),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3232 u64 64)⟩,⟨⟨Z982,(R (R Z5033 u102 102) u124 124),Z982,Z982⟩,⟨Z1599,(R (R (R Z5850 u62 62) u124 124) u126 126),Z1599,Z1599⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7381 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3543⟩⟩,⟨⟨⟨Z162,Z3886,Z162,Z162⟩,⟨(R u70 Z1135 70),Z5376,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1886,Z6780,Z1886,Z1886⟩,⟨(R u113 Z2719 113),Z7579,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z360,Z4720,Z360,Z360⟩,⟨Z1296,(R Z5550 u87 87),Z1296,Z1296⟩,⟨Z2084,Z7125,Z2084,Z2084⟩,⟨Z2881,Z7782,Z2881,Z2881⟩⟩,⟨⟨(R u109 Z657 109),Z4921,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1489,(R (R (R Z5766 u62 62) u102 102) u126 126),Z1489,Z1489⟩,⟨(R u107 Z2269 107),(R (R Z7311 u16 16) u80 80),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3298⟩,⟨⟨Z999,Z5198,Z999,Z999⟩,⟨(R u28 Z1626 28),(R (R (R Z5872 u62 62) u124 124) u126 126),(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u113 Z2513 113),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1034,Z5258,Z1034,Z1034⟩,⟨Z1731,(R (R Z6280 u16 16) u80 80),Z1731,Z1731⟩,⟨(R u113 Z2554 113),Z7435,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z188,(R Z4302 u124 124),Z188,Z188⟩,⟨Z1164,(R Z5409 u124 124),Z1164,Z1164⟩,⟨Z2006,(R Z6828 u64 64),Z2006,Z2006⟩,⟨Z2795,Z7630,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z446 65),(R Z4796 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 (R u26 Z1322 26) 28),(R (R (R Z5582 u62 62) u87 87) u126 126),(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨Z2175,(R (R Z7182 u16 16) u80 80),Z2175,Z2175⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7819,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z772 u80 80),Z4951,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u26 Z1530 26),Z5798,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u109 Z2317 109),(R (R Z7335 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,(R Z5295 u124 124),Z1077,Z1077⟩,⟨(R u107 Z1818 107),Z6582,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2626,Z7469,Z2626,Z2626⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(R (R (R Z4414 u62 62) u87 87) u126 126),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1216,(R Z5484 u102 102),Z1216,Z1216⟩,⟨Z2047,(R Z6877 u64 64),Z2047,Z2047⟩,⟨(R Z2839 u87 87),Z7675,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 Z542 107),Z4861,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1408 u92 92),Z5697,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2224 43),Z7234,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u28 Z3061 28),(R Z7842 u64 64),(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨(R Z930 u90 90),(R Z5013 u102 102),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1582,(R (R Z5829 u102 102) u124 124),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7364 u16 16) u80 80),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1113,(R Z5335 u87 87),Z1113,Z1113⟩,⟨Z1870,(R (R Z6765 u16 16) u80 80),Z1870,Z1870⟩,⟨(R Z2678 u124 124),Z7533,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z333,(R (R (R Z4644 u62 62) u102 102) u126 126),Z333,Z333⟩,⟨Z1245,(R Z5522 u87 87),Z1245,Z1245⟩,⟨Z2064,Z7073,Z2064,Z2064⟩,⟨Z2868,Z7708,Z2868,Z2868⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4884,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u28 (R u26 Z1428 26) 28),Z5746,(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u107 Z2241 107),(R (R Z7296 u16 16) u80 80),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3237⟩,⟨⟨Z986,(R (R Z5040 u62 62) u126 126),Z986,Z986⟩,⟨Z1605,(R (R Z5855 u62 62) u126 126),Z1605,Z1605⟩,⟨(R Z2484 u80 80),(R (R Z7385 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3602⟩⟩,⟨⟨⟨Z166,Z4032,Z166,Z166⟩,⟨(R u70 Z1140 70),(R (R Z5380 u62 62) u126 126),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1890,Z6788,Z1890,Z1890⟩,⟨Z2731,Z7599,Z2731,Z2731⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R Z4732 u62 62) u126 126),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R Z1305 u90 90),(R (R (R Z5557 u62 62) u87 87) u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2094,Z7141,Z2094,Z2094⟩,⟨Z2886,Z7788,Z2886,Z2886⟩⟩,⟨⟨(R u109 Z664 109),Z4928,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1499,(R Z5771 u124 124),Z1499,Z1499⟩,⟨(R u107 Z2275 107),(R (R Z7317 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u28 Z1003 28),(R Z5205 u124 124),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6014,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),Z7411,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3721,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1039 u92 92),Z5270,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1771,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1771,Z1771⟩,⟨(R u113 Z2558 113),(R Z7443 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z192,Z4342,Z192,Z192⟩,⟨Z1173,(R (R Z5417 u62 62) u126 126),Z1173,Z1173⟩,⟨Z2021,Z6852,Z2021,Z2021⟩,⟨Z2808,Z7653,Z2808,Z2808⟩⟩,⟨⟨(R u26 Z475 26),(R Z4805 u102 102),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1326 26),Z5653,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2200,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2200,Z2200⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7824,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z776,(R (R Z4971 u87 87) u102 102),Z776,Z776⟩,⟨(R u78 Z1553 78),(R (R Z5805 u62 62) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2324 109),(R (R Z7339 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3410⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3811,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1093,(R (R Z5301 u62 62) u126 126),Z1093,Z1093⟩,⟨Z1837,Z6638,Z1837,Z1837⟩,⟨Z2647,Z7481,Z2647,Z2647⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4496,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1220,(R Z5491 u124 124),Z1220,Z1220⟩,⟨Z2051,(R (R Z7054 u16 16) u80 80),Z2051,Z2051⟩,⟨Z2844,Z7680,Z2844,Z2844⟩⟩,⟨⟨(R u107 Z551 107),(R Z4868 u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u28 (R u26 Z1414 26) 28),(R (R (R Z5705 u62 62) u124 124) u126 126),(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u107 Z2228 107),Z7246,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3121 45),(R Z7847 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z934 u90 90),Z5020,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1586,(R (R (R Z5837 u62 62) u102 102) u126 126),Z1586,Z1586⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7368 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1126,(R Z5339 u87 87),Z1126,Z1126⟩,⟨Z1877,(R (R Z6771 u16 16) u80 80),Z1877,Z1877⟩,⟨(R u49 Z2682 49),Z7567,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4686 u62 62) u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1249 u87 87),(R Z5537 u87 87),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2068,Z7092,Z2068,Z2068⟩,⟨Z2873,(R Z7732 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z4892 u62 62) u126 126),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1466,(R (R Z5752 u62 62) u126 126),Z1466,Z1466⟩,⟨(R u43 Z2245 43),(R (R Z7301 u16 16) u80 80),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3244⟩,⟨⟨(R u28 Z991 28),(R Z5048 u124 124),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1614,(R Z5861 u124 124),Z1614,Z1614⟩,⟨(R u49 Z2505 49),(R (R Z7389 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3618⟩⟩,⟨⟨⟨Z174,(R (R Z4042 u62 62) u126 126),Z174,Z174⟩,⟨Z1150,(R (R Z5388 u62 62) u126 126),Z1150,Z1150⟩,⟨(R u109 Z1930 109),Z6797,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2756 u62 62),Z7603,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u70 Z382 70),(R Z4748 u124 124),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u28 (R u26 Z1310 26) 28),(R Z5566 u87 87),(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R Z2099 u102 102),Z7165,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2892,Z7792,Z2892,Z2892⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4933,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1506,(R (R Z5777 u62 62) u126 126),Z1506,Z1506⟩,⟨(R u45 Z2300 45),(R (R Z7321 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u28 Z1007 28),(R Z5219 u124 124),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1666,(R (R Z6234 u16 16) u80 80),Z1666,Z1666⟩,⟨(R u49 Z2523 49),Z7418,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1019,(R Z5225 u87 87),Z1019,Z1019⟩,⟨(R (R Z1676 u80 80) u92 92),(R (R Z6246 u16 16) u80 80),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u49 Z2529 49),Z7425,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z179,(R (R Z4248 u62 62) u126 126),Z179,Z179⟩,⟨Z1157,(R (R Z5394 u102 102) u124 124),Z1157,Z1157⟩,⟨Z1960,Z6812,Z1960,Z1960⟩,⟨(R Z2782 u126 126),Z7613,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u70 Z392 70),(R (R Z4782 u62 62) u126 126),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u26 Z1315 26),(R (R Z5574 u87 87) u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7173 u16 16) u80 80),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u113 Z2930 113),Z7799,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4940,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1515,(R (R (R Z5786 u62 62) u124 124) u126 126),Z1515,Z1515⟩,⟨(R u45 Z2310 45),(R (R Z7327 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1045,Z5281,Z1045,Z1045⟩,⟨(R Z1780 u102 102),Z6342,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2602 113),Z7457,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4364 u62 62) u126 126),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1209,(R (R Z5452 u62 62) u126 126),Z1209,Z1209⟩,⟨Z2029,Z6858,Z2029,Z2029⟩,⟨Z2821,Z7658,Z2821,Z2821⟩⟩,⟨⟨(R u78 Z503 78),(R Z4816 u87 87),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u28 Z1365 28),(R Z5669 u124 124),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2206,Z7198,Z2206,Z2206⟩,⟨(R u43 Z3018 43),Z7834,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4998,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1574,(R Z5815 u124 124),Z1574,Z1574⟩,⟨Z2329,(R (R Z7345 u16 16) u80 80),Z2329,Z2329⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3825,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1099,(R (R Z5312 u62 62) u126 126),Z1099,Z1099⟩,⟨Z1856,(R Z6700 u64 64),Z1856,Z1856⟩,⟨Z2664,(R Z7488 u64 64),Z2664,Z2664⟩⟩,⟨⟨Z309,(R (R Z4548 u62 62) u126 126),Z309,Z309⟩,⟨Z1226,(R Z5503 u124 124),Z1226,Z1226⟩,⟨Z2057,(R (R Z7061 u16 16) u80 80),Z2057,Z2057⟩,⟨Z2853,Z7685,Z2853,Z2853⟩⟩,⟨⟨Z559,(R (R Z4874 u62 62) u126 126),Z559,Z559⟩,⟨(R u28 Z1420 28),Z5721,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u107 Z2234 107),Z7276,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3151 109)⟩,⟨⟨Z960,(R Z5029 u102 102),Z960,Z960⟩,⟨Z1591,Z5843,Z1591,Z1591⟩,⟨(R Z2456 u64 64),(R (R Z7377 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3522⟩⟩,⟨⟨⟨Z159,Z3883,Z159,Z159⟩,⟨Z1132,(R (R Z5371 u62 62) u126 126),Z1132,Z1132⟩,⟨Z1882,(R (R Z6777 u16 16) u80 80),Z1882,Z1882⟩,⟨(R u113 Z2713 113),Z7574,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4704 u62 62) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1270,(R Z5547 u87 87),Z1270,Z1270⟩,⟨Z2081,Z7112,Z2081,Z2081⟩,⟨Z2878,Z7777,Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z4901 u62 62) u124 124) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1473,(R Z5761 u102 102),Z1473,Z1473⟩,⟨(R u43 Z2250 43),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3260⟩,⟨⟨Z996,(R Z5055 u124 124),Z996,Z996⟩,⟨(R Z1623 u87 87),(R (R Z5868 u62 62) u126 126),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2510 113),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1027,Z5247,Z1027,Z1027⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6274 u16 16) u80 80),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),Z7430,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z185,Z4280,Z185,Z185⟩,⟨Z1161,(R (R Z5401 u62 62) u126 126),Z1161,Z1161⟩,⟨(R Z1967 u6 6),Z6822,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R (R Z2786 u102 102) u126 126),Z7627,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z429,(R Z4791 u102 102),Z429,Z429⟩,⟨(R u28 (R u26 Z1319 26) 28),(R (R (R Z5579 u62 62) u87 87) u126 126),(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7177 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2946,Z7813,Z2946,Z2946⟩⟩,⟨⟨Z750,Z4947,Z750,Z750⟩,⟨(R u26 Z1520 26),(R Z5791 u102 102),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u109 Z2314 109),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3764,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1067,(R (R Z5289 u102 102) u124 124),Z1067,Z1067⟩,⟨(R u43 Z1789 43),Z6356,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),Z7463,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4382 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1213,(R (R Z5471 u62 62) u126 126),Z1213,Z1213⟩,⟨Z2043,Z6872,Z2043,Z2043⟩,⟨(R Z2836 u87 87),(R Z7672 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4847 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1401,(R (R (R Z5685 u62 62) u102 102) u126 126),Z1401,Z1401⟩,⟨(R u43 Z2221 43),Z7223,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3044 107),Z7838,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z906,(R (R Z5010 u62 62) u126 126),Z906,Z906⟩,⟨Z1578,(R (R (R Z5821 u62 62) u102 102) u126 126),Z1578,Z1578⟩,⟨(R u109 Z2356 109),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1106,(R (R Z5332 u87 87) u102 102),Z1106,Z1106⟩,⟨Z1863,Z6743,Z1863,Z1863⟩,⟨Z2673,(R Z7511 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z328,(R Z4612 u124 124),Z328,Z328⟩,⟨Z1242,(R Z5507 u124 124),Z1242,Z1242⟩,⟨Z2061,(R (R Z7065 u16 16) u80 80),Z2061,Z2061⟩,⟨(R Z2865 u64 64),Z7702,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u28 Z579 28),(R Z4879 u102 102),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u28 (R u26 Z1425 26) 28),(R (R Z5736 u62 62) u126 126),(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u107 Z2238 107),(R (R Z7293 u16 16) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z983 u87 87),(R (R (R Z5034 u62 62) u102 102) u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1601,(R Z5851 u124 124),Z1601,Z1601⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7382 u16 16) u64 64) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3545⟩⟩,⟨⟨⟨Z163,Z3986,Z163,Z163⟩,⟨Z1136,Z5377,Z1136,Z1136⟩,⟨Z1887,Z6781,Z1887,Z1887⟩,⟨(R u113 Z2720 113),Z7584,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z363,(R (R (R Z4722 u62 62) u124 124) u126 126),Z363,Z363⟩,⟨(R Z1301 u90 90),(R (R Z5551 u87 87) u102 102),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2085,Z7138,Z2085,Z2085⟩,⟨Z2882,Z7783,Z2882,Z2882⟩⟩,⟨⟨(R u109 Z659 109),(R Z4923 u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1493,(R Z5767 u102 102),Z1493,Z1493⟩,⟨(R u107 Z2270 107),(R (R Z7314 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3299⟩,⟨⟨(R u28 Z1000 28),Z5199,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1627,Z5972,Z1627,Z1627⟩,⟨(R u113 Z2514 113),Z7399,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1036 u92 92),(R (R Z5266 u62 62) u126 126),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1742,(R (R Z6282 u16 16) u80 80),Z1742,Z1742⟩,⟨(R u113 Z2555 113),Z7440,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z189,(R Z4304 u124 124),Z189,Z189⟩,⟨Z1165,(R (R Z5410 u62 62) u126 126),Z1165,Z1165⟩,⟨Z2017,Z6849,Z2017,Z2017⟩,⟨Z2796,Z7639,Z2796,Z2796⟩⟩,⟨⟨Z455,(R (R Z4797 u62 62) u126 126),Z455,Z455⟩,⟨(R u28 (R u26 Z1323 26) 28),(R (R (R (R Z5584 u62 62) u87 87) u124 124) u126 126),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨Z2176,(R (R Z7183 u16 16) u80 80),Z2176,Z2176⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7821,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4964 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1543 u14 14) u62 62),(R (R Z5800 u62 62) u126 126),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u109 Z2319 109),(R (R Z7336 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1089 u87 87),(R (R Z5296 u62 62) u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1819 107),Z6594,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2628,Z7474,Z2628,Z2628⟩⟩,⟨⟨(R u70 Z276 70),(R (R (R Z4416 u62 62) u87 87) u126 126),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1217,(R (R (R Z5486 u62 62) u102 102) u126 126),Z1217,Z1217⟩,⟨Z2048,Z6879,Z2048,Z2048⟩,⟨Z2840,(R Z7677 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z545 107),Z4864,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1409 u92 92),(R Z5699 u124 124),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2225 43),Z7236,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u28 Z3067 28),Z7843,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R Z931 u90 90),Z5016,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1583,(R (R (R Z5830 u62 62) u102 102) u126 126),Z1583,Z1583⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7365 u16 16) u80 80),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3860,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1122,(R Z5336 u87 87),Z1122,Z1122⟩,⟨Z1874,(R (R Z6766 u16 16) u80 80),Z1874,Z1874⟩,⟨(R Z2679 u124 124),Z7534,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z335,(R Z4648 u102 102),Z335,Z335⟩,⟨Z1246,(R Z5526 u87 87),Z1246,Z1246⟩,⟨Z2065,Z7077,Z2065,Z2065⟩,⟨Z2869,Z7718,Z2869,Z2869⟩⟩,⟨⟨(R Z613 u80 80),Z4885,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u28 (R u26 Z1429 26) 28),(R Z5747 u124 124),(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨Z2242,(R (R Z7298 u16 16) u80 80),Z2242,Z2242⟩,Z3239⟩,⟨⟨(R Z988 u87 87),Z5042,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1608,(R (R Z5858 u62 62) u126 126),Z1608,Z1608⟩,⟨(R Z2485 u80 80),(R (R Z7386 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3610⟩⟩,⟨⟨⟨Z167,Z4036,Z167,Z167⟩,⟨(R u70 Z1141 70),(R Z5382 u102 102),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u45 Z1892 45),Z6789,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2734,Z7600,Z2734,Z2734⟩⟩,⟨⟨(R Z378 u16 16),Z4734,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1306,(R (R Z5561 u87 87) u102 102),Z1306,Z1306⟩,⟨Z2095,Z7142,Z2095,Z2095⟩,⟨Z2887,Z7789,Z2887,Z2887⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z4929 u102 102),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1501,(R (R Z5772 u62 62) u126 126),Z1501,Z1501⟩,⟨(R u107 Z2277 107),(R (R Z7318 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u28 Z1004 28),(R (R Z5206 u62 62) u126 126),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1653,Z6176,Z1653,Z1653⟩,⟨(R u113 Z2518 113),Z7412,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1040 u92 92),Z5272,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1772,(R (R (R Z6291 u16 16) u64 64) u80 80),Z1772,Z1772⟩,⟨Z2574,Z7453,Z2574,Z2574⟩⟩,⟨⟨Z193,Z4344,Z193,Z193⟩,⟨Z1201,(R Z5424 u87 87),Z1201,Z1201⟩,⟨Z2022,Z6853,Z2022,Z2022⟩,⟨Z2809,Z7654,Z2809,Z2809⟩⟩,⟨⟨(R u78 Z486 78),Z4806,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1327 26),Z5657,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2201,Z7189,Z2201,Z2201⟩,⟨(R u43 Z3005 43),(R Z7826 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4972 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u78 Z1559 78),Z5807,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2325 109),(R (R Z7340 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3813,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1094 u87 87),(R (R Z5305 u62 62) u126 126),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1843,Z6674,Z1843,Z1843⟩,⟨Z2648,(R Z7482 u64 64),Z2648,Z2648⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z4506 u62 62) u126 126),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1221,(R (R Z5492 u62 62) u126 126),Z1221,Z1221⟩,⟨Z2052,(R (R Z7055 u16 16) u80 80),Z2052,Z2052⟩,⟨Z2846,(R Z7681 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z554 107),Z4869,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u28 (R u26 Z1415 26) 28),(R Z5706 u124 124),(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u107 Z2229 107),Z7257,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3143 109),(R Z7848 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z936,Z5023,Z936,Z936⟩,⟨Z1587,Z5839,Z1587,Z1587⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7369 u16 16) u64 64) u80 80),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u70 Z1127 70),Z5353,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1878,(R (R Z6772 u16 16) u80 80),Z1878,Z1878⟩,⟨(R u49 Z2688 49),Z7569,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z348,(R (R Z4688 u62 62) u126 126),Z348,Z348⟩,⟨(R Z1250 u87 87),(R (R (R Z5540 u62 62) u87 87) u126 126),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2069,Z7093,Z2069,Z2069⟩,⟨Z2874,Z7772,Z2874,Z2874⟩⟩,⟨⟨Z618,Z4894,Z618,Z618⟩,⟨Z1467,Z5755,Z1467,Z1467⟩,⟨(R u43 Z2246 43),(R (R Z7302 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3246⟩,⟨⟨Z992,(R (R Z5049 u62 62) u126 126),Z992,Z992⟩,⟨Z1617,(R (R Z5862 u62 62) u126 126),Z1617,Z1617⟩,⟨(R u113 Z2506 113),(R (R Z7390 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3619⟩⟩,⟨⟨⟨Z175,(R (R Z4044 u62 62) u126 126),Z175,Z175⟩,⟨Z1151,Z5389,Z1151,Z1151⟩,⟨(R u109 Z1931 109),Z6801,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2757,(R Z7604 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u70 Z383 70),(R (R Z4749 u62 62) u126 126),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u28 (R u26 Z1311 26) 28),(R (R Z5569 u87 87) u124 124),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨Z2100,(R Z7166 u64 64),Z2100,Z2100⟩,⟨(R u49 Z2895 49),(R Z7793 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z4934 u124 124),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1507,Z5778,Z1507,Z1507⟩,⟨(R u45 Z2301 45),(R (R Z7323 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3317⟩,⟨⟨Z1008,(R (R Z5220 u62 62) u126 126),Z1008,Z1008⟩,⟨(R (R Z1672 u80 80) u92 92),(R (R Z6235 u16 16) u80 80),(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,⟨(R u49 Z2524 49),Z7419,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26461 ok26461)
