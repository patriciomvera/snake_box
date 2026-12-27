import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s19118 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100062001266742) (lf 57349) (lf 57349)) (lf 12819161231) (lf 1892547) (lf 3514795)) (node (node (lf 5167489029) (lf 936845488643506184) (lf 5167489029) (lf 5167489029)) (lf 9076653868811560468630) (lf 131957302051044) (lf 927848736225869854)) (node (node (lf 10330573028832560971784) (lf 855780696961564720) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 7121298999747529801888) (lf 974903) (lf 7084261376612771282968)) (node (node (lf 12282290311) (lf 1153029268558086192) (lf 12282290311) (lf 12282290311)) (lf 114363102445710) (lf 3162407) (lf 864777998195752990))) (node (node (node (lf 1089541) (lf 8855365002464456196160) (lf 1089541) (lf 1089541)) (lf 1974449) (lf 6778560549) (lf 3211631)) (node (node (lf 927828394254614662) (lf 114359947853836) (lf 927828394254614662) (lf 927828394254614662)) (lf 4228358195) (lf 1958123) (lf 131952938975299)) (node (node (lf 1319053) (lf 140750106132540) (lf 1319053) (lf 1319053)) (lf 125907571875973) (lf 1711436586065690684) (lf 819738700165857304)) (node (node (lf 15637881009) (lf 8707709980683172020280) (lf 15637881009) (lf 15637881009)) (lf 729111) (lf 3424567) (lf 900819992575541302))) (node (node (node (lf 13221601413) (lf 1080977167783411788) (lf 13221601413) (lf 13221601413)) (lf 12685041813) (lf 7449927751) (lf 3187075)) (node (node (lf 46730922074131) (lf 114359947870222) (lf 46730922074131) (lf 46730922074131)) (lf 12953559213) (lf 132507192074449) (lf 105559559241763)) (node (node (lf 104464276177038) (lf 140753461575790) (lf 104464276177038) (lf 104464276177038)) (lf 12101532535098123517960) (lf 3318163) (lf 83569326784536)) (node (node (lf 95119232770189) (lf 1153052359107919932) (lf 95119232770189) (lf 95119232770189)) (lf 729173) (lf 3293509) (lf 109962706288712))) (node (node (node (lf 4899151881) (lf 140750105600060) (lf 4899151881) (lf 4899151881)) (lf 34638441930803) (lf 7315742795) (lf 927848735823216664)) (node (node (lf 3691241495) (lf 936853186030321684) (lf 3691241495) (lf 3691241495)) (lf 1564831) (lf 7852679219) (lf 113260637093966)) (node (node (lf 1315106069256880132) (lf 1153018273038991402) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 5302214667) (lf 3408153) (lf 94568603975710)) (node (node (lf 11879669927) (lf 1153052362060709992) (lf 11879669927) (lf 11879669927)) (lf 193520556818520) (lf 3375445) (lf 7600923349557583544374)))) (node (node (node (node (lf 548871) (lf 100063880413238) (lf 548871) (lf 548871)) (lf 855780697633505422) (lf 1990851) (lf 3309923)) (node (node (lf 94567463469188) (lf 8707709954294892953608) (lf 94567463469188) (lf 94567463469188)) (lf 3825655833) (lf 130307833233580) (lf 1080971123556745246)) (node (node (lf 6789122479188201341064) (lf 846774597218435122) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1597507) (lf 2023607) (lf 8855148807692109463576)) (node (node (lf 15637733541) (lf 140751448440880) (lf 15637733541) (lf 15637733541)) (lf 132505178595529) (lf 3162411) (lf 900806795214782494))) (node (node (node (lf 1409392645) (lf 105561438453824) (lf 1409392645) (lf 1409392645)) (lf 132504104607917) (lf 15638241445) (lf 3457393)) (node (node (lf 3288440841) (lf 936845488911941644) (lf 3288440841) (lf 3288440841)) (lf 4094058523) (lf 1958095) (lf 927848737836482614)) (node (node (lf 103364831641740) (lf 114362363936836) (lf 103364831641740) (lf 103364831641740)) (lf 125357547602052) (lf 17181819070) (lf 819738703387082776)) (node (node (lf 1044936280432230564) (lf 1153055657374416952) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 581655) (lf 3359035) (lf 1080963977670688822))) (node (node (node (lf 2617319431) (lf 8322285644) (lf 2617319431) (lf 2617319431)) (lf 12685090981) (lf 7584161893) (lf 3416479)) (node (node (lf 1243039678052057092) (lf 1153018271159943182) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 4362592287) (lf 141303419347177) (lf 1080969474624847936)) (node (node (lf 12953329817) (lf 8707709969688055742500) (lf 12953329817) (lf 12953329817)) (lf 114912455598217) (lf 3293449) (lf 927825094444171288)) (node (node (lf 97318390243469) (lf 1153051259730493502) (lf 97318390243469) (lf 97318390243469)) (lf 6510288921) (lf 3375433) (lf 11543511116))) (node (node (node (lf 900803497552822404) (lf 1152998479547695112) (lf 900803497552822404) (lf 900803497552822404)) (lf 93694038668630720082395158) (lf 16040960235) (lf 107212585041944)) (node (node (lf 12282159251) (lf 140748495519780) (lf 12282159251) (lf 12282159251)) (lf 35738356228145) (lf 16577880243) (lf 113262784905294)) (node (node (lf 1351813) (lf 1153024870108856362) (lf 1351813) (lf 1351813)) (lf 59928551661581) (lf 3359007) (lf 7379517371482252951582)) (node (lf 12819243175) (lf 843877) (lf 3490133) (lf 864791192335286326)))) (node (node (node (node (lf 1335429) (lf 8855337980866691924032) (lf 1335429) (lf 1335429)) (lf 1071961176731336846) (lf 1876069) (lf 3309929)) (node (node (lf 2080497671) (lf 1153029265873731592) (lf 2080497671) (lf 2080497671)) (lf 1515703) (lf 13503521126143666995278) (lf 105564659540032)) (node (node (lf 7969822190145161560200) (lf 855785095008075832) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1614019) (lf 1693418338862694456) (lf 900814493675225112)) (node (node (lf 12416508041) (lf 1153055656837546032) (lf 12416508041) (lf 12416508041)) (lf 16107839688) (lf 3178801) (lf 86869740716062))) (node (node (node (lf 4630683653) (lf 927851479636213832) (lf 4630683653) (lf 4630683653)) (lf 12282388627) (lf 16443547845) (lf 3309941)) (node (node (lf 149536802717704) (lf 1153025967607234572) (lf 149536802717704) (lf 149536802717704)) (lf 4228276267) (lf 62129856913457) (lf 1080963977066709046)) (node (node (lf 10551960982613777399822) (lf 140750643003460) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 98531217785703672605851654) (lf 17248944320) (lf 864774697781821464)) (node (node (lf 1044936280432214152) (lf 1153029269363392572) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 2023641) (lf 3375425) (lf 927847087897952320))) (node (node (node (lf 2617434119) (lf 113258019946574) (lf 2617434119) (lf 2617434119)) (lf 12684927125) (lf 15638257865) (lf 3383707)) (node (node (lf 10268876933) (lf 936856484162600974) (lf 10268876933) (lf 10268876933)) (lf 106115691372703) (lf 132507057660081) (lf 109964249792584)) (node (node (lf 352291) (lf 140751448342564) (lf 352291) (lf 352291)) (lf 8560226109437932765320) (lf 3457297) (lf 1080947480969609240)) (node (node (lf 130304007577741) (lf 1062977069367787624) (lf 130304007577741) (lf 130304007577741)) (lf 14564270233) (lf 3293515) (lf 11543511124))) (node (node (node (lf 2885804043) (lf 846764700003172360) (lf 2885804043) (lf 2885804043)) (lf 93696104730989123407757334) (lf 68727060930667) (lf 107213927727134)) (node (node (lf 1253401) (lf 801734202898137130) (lf 1253401) (lf 1253401)) (lf 1441187619047669808) (lf 8389566565) (lf 13087244372)) (node (node (lf 1368103) (lf 140751448391722) (lf 1368103) (lf 1368103)) (lf 1695823) (lf 3490079) (lf 8855256897381701435422)) (node (lf 16040583345) (lf 942187) (lf 3359067) (lf 900819989354315830)))) (node (node (node (node (lf 1204363) (lf 1080969471202000960) (lf 1204363) (lf 1204363)) (lf 1450157) (lf 7047258149) (lf 3244397)) (node (node (lf 13892706443) (lf 1098992667415445512) (lf 13892706443) (lf 13892706443)) (lf 12416639129) (lf 16175194343) (lf 11543511075)) (node (node (lf 221195) (lf 140749837697080) (lf 221195) (lf 221195)) (lf 55531042086981) (lf 1024123) (lf 1080958478770372632)) (node (node (lf 15637815461) (lf 1153025970157371442) (lf 15637815461) (lf 15637815461)) (lf 12544308436063486623812) (lf 3195187) (lf 1080950779504492574))) (node (node (node (lf 11074084997) (lf 109959484964936) (lf 11074084997) (lf 11074084997)) (lf 12416606373) (lf 7449944167) (lf 3424633)) (node (node (lf 3422724115) (lf 738678309348737038) (lf 3422724115) (lf 3422724115)) (lf 8389140541) (lf 1657386792527921200) (lf 105558217064483)) (node (node (lf 87971601760398) (lf 17181573280) (lf 87971601760398) (lf 87971601760398)) (lf 57729259970569) (lf 3227907) (lf 8855337958876459368472)) (node (node (lf 1053936882281627786) (lf 1153049060572987452) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 2023575) (lf 3522881) (lf 105564660006976))) (node (node (node (lf 13355786375) (lf 131949717749844) (lf 13355786375) (lf 13355786375)) (lf 1098981675520901268) (lf 16175145161) (lf 878301993096364056)) (node (node (lf 2080579607) (lf 936845489448812564) (lf 2080579607) (lf 2080579607)) (lf 12953575583) (lf 8892402629997261095088) (lf 10939433036)) (node (node (lf 1400995) (lf 936853187238281254) (lf 1400995) (lf 1400995)) (lf 5302231115) (lf 3195157) (lf 864785697058848798)) (node (node (lf 8707709976289488486564) (lf 140753327751276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12765696389844098957338) (lf 3359055) (lf 11543740512))) (node (node (node (lf 11476770955) (lf 140748226887688) (lf 11476770955) (lf 11476770955)) (lf 7010591510958326464662) (lf 13429788193594314408036) (lf 864780749256523806)) (node (node (lf 10330573011789929414664) (lf 1098971778305130538) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 141300197744817) (lf 16443654372) (lf 13087244384)) (node (node (lf 10847144912192639614982) (lf 8707709976285125509168) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 12322920488879339913230) (lf 3227941) (lf 7600923336363444011038)) (node (lf 16040419495) (lf 1990885) (lf 3408225) (lf 100063880249398))))) (node (node (node (node (node (lf 155653) (lf 1080963973643927606) (lf 155653) (lf 155653)) (lf 16040583335) (lf 1990891) (lf 3539297)) (node (node (lf 1207006482449645572) (lf 936846588155150344) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 1515577) (lf 1080994218402152620) (lf 107212987596830)) (node (node (lf 88520954929289) (lf 114361021759536) (lf 88520954929289) (lf 88520954929289)) (lf 9445602264933595545776) (lf 2023667) (lf 711652309108768792)) (node (node (lf 11879637157) (lf 1044949474571255856) (lf 11879637157) (lf 11879637157)) (lf 130855844044942) (lf 3211559) (lf 900806792530427934))) (node (node (node (lf 872488965) (lf 927847084676726848) (lf 872488965) (lf 872488965)) (lf 16174817457) (lf 15906709733) (lf 3285391)) (node (node (lf 1006739465) (lf 140748226920460) (lf 1006739465) (lf 1006739465)) (lf 4228358187) (lf 16040943823) (lf 11543740451)) (node (node (lf 12684796045) (lf 114361961283646) (lf 12684796045) (lf 12684796045)) (lf 125357748953282) (lf 17248936127) (lf 819738700702728216)) (node (node (lf 15637815433) (lf 1153024871048380472) (lf 15637815433) (lf 15637815433)) (lf 680007) (lf 3506487) (lf 100067101474870))) (node (node (node (lf 13221798021) (lf 6443139148) (lf 13221798021) (lf 13221798021)) (lf 16443220147) (lf 7449927719) (lf 3219847)) (node (node (lf 46730922074117) (lf 1098966279539032078) (lf 46730922074117) (lf 46730922074117)) (lf 1548461) (lf 141303419363537) (lf 105564055797824)) (node (node (lf 10805829785) (lf 140753864228980) (lf 10805829785) (lf 10805829785)) (lf 114912455614661) (lf 3326211) (lf 1080947480969445400)) (node (node (lf 130303739125925) (lf 1153055657642852412) (lf 130303739125925) (lf 130303739125925)) (lf 5973385241) (lf 3342661) (lf 109962706518088))) (node (node (node (lf 9740205143286557491204) (lf 17181573203) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 31339772796967) (lf 7315742763) (lf 107212584943640)) (node (node (lf 10671562903) (lf 1153049057888632852) (lf 10671562903) (lf 10671562903)) (lf 1581121) (lf 111830139851395719213236274) (lf 113262784577614)) (node (node (lf 1315106069256880132) (lf 8707664936990316838954) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 99740291179273090748661770) (lf 3424537) (lf 1080958479173025822)) (node (node (lf 12819243179) (lf 1153055660595642472) (lf 12819243179) (lf 12819243179)) (lf 193520556818520) (lf 3391829) (lf 864791189650931766)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080963974449463350) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1071961176731369638) (lf 1990819) (lf 3178857)) (node (node (lf 1171471) (lf 1153024867827154952) (lf 1171471) (lf 1171471)) (lf 4362543129) (lf 131957302001836) (lf 89620801880094)) (node (node (lf 7969714099905612644488) (lf 855781796473192498) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 565315) (lf 7852597305) (lf 711652312329994264)) (node (node (lf 12416589991) (lf 1153049059767681072) (lf 12416589991) (lf 12416589991)) (lf 14027440328) (lf 3195179) (lf 86867056361502))) (node (node (node (lf 2483134469) (lf 1080969471202164800) (lf 2483134469) (lf 2483134469)) (lf 16174817457) (lf 16443613413) (lf 3482023)) (node (node (lf 149534520999944) (lf 1153018271025725452) (lf 149534520999944) (lf 149534520999944)) (lf 8254890035) (lf 1974385) (lf 107214598209590)) (node (node (lf 1302559) (lf 1044942876427747396) (lf 1302559) (lf 1302559)) (lf 1630279) (lf 140753999085758) (lf 7379562404179991855128)) (node (node (lf 1044931881714614408) (lf 8707718990081450033212) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 974871) (lf 3178813) (lf 100067101868086))) (node (node (node (lf 4764803079) (lf 1080977167783460942) (lf 4764803079) (lf 4764803079)) (lf 16443220153) (lf 7584161865) (lf 3441021)) (node (node (lf 1243039678253408260) (lf 8707709957593427836942) (lf 1243039678253408260) (lf 1243039678253408260)) (lf 35738356211743) (lf 132507057856721) (lf 1080971125838446656)) (node (node (lf 105563922088088) (lf 1153024869706203172) (lf 105563922088088) (lf 105563922088088)) (lf 128106595131529) (lf 3244301) (lf 83569326850072)) (node (node (lf 130304007577765) (lf 1044949475913433156) (lf 130304007577765) (lf 130304007577765)) (lf 729161) (lf 3408201) (lf 113261241073742))) (node (node (node (lf 1138699) (lf 936826796945555464) (lf 1138699) (lf 1138699)) (lf 93696104730989123407855654) (lf 15906726059) (lf 1080953530968047640)) (node (node (lf 10671546503) (lf 114360350670886) (lf 10671546503) (lf 10671546503)) (lf 35738222010417) (lf 2007157) (lf 10939531348)) (node (node (lf 1876133) (lf 936853187506716714) (lf 1876133) (lf 1876133)) (lf 1495254455082893380) (lf 3408159) (lf 819741998700740638)) (node (lf 11879637135) (lf 876645) (lf 3359063) (lf 900819986669961270)))) (node (node (node (node (lf 1597573) (lf 900825486912454720) (lf 1597573) (lf 1597573)) (lf 1450033) (lf 7315726437) (lf 3342697)) (node (node (lf 5301723143) (lf 1044949471886901256) (lf 5301723143) (lf 5301723143)) (lf 12416639129) (lf 1648379043718709326) (lf 113262785298510)) (node (node (lf 2080595987) (lf 882806692772347960) (lf 2080595987) (lf 2080595987)) (lf 1630403) (lf 13872483031964266987576) (lf 927836091439497240)) (node (node (lf 15637880999) (lf 8707709977384637136946) (lf 15637880999) (lf 15637880999)) (lf 696403) (lf 3211569) (lf 86867861733406))) (node (node (node (lf 4630814725) (lf 109957605851208) (lf 4630814725) (lf 4630814725)) (lf 16308953267) (lf 16443547813) (lf 3252619)) (node (node (lf 149536802701320) (lf 1153029266142167052) (lf 149536802701320) (lf 149536802701320)) (lf 11585104751533025017882) (lf 62129722695729) (lf 1080971125167358006)) (node (node (lf 10551960982613777367054) (lf 127557308776552) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 13893181639) (lf 3162371) (lf 8855301930079440338968)) (node (node (lf 1342130965958639626) (lf 1062963873886076988) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 1777815) (lf 3408193) (lf 105564659679296))) (node (node (node (lf 4765048839) (lf 1080977168588996686) (lf 4765048839) (lf 4765048839)) (lf 16443220133) (lf 132506789388489) (lf 13087244323)) (node (node (lf 1253525) (lf 140751448162318) (lf 1253525) (lf 1253525)) (lf 12953575607) (lf 141303419314385) (lf 109964250021960)) (node (node (lf 417827) (lf 1153018272770555942) (lf 417827) (lf 417827)) (lf 8560262138234951729288) (lf 3490065) (lf 83571205996568)) (node (node (lf 130303739076749) (lf 1071984268622545000) (lf 130303739076749) (lf 130303739076749)) (lf 1007691) (lf 3342667) (lf 131952938975316))) (node (node (node (lf 5033287691) (lf 855771899257929736) (lf 5033287691) (lf 5033287691)) (lf 105015777091763) (lf 62129722712141) (lf 819744752982736926)) (node (node (lf 31337759301653) (lf 846770199171924010) (lf 31337759301653) (lf 31337759301653)) (lf 1441187618913452080) (lf 8389566549) (lf 131952334995552)) (node (node (lf 1324087979878400006) (lf 936849889374437424) (lf 1324087979878400006) (lf 1324087979878400006)) (lf 12322920488879339946054) (lf 3522847) (lf 819742001921966110)) (node (lf 16040468623) (lf 106994141370981130044981282) (lf 3391835) (lf 927841584031563830)))) (node (node (node (node (lf 1597579) (lf 105561438388288) (lf 1597579) (lf 1597579)) (lf 12953460909) (lf 7315693637) (lf 3309933)) (node (node (lf 10671480967) (lf 140751448113160) (lf 10671480967) (lf 10671480967)) (lf 1581241) (lf 16175194319) (lf 11543511107)) (node (node (lf 10805747853) (lf 855787294031331388) (lf 10805747853) (lf 10805747853)) (lf 46734412128261) (lf 68727329366077) (lf 94568201551896)) (node (node (lf 12416491657) (lf 140751448457266) (lf 12416491657) (lf 12416491657)) (lf 12544182333624451366932) (lf 3227955) (lf 86869740879902))) (node (node (node (lf 13221568645) (lf 1080973869248675912) (lf 13221568645) (lf 13221568645)) (lf 12416606357) (lf 7986815079) (lf 3449251)) (node (node (lf 12013707411) (lf 828750301896310798) (lf 12013707411) (lf 12013707411)) (lf 173731159212093) (lf 132507192107241) (lf 107215269232704)) (node (node (lf 104464343359638) (lf 140753058922600) (lf 104464343359638) (lf 104464343359638)) (lf 12101532535098123534404) (lf 3252619) (lf 900803496679899160)) (node (node (lf 97318390292645) (lf 8781713131959281877052) (lf 97318390292645) (lf 97318390292645)) (lf 135254427353238) (lf 3547567) (lf 109962706124872))) (node (node (node (lf 1122313) (lf 131949717749856) (lf 1122313) (lf 1122313)) (lf 1098981675118133396) (lf 1080992019110461640) (lf 864780748853870616)) (node (node (lf 3691192343) (lf 1153018271562596372) (lf 3691192343) (lf 3691192343)) (lf 12819292319) (lf 9445818464106941382832) (lf 13086916684)) (node (node (lf 1466531) (lf 1153029267886997542) (lf 1466531) (lf 1466531)) (lf 7181279307) (lf 3277077) (lf 900814494077878302)) (node (node (lf 8707709976289488486540) (lf 140753461969006) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 794719) (lf 3408207) (lf 131952939073648))) (node (node (node (lf 11476787339) (lf 936838891573641224) (lf 11476787339) (lf 11476787339)) (lf 9076653869361651925158) (lf 13429734148749317144652) (lf 864777994370547742)) (node (node (lf 10330573028832560988180) (lf 140748898172970) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 141300197744801) (lf 2023543) (lf 131954482577520)) (node (node (lf 1499303) (lf 1153024870511509552) (lf 1499303) (lf 1499303)) (lf 114912858267791) (lf 3260709) (lf 864777995511398430)) (node (lf 12819193999) (lf 1876163) (lf 3440993) (lf 927841584434233398))))) (node (node (node (node (node (lf 90119) (lf 100063880314934) (lf 90119) (lf 90119)) (lf 16040386703) (lf 1925315) (lf 3162467)) (node (node (lf 11610988683) (lf 936849886690082824) (lf 11610988683) (lf 11610988683)) (lf 35737953558553) (lf 1080994218402152620) (lf 107212987695134)) (node (node (lf 88520954912905) (lf 1098975076840013872) (lf 88520954912905) (lf 88520954912905)) (lf 9445602264933595480224) (lf 16577880247) (lf 711652309645639704)) (node (node (lf 12416508069) (lf 1062963873080770608) (lf 12416508069) (lf 12416508069)) (lf 1071971074416623758) (lf 3227943) (lf 900806793335734302))) (node (node (node (lf 1409359877) (lf 105559559405632) (lf 1409359877) (lf 1409359877)) (lf 12953460909) (lf 16443580645) (lf 3342703)) (node (node (lf 3288457229) (lf 1153012773467504652) (lf 3288457229) (lf 3288457229)) (lf 4228358171) (lf 16040911055) (lf 11543740483)) (node (node (lf 1220749) (lf 1098982773421408318) (lf 1220749) (lf 1220749)) (lf 109964384813188) (lf 17181884654) (lf 819738701508034584)) (node (node (lf 15637880969) (lf 1153051259327840312) (lf 15637880969) (lf 15637880969)) (lf 679959) (lf 3211577) (lf 100067101540406))) (node (node (node (lf 1105927) (lf 8322187340) (lf 1105927) (lf 1105927)) (lf 12013838485) (lf 6912794663) (lf 3375485)) (node (node (lf 1243006692703223812) (lf 140748226936846) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 1564735) (lf 141303419363505) (lf 105559559266368)) (node (node (lf 12953329823) (lf 936845490522554404) (lf 12953329823) (lf 12953329823)) (lf 114912455614601) (lf 3350935) (lf 83571205832728)) (node (node (lf 130304812884139) (lf 1062963874020294718) (lf 130304812884139) (lf 130304812884139)) (lf 6510288969) (lf 3211591) (lf 113261241024588))) (node (node (node (lf 13490004101) (lf 17181573215) (lf 13490004101) (lf 13490004101)) (lf 34638441930791) (lf 7449960491) (lf 83569326448664)) (node (node (lf 12282175639) (lf 792723705108496420) (lf 12282175639) (lf 12282175639)) (lf 35738356260921) (lf 16577896691) (lf 113262784675918)) (node (node (lf 1315106069256880132) (lf 1153019372550635562) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 59928551710789) (lf 3490073) (lf 94568604205086)) (node (node (lf 11879669903) (lf 1153052362329145452) (lf 11879669903) (lf 11879669903)) (lf 193520556818520) (lf 3424597) (lf 864791190456238134)))) (node (node (node (node (lf 1138821) (lf 900825484228100160) (lf 1138821) (lf 1138821)) (lf 1071953479747289230) (lf 1597603) (lf 3211625)) (node (node (lf 2080497675) (lf 936853185225015304) (lf 2080497675) (lf 2080497675)) (lf 1405158271937331224) (lf 1957999) (lf 107212987924510)) (node (node (lf 7969822190145161576596) (lf 140749435043890) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 581699) (lf 1693418338862825560) (lf 819749700382408728)) (node (node (lf 11879637129) (lf 1153051258790969392) (lf 11879637129) (lf 11879637129)) (lf 16107839694) (lf 3244331) (lf 86867861667870))) (node (node (node (lf 4630618117) (lf 105561438552128) (lf 4630618117) (lf 4630618117)) (lf 1466419) (lf 15906676933) (lf 3359091)) (node (node (lf 1225005487863463944) (lf 8707709956493916209164) (lf 1225005487863463944) (lf 1225005487863463944)) (lf 4093992987) (lf 62129856946281) (lf 107214598307894)) (node (node (lf 10551960965571011592206) (lf 1062957274937262148) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 5302198343) (lf 16510730430) (lf 864774696439644184)) (node (node (lf 1044936279761125512) (lf 1153025970828460092) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 103367511432038938879508502) (lf 3244349) (lf 900825490133680192))) (node (node (node (lf 2617368583) (lf 113258019848270) (lf 2617368583) (lf 2617368583)) (lf 16443187365) (lf 13282160193960349040712) (lf 3506557)) (node (node (lf 10268876947) (lf 1153024868229808142) (lf 10268876947) (lf 10268876947)) (lf 4228309023) (lf 141303419347153) (lf 107215269625920)) (node (node (lf 303139) (lf 936853187104063524) (lf 303139) (lf 303139)) (lf 128107132035209) (lf 3326221) (lf 1080947480969510936)) (node (node (lf 103915728511117) (lf 140751448604740) (lf 103915728511117) (lf 103915728511117)) (lf 5973286937) (lf 3424585) (lf 113261241172046))) (node (node (node (lf 1006739467) (lf 936830095480487944) (lf 1006739467) (lf 1006739467)) (lf 93696104730989123407855638) (lf 16040943787) (lf 1080971123154092056)) (node (node (lf 12282224791) (lf 1098969579281874982) (lf 12282224791) (lf 12282224791)) (lf 1441187619047702584) (lf 8389566579) (lf 13087014996)) (node (node (lf 11611185285) (lf 8707718980185845383210) (lf 11611185285) (lf 11611185285)) (lf 1495237412451287052) (lf 3440927) (lf 819741999237611550)) (node (lf 16040468647) (lf 876647) (lf 3408215) (lf 900819987475267638)))) (node (node (node (node (lf 1335431) (lf 105558754033728) (lf 1335431) (lf 1335431)) (lf 7583834161) (lf 7852597349) (lf 3178861)) (node (node (lf 5301854223) (lf 1062963870396416008) (lf 5301854223) (lf 5301854223)) (lf 12953526455) (lf 1648379043718676558) (lf 11544059988)) (node (node (lf 2080595979) (lf 114361558630456) (lf 2080595979) (lf 2080595979)) (lf 1613893) (lf 1693418338057388088) (lf 94568201224216)) (node (node (lf 15637733513) (lf 1153024870645727282) (lf 15637733513) (lf 15637733513)) (lf 942163) (lf 3244337) (lf 1080950779504394270))) (node (node (node (lf 9463472261) (lf 109957605916744) (lf 9463472261) (lf 9463472261)) (lf 1089971177395601554) (lf 15369543845) (lf 3375481)) (node (node (lf 1204243) (lf 140751448145932) (lf 1204243) (lf 1204243)) (lf 11585104751533024952346) (lf 1657386792662171696) (lf 107214598537270)) (node (node (lf 86441664369572064459407374) (lf 129756332032108) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 1646665) (lf 3187075) (lf 864774699660869656)) (node (node (lf 11611234443) (lf 140751448539196) (lf 11611234443) (lf 11611234443)) (lf 2023623) (lf 3440961) (lf 105564659777600))) (node (node (node (lf 9597689991) (lf 131948912312404) (lf 9597689991) (lf 9597689991)) (lf 846777896962130068) (lf 16175145189) (lf 878288798956634136)) (node (node (lf 1220741) (lf 140748226986004) (lf 1220741) (lf 1220741)) (lf 12953575583) (lf 132506789224625) (lf 113260637044812)) (node (node (lf 1351843) (lf 8707709970787567370278) (lf 1351843) (lf 1351843)) (lf 8560262142083443769480) (lf 3522833) (lf 1080947481775046680)) (node (node (lf 130304812884109) (lf 140753059315816) (lf 130304812884109) (lf 130304812884109)) (lf 614427) (lf 3375437) (lf 11543740500))) (node (node (node (lf 2885902347) (lf 114359947821064) (lf 2885902347) (lf 2885902347)) (lf 101717107957927) (lf 68726792478797) (lf 878301993499017246)) (node (node (lf 31337759285257) (lf 855777398426681386) (lf 31337759285257) (lf 31337759285257)) (lf 106115691389089) (lf 7852564565) (lf 131954482479200)) (node (node (lf 1324114369164140578) (lf 9002839867066505691184) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 12322848423038629232654) (lf 3178789) (lf 7379562407478526738462)) (node (lf 12819194023) (lf 1892581) (lf 3318163) (lf 100061195894838)))) (node (node (node (node (lf 1597587) (lf 927847081992372288) (lf 1597587) (lf 1597587)) (lf 16174686381) (lf 7315693605) (lf 3342701)) (node (node (lf 13892706439) (lf 1153051256106614792) (lf 13892706439) (lf 13892706439)) (lf 12953526425) (lf 1974511) (lf 13087637600)) (node (node (lf 1319061) (lf 114361827065916) (lf 1319061) (lf 1319061)) (lf 97926681079912863791333380) (lf 1711436586065756268) (lf 7084369463003828371480)) (node (node (lf 15637880997) (lf 1153051258925187122) (lf 15637880997) (lf 15637880997)) (lf 12544308436063486623764) (lf 3359031) (lf 1080950780309930014))) (node (node (node (lf 10000375941) (lf 109959485063240) (lf 10000375941) (lf 10000375941)) (lf 16443187379) (lf 7047274567) (lf 3506553)) (node (node (lf 97866602414227) (lf 846764700405825550) (lf 97866602414227) (lf 97866602414227)) (lf 12953559213) (lf 141303419363565) (lf 927848738507571264)) (node (node (lf 104464343359630) (lf 1099008062188847212) (lf 104464343359630) (lf 104464343359630)) (lf 12101460469257547055112) (lf 3260675) (lf 927825091357147160)) (node (node (lf 97318390292621) (lf 9003074060844199149628) (lf 97318390292621) (lf 97318390292621)) (lf 6510288981) (lf 3195205) (lf 927851485944463432))) (node (node (node (lf 1677795335) (lf 17181179987) (lf 1677795335) (lf 1677795335)) (lf 1098981675520786580) (lf 1925227) (lf 878307490654584856)) (node (node (lf 2080563219) (lf 8707709960891962720276) (lf 2080563219) (lf 2080563219)) (lf 1564855) (lf 9445818463007429755056) (lf 13087014988)) (node (node (lf 160531180961796) (lf 140751448358950) (lf 160531180961796) (lf 160531180961796)) (lf 5167996939) (lf 3293461) (lf 94568603811870)) (node (node (lf 8707709974640019669132) (lf 140753864622196) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 778319) (lf 3440975) (lf 7379562420672666271798))) (node (node (node (lf 1155085) (lf 936839991085285384) (lf 1155085) (lf 1155085)) (lf 9076653869361651925142) (lf 132507057873069) (lf 878307491057238046)) (node (node (lf 84628054252196339615170568) (lf 828759099197292592) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 141300197695649) (lf 974963) (lf 774706007527112728)) (node (node (lf 1368199) (lf 936853187909369904) (lf 1368199) (lf 1368199)) (lf 131405666967695) (lf 3309861) (lf 864777996316704798)) (node (lf 16040583339) (lf 1876131) (lf 3473761) (lf 927841585239539766))))) (node (node (node (node (node (lf 155655) (lf 1080963973644025910) (lf 155655) (lf 155655)) (lf 16040583311) (lf 1925283) (lf 3195235)) (node (node (lf 11610988677) (lf 936852085713371144) (lf 11610988677) (lf 11610988677)) (lf 4362543159) (lf 131957302050988) (lf 1080953531370700830)) (node (node (lf 119307817394313) (lf 140749300826160) (lf 119307817394313) (lf 119307817394313)) (lf 9445602263833815416992) (lf 2023655) (lf 711652310450946072)) (node (node (lf 11208532105) (lf 1071971072335527984) (lf 11208532105) (lf 11208532105)) (lf 130855776862350) (lf 3326247) (lf 8855337962174994251806))) (node (node (node (lf 2483101701) (lf 1080969471202066496) (lf 2483101701) (lf 2483101701)) (lf 16174686381) (lf 15638241477) (lf 3375473)) (node (node (lf 3288457225) (lf 1153014972490792972) (lf 3288457225) (lf 3288457225)) (lf 4094058539) (lf 1958119) (lf 878307492667850806)) (node (node (lf 1548429) (lf 140750240350270) (lf 1548429) (lf 1548429)) (lf 1026930679425286276) (lf 17181884606) (lf 8855256894083166552088)) (node (node (lf 828759099600830600) (lf 9003083065844430651448) (lf 828759099600830600) (lf 828759099600830600)) (lf 974919) (lf 3326265) (lf 100067101638710))) (node (node (node (lf 1006706695) (lf 131948912312396) (lf 1006706695) (lf 1006706695)) (lf 16443138213) (lf 1908841) (lf 3391869)) (node (node (lf 10182981044251920580612) (lf 936845489046159374) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 4362592311) (lf 132507191877809) (lf 107215269396544)) (node (node (lf 106113677910169) (lf 1153018272636338212) (lf 106113677910169) (lf 106113677910169)) (lf 128107132035269) (lf 3547567) (lf 927825091759816728)) (node (node (lf 130303739125901) (lf 140751448555582) (lf 130303739125901) (lf 130303739125901)) (lf 794713) (lf 3293511) (lf 11543412812))) (node (node (node (lf 13490135177) (lf 936825697433911304) (lf 13490135177) (lf 13490135177)) (lf 34638307680295) (lf 7181262891) (lf 83569326710808)) (node (node (lf 10671546515) (lf 114360216453156) (lf 10671546515) (lf 10671546515)) (lf 35738356260913) (lf 16443662515) (lf 113260637421646)) (node (node (lf 1417381) (lf 8707709972986590625834) (lf 1417381) (lf 1417381)) (lf 42336231399437) (lf 3522841) (lf 7084369466302363254814)) (node (node (lf 16040468651) (lf 1153055660864077932) (lf 16040468651) (lf 16040468651)) (lf 23623114846) (lf 3473749) (lf 8855301946572114755638)))) (node (node (node (node (lf 1204357) (lf 900825485033406528) (lf 1204357) (lf 1204357)) (lf 1071961176731369614) (lf 8929278100447367282850) (lf 3228009)) (node (node (lf 5301723147) (lf 936856483759947784) (lf 5301723147) (lf 5301723147)) (lf 12953526455) (lf 1648379043718709350) (lf 105564659515427)) (node (node (lf 7969822186296669536392) (lf 846777895753318456) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 614467) (lf 1693418338862825528) (lf 864785696656195608)) (node (node (lf 15637815463) (lf 1153052358302613552) (lf 15637815463) (lf 15637815463)) (lf 131955422773448) (lf 3326251) (lf 1080950779504328734))) (node (node (node (lf 2483200005) (lf 1080969472007602240) (lf 2483200005) (lf 2483200005)) (lf 11289920813158002606098) (lf 15906676901) (lf 3277173)) (node (node (lf 149536802717708) (lf 1153024868095590412) (lf 149536802717708) (lf 149536802717708)) (lf 8254890027) (lf 62129856946225) (lf 1080963973643681827)) (node (node (lf 10551960982613777399830) (lf 1071964474192019524) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 6912811079) (lf 17248952513) (lf 864774696976515096)) (node (node (lf 1044936280432230536) (lf 8707746011679214305340) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 1777863) (lf 3350935) (lf 105564659613760))) (node (node (node (lf 4764852231) (lf 1080977167783559246) (lf 4764852231) (lf 4764852231)) (lf 16443187349) (lf 16175145191) (lf 3539325)) (node (node (lf 1220755) (lf 936853185627668494) (lf 1220755) (lf 1220755)) (lf 12953575607) (lf 141303419347121) (lf 109964249694280)) (node (node (lf 319523) (lf 1153029267752779812) (lf 319523) (lf 319523)) (lf 7969930299079227113608) (lf 3375377) (lf 83571205898264)) (node (node (lf 130304812916909) (lf 1153049061109858372) (lf 130304812916909) (lf 130304812916909)) (lf 729113) (lf 3457353) (lf 113261241401422))) (node (node (node (lf 2885787659) (lf 738678308946083848) (lf 2885787659) (lf 2885787659)) (lf 93696104703966975552176150) (lf 1941613) (lf 107212585271320)) (node (node (lf 12282159239) (lf 140748629737510) (lf 12282159239) (lf 12282159239)) (lf 1441187619047702576) (lf 7852679253) (lf 131954482479188)) (node (node (lf 15369347237) (lf 1153025969620500522) (lf 15369347237) (lf 15369347237)) (lf 1495254455082893324) (lf 3473695) (lf 819742000042917918)) (node (lf 12819243151) (lf 942183) (lf 3424599) (lf 8855337975369133785142)))) (node (node (node (node (lf 1597575) (lf 105559559340096) (lf 1597575) (lf 1597575)) (lf 167133284139057) (lf 7047258181) (lf 3195245)) (node (node (lf 10671480971) (lf 1071971069651173384) (lf 10671480971) (lf 10671480971)) (lf 106115288719513) (lf 16175194347) (lf 13087637588)) (node (node (lf 253979) (lf 1062950677867495480) (lf 253979) (lf 253979)) (lf 46734412161093) (lf 1693417238545760312) (lf 94568201322520)) (node (node (lf 11879620745) (lf 8707718984583891894322) (lf 11879620745) (lf 11879620745)) (lf 64327135043605) (lf 3309873) (lf 86869740781598))) (node (node (node (lf 10000343173) (lf 1080973869248577608) (lf 10000343173) (lf 10000343173)) (lf 12685090995) (lf 9003074085041038983332) (lf 3408249)) (node (node (lf 1543675923) (lf 9003074034455920082956) (lf 1543675923) (lf 1543675923)) (lf 1548349) (lf 1657386792662138928) (lf 900827140743299136)) (node (node (lf 105014166282383) (lf 130855843659886) (lf 105014166282383) (lf 105014166282383)) (lf 57729259987013) (lf 3219847) (lf 900803494800850968)) (node (node (lf 15772000427) (lf 8707908141265799938108) (lf 15772000427) (lf 15772000427)) (lf 1630359) (lf 3506497) (lf 1080969475228827712))) (node (node (node (lf 11208302727) (lf 8322285652) (lf 11208302727) (lf 11208302727)) (lf 1098981675520901284) (lf 15638241481) (lf 94568201084952)) (node (node (lf 1237015) (lf 7010501419716539875348) (lf 1237015) (lf 1237015)) (lf 1581247) (lf 9445818464107210014896) (lf 113262784528460)) (node (node (lf 1368227) (lf 1153024869840420902) (lf 1368227) (lf 1368227)) (lf 8560262142083443753096) (lf 3178773) (lf 819749700785061918)) (node (node (lf 6936768500368374268044) (lf 1071986467645800556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1007643) (lf 3391821) (lf 131952938975328))) (node (node (node (lf 9597722763) (lf 1098966279136378888) (lf 9597722763) (lf 9597722763)) (lf 105015642841255) (lf 68727060930637) (lf 864777994168983582)) (node (node (lf 10330428896601853558792) (lf 114360619106346) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 141300197744825) (lf 13724936101522781798484) (lf 10939760736)) (node (node (lf 1324114368157466630) (lf 936852088397725744) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 12322920488879339945998) (lf 3195173) (lf 864777994974527518)) (node (lf 11476983951) (lf 1925349) (lf 3375457) (lf 100062001201206)))) (node (node (node (node (lf 7158066364012550996100) (lf 927847082797678656) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1581233) (lf 7852564517) (lf 3162479)) (node (node (lf 13892837519) (lf 936826797213990924) (lf 13892837519) (lf 13892837519)) (lf 1515673) (lf 16175194319) (lf 131952938975267)) (node (node (lf 12684894349) (lf 1062952876890751036) (lf 12684894349) (lf 12684894349)) (lf 97926681115941660810297348) (lf 1711436586065756220) (lf 7379517368183718068248)) (node (node (lf 15637717129) (lf 7010609525898806263864) (lf 15637717129) (lf 15637717129)) (lf 974937) (lf 3408183) (lf 864791195556511798))) (node (node (node (lf 11074117765) (lf 1080973870054113352) (lf 11074117765) (lf 11074117765)) (lf 12685041829) (lf 7047274535) (lf 3539321)) (node (node (lf 1220629) (lf 855771899660582926) (lf 1220629) (lf 1220629)) (lf 1581245) (lf 132507192107217) (lf 107215269298240)) (node (node (lf 855771900802154638) (lf 140753327358060) (lf 855771900802154638) (lf 855771900802154638)) (lf 12101532535098123534344) (lf 3293443) (lf 83568521478168)) (node (node (lf 130304007577771) (lf 1153051259596275772) (lf 130304007577771) (lf 130304007577771)) (lf 5973385289) (lf 3227973) (lf 109962706190408))) (node (node (node (lf 1677795333) (lf 140750105501756) (lf 1677795333) (lf 1677795333)) (lf 1499191) (lf 7449976939) (lf 107212584878104)) (node (node (lf 2080563207) (lf 1153024868632461332) (lf 2080563207) (lf 2080563207)) (lf 12819292319) (lf 1990771) (lf 13087244364)) (node (node (lf 160535408844834) (lf 936845490925207594) (lf 160535408844834) (lf 160535408844834)) (lf 7181295691) (lf 3375385) (lf 94568603877406)) (node (node (lf 8707709976289488437388) (lf 1153051262549065832) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 778271) (lf 3457359) (lf 864791189114060854))) (node (node (node (lf 5167489035) (lf 936842190108573704) (lf 5167489035) (lf 5167489035)) (lf 9076653869361651826838) (lf 132507057823917) (lf 107212987531294)) (node (node (lf 10330573028832560988168) (lf 846773497706807344) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 141300197630113) (lf 974951) (lf 6715326495137909162008)) (node (node (lf 12282290311) (lf 936856486444302384) (lf 12282290311) (lf 12282290311)) (lf 130855844044998) (lf 3326245) (lf 8855301933377975222302)) (node (lf 16040419471) (lf 1925351) (lf 3490145) (lf 927841587118587958))))))
set_option maxRecDepth 524288 in
private def p19118 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c43d8435047a2262010c42b000e21ec0108033147d10d60a6841f02bd071643e815b047608dc11e886d110e22640e2887f05462234130c89b0a46225c22184650a750716003887b029a221c017815d0af218cc30c841f038a11b4235863108690716003887b029a2204443802f02ba15dc321859308ba219c052886b00f606e413081df03fe223444b82e7042e12c4449842303891176003887b029a2204017815d0af218cc2d68619083e01e40dc81c7112a146c21a81fd111a0b9c15d4435912a225c4f683f188be11e2130c48b110107160fd81b9111a071444382e7042e094e255848084a300ac0c242498546221a11fc575000e21ec015800710f606160a6815c80d700ac006c14d08320592003c00d110e094c44c8007030a22140c48a20801b001c0c48893030a221452c800c805318cc307400d84c2287a003c0070472220c003826110fe0a9c1248886800f098443e887f02a2221403580071106098c0ba85830a6e1664517826110fe0544128886d017208bc2708566800f10d4442888107e201ac130887d10fe08fc44382471132001c44a84630a36003429d4007886a06bc214800708d212ec0b38482800f059c0358435035e2214003826110fa21fc440889708ca117411f853b0a6a155c2c8821713da05a4122824710da0224014453b82a216042c48177094700140d9445d886a22041f8c2eb1439081e1758216833b128c207406b90fa110c44b826110fe289444d85231119003629a85ab0575001e0068007147900360ce80071106059c00c8261086a21f443f8151110a06bc214823f048e221c44c806b0b1214d42d5800d0886225c103886b009a05cc12f843511020bac0aa82bb0a3608d444a84031485081e130887f040e0fbe151888c801b10d44408885000e220c00681af047e221c175826100d6162429a8591042e155c122886d048e067443e887f02a205d4508826510d6223403b8207005227b2035c19d00d6098443e887f02a206cc51283ed08ca2234508861c833b001c441816700d6098443f81510b0614dc2c581b308ba118c44a842f0472091c4428a431131001e035826110fa21fc0a880070b0614dc2c5859903660a9c1f8888704a2092443688850172098c117400780d6001c130843510fa21fc0a8888102ea2844131826710d62214446819d040e224c44b84b108ca06cc2c585370c42123a003c26110fa21fc0a883ed07de10fc0d988930b1616340ce85370a7622142c1859b04c6001c0b94a418b1a161450846318a362252299c5330015098621a8881149e221413082eb05d2221c446825104a608fc4368899110602e42708153148221f4131822f0b3214dc2c1863102e929065278885086a220413082e903ea2232130c261111a290421a888114aa053c130888d149e221421a888103fa07ec4358a510b0214d42c88217149227b2130ca4f110a294c29a858104c2291443e4261948e09840b38a5b0312224c21a8a571101296e0bd87a884c306244498a4f110a09844418a59848e142c44c4a5783f212c444b4a47886a220452a8a530a6a16045238a4f110a10d4235846d112e13640c4887d029e0994221817494a7294c21a888114ab01e403d8a1294a7164421a88811492291c23689ed042d291e0b38a469493059c5244a51948a0134446863102ed293e528846d149d29460c2887d029e067444984351102225c25881670492093411c88871132220c20a84e1149e11ac44a84d90a361a8451c4a4f8492221c11c8883054222340b38435110205540dc81fb00f2284a526c6330b59292e0a7817502ee099c026888d03f621aa318c4430c6129262358a4782aa06e2522c14f04ca05d40b98443009a225c0ff886a9487120c44d84c9144129060fa887c947f28d4447456784a622622a3c0ff0a8e159a51ec239110518c60fe88968a8313dc06485410c61287e50f887e9477166c319858c9473117c21c847907e618543208604946f0a84446402990ce10bc4438899086a220405f82a3014a223444d887510d600a426484808053219c4368029080a28dc1cb8329111d28de09b82fb019603c40a54a3586220ca2519c2031119122e0fd848a9463190c2c94a2f854e221a516c5350b1206ca30ec897040e21aa2a2c5450c3928ae32085808b0b14ec2c24a2981de09fa513c5830c86162a512c2a30562220c50ec23f110d10d650e8899144a289c4468a1d11320a8421a4a27943a2264129888703c621fc1238a1e944b094c4434435848e220a021c311008610d4193455d829e05d22a0c5410ab9288e3208588943b287444281991443142c4494007800e08ba50fc2a7110516fe2a586330b7d287611c82491106221c15382a110fe078c4464a1b8c3228663198578942f107450ac02f02c9284e433848b814a21aa0eac1d5090f121c1fb848a942305440268176941f153c506c6510ad1282e024843f02ed2826161816d01aa0972503c4e7084a13e2502c2f10b9f18e431d85b486af18ac2e7435186ae0ebc1a84a0387a2043a500c5f913ff19242f149fd8c9217e24fdc35906d90e161998384822315a4328855e821304441d9810893f310e4232849093ef039c0a049f580ce0d4a4f9c3cf051214424f7c2cb13dd27c61ed83bd07c927be070812e93db225c44a84af110127ae1ed83e187920f824f4c14d02c1) (ReplayFast.packedGroup 6 0x34c0864581875203e22bcc06101f10f8e1e283e288bb16c42db86510c0215a42ff845d025d15ce1f080d90c0604bc2b8c5bb0ae5159e31d85a08acb03ec29dc5fb0a6f18ec2b1453588ee279a0aec15d025d099e13382ec89ef16dc30085ff07c9137e24d837e899f0b6409d43e987d215a2262c57104ce0bba253c0e10495128e48882eb1201126630085fe8223044407d449781b2092a245c49d0a5511ce24684b688bb0e841f244358942129c20743ef8a320ae428f43eb892e126420743e98ca217da168c2d101da04ea0e7c3c30726073a139c5ff04cf18042db40d18ca216c417640cd81a2033400f42618c92191a125c3df0592045c09742438bc6090632485ca847f18ec2f241e387260ef41ce81d5940227c20e7c39d01f607162f186490ac106b6071810c82f3147c1f2817593fa191a0b2c5190a3d058e300857082c317fc300863c82bb0bb4093c5690ca216c208fc03302c1008614583cf01fd003e2848526801318f4003c6010ac9000e08f888d0012220c158887f000e07dc001800f14262202007c11f111a002444182a1024e221a003c11f111a002444182b110fe001c43d814d10fa099c010886b03fe225c221800f02e90086003887b10fa0024441811f111a099c0a6804d001e05ca001c11f111a0024441800710f605340108899083e1384158887f03ca07840f3886b10fa225c0268267088605e42c085830c82190c2ba8599045e000c0b1402182ba190c2bb802082bb160c0ae8885049605920aec11f111a0024441823f02b9059644380091106047c51b415d856221fa08fc00710f6053408f887d03ea080c100887f112e21ac124858d0c6615e4010411f823e057443f411f8012220c0fe88970886292c007c1650b010026003887b029a002444280210aea19042c0800f10fa047c44681ad10fe07ec528886a835b047c446800f10fa057601085750c82098208fc00f10fa00842ba86410b1216040048885000e21ec0a68265148a05d40b9887f07da128a007c00f111a00842ba86410b12001c43d814d03ea080c100827310fd003e01085750c821624003887b001e22040a6811f10ce0294435820503ee225c43f84650481047e00788810012221417480210aea15dc32086430b12164c10b81ad10fe047c435820502b9047e01085750c82162443a81c5023e221a0d6c00f02b607e44f6818b88d601e40e381b882bb12ac003887b029a225c4f68465054606cc443806f03aa219a007c00f03c621fc003887b03d207bc0e7887c824729342bc400f911a0024442800f110e00842ba86410b020a8c0ae400f800e21ec446818b1126106400481ad024615d43208589001e2254003887b029a07840f5887f10d6118c194424180de06ca007c00f1136133c2434123800e21ec0a6812283170024442818f10fa099412188870482001c43d814d02ea05cc221804d0315090e0048885004215d432085810546291443f42418b0219042ba800710f605341218241113221b420f8a1482cb19042ba80208247048c0b1415d847e21fa007c00f00122214003887b029a05740b2887e82bb001c43d83e902ba21f21f4c88703d20fba139c89710d6092623283288043001c43d814d0041003e139800f10fd05760ae81ef039f21ac0e6c04d029a07340bb83e907da057c11d8328839b05342c085830c82190c2ba858b02be0fac194415d911a003c124402182be10d40ae841d1132008444a400f800e21ec0a681cf039a22540078866865301c40d942758ab6188c2bd427380122214003887b029a05960df81bd112a219c20e802b02ca15d43208581047f07840f1887d148a223211dca230ae908de2fa85c0832728ac2ba418b912e07cc435400f88c601bc516823e8013001c43d823d1132107c11d886d005e08dc443819302b605340b285750c82160422e8009001e08d412f827304ea223443e82a310fe01e4239846d03ca225c4358443009a05e2007c00710f6053420f802f02ca15ec311855b02b602d4064801d001e00641cb888f0652062c43f432988e60fdc194418b872e223c003887b029a107c01781650af218cc30c818b084e10b444988950a360fc4151889703e222320c5c397111e007400783288013219c11d886d08ba001c43d814d047a226420f802f02ca15ec311855b0326056c0d0818b0522224c43e8235001e007405a80c9072e223c21f800710f6053420f802f02ca15dc321860d06520c942168335112a1134277800888bb064c11d886d046e221c11e889907f2100c20484df0342224c0c5887d1136122c44a800710f6053420f802f02ca15e4319861908ba0864242448b800e21ec0a6841f005e059421f857b0c4618bc2bb86430c1a146c27b8397111e122c004886700820ca2239c1bd03710026003887b029a00bc0b285790c6610fc2a585750c8218142c084c5001200141f984730105131621f800710f605340bb448b889a0cd419143f1895a0fc222ec00710f6107c25584c5099e1172241c4ad1471117644b88950a360fc20e2c0710915064e0e281930a6a21fc241845d0aea19042c4848b00e221ac10083ee8a6b224c44081c503f207d444b888d096208dc443845d05ce12ee2bb8a31042d122e003887b029a06cc23282a31466225a0e2c1c50c8215d422e4483846e221a091c02f005621b4091886688bb)) (q (ReplayFast.packedGroup 6 0x11a424245e989e60ef404783e50ca217ec05f85d7021604241db82830bd21442440c05703510ed61da83868f3f17941ce45658aca0f92387c061148d1a4625483868d1f01041934599911e1472047c70f079e023c3d9458180ee0222047c7b90b021664047875909e622043878a4b0b361e7a30fc3b90275023e3da870f0b32036427981c50186030405f83e50bf2180c4ff82610aaa0e6444b808f0f5a0c5c3d7408f89562204348868f025201f404780ab0f62022c1c48a428b33220438787b507ca17ec2eb89fd0eb218cc30f85990f3d27f638780610f5a13cc22c805b07ca28bc32885f70bf60c5407a8a0d0202175c1a8851107120e9c52b87b0838b07141ce463b895218ea2c0c88113f90d061a0833f072e160252dc47706de0f4c28e4a3d875203fa440c7b50e1e0f241f285fb0bae052c51e87b90f6618cc440879e947b28f43d94a55948a1eba51eca3d0e1e1ed41e483e50bf6175c0a58a5509861ee4319879f0b2f142416f852c811f02ac0598093011e085c29fc53f0b2d296602a806894af0364300c0950c0116b62d6856e94ab052c38787b507921edc51e87b907ca17ec29b838d0f5e121c2988a55013e226450a879e94ab11dc3da870f07920f942fd85d70f66194431980f50f3e0a444d24a5387561442528c08b0155293e14886388be717cc3064009913200244414243806e01a2074c34104860e6205ec0e90179293608b812c9497226400489f29493045c4464a478792112c1a0833f07520e9c07c83970a19220e144888294870ccc1c04a3d82961c3c3da83c90f7228f43d78a430f5a1ecc522c317145d290e38787b90f6a0f241f285fb0bae187c22c87b30e1e0f241f286030aaa17ec2eb85f904c213cc3198a2f0f3e0c5416f83510282016c04580ab06d228ca51cc32b066628e244cc0db051203fa30fc0ed1132187a51fc32d06e9174e2e9860c947b1ee43db87af090e11dc29889d89473285c3d84a3780760c92519c5190a3928c6279858b8896162a303c0ef0c0d28be2798a0193e228041cc4a2d82e206aa514c39b13fe17e41f249fd8f7227f43d74a2581ce007a4fec7b7090e14c44fe4a21859a04ba05ec2310179172e1e184f3073a073c4ff83ab0b95285e1ac837494270f541ba465189e60f94500839c8c930aac1ec46438a7e0fca320c427064d07160e280f88c7705ec108463982f609fa0bfc17f145118b6316850c8aaf14cc2ab463389e627ca316c3a7067518ae22585168c4b04b4311ca0d0bee0f921b9c35906e5187e4f9879e8c2f111c0d8461382f609e2304c16b02d228d2303c0e9003d18061ee8a1289ef0f6c27b445d87b611722ecc3890bb1047e210811e87e3104c1f84329829e0ca22fac14d142d04c61ef813082e7053c0b9422f82a608ba0bbc14f02ed06ce0a881b2863b0c2c18e431f86160c7a0afc14d02bd0dd61ee8374873b0e4c1ce439987260e621f3c3db07cd04d61ef8134825b0f7c096413387be04ca1bcc3dd06f10dce1ee837286ef0f741bb45538c02154a29cc6330a71174e32185d28b7b190c2de45598c8615622bbc6430aed17ce32186168aa318ac2a843ad8c760eb22ebc63b0c71174632485d08b8b19242eb44e38ca2138a1ecc65107b116a632885a88b5f16bc2e245f18b5e18922f7c5af0c25170e2d785c286c717d41b143318bea0cc22a4c5f50a91156e311855a8a67190429945ed8c82187a271c62d09c50fce30483f28ba7181c1f943d98be20f622e8c5f307b10eb62f783ac8b8f17b41d643638ba20d8a2e2c5d306c50cc62e383308a871714198400b8a86002a29ec53d001514e629c800a87c70f6c1f14a1f81c204be1ef812e943b050c071813a93e714044f949ef87be27ba267c145099d09260a8824886470c44191432586220c92193c311064d06e60ac81b8846b056c11a42d1828a0b420c5c1590315285616f80ed0281284e09683d506e927f623b893e93db0f241f0c3db07c203fa44dc3c90a8e27c22b1c3db01ee0f862b1863b0bf60f822a3c5470c05226627987b2912f0adc0b2489581b609c2449c3330775223e2dd864c84830cb44fd833d0482175a1f2c3db07c918be1e3862f0a3d22361ef80d9025d173631d85cc910f158c31d85b505d921f624e887c910b0b7429648838a021452440c2df001d21fe03e836e90fb0b84294487b820217221cdc393073517fe1ef85fe90db0cb419f486b812a1ec229fc00b0bea14fa2b9c3df0ae5219e06c80fa8bd313ec28083bb01ca1e7a2ecc33309bd16ee30085e88aab16ec2aa41018ca2176207bc101074203da323c5370b6918c630185b905e518a63158628870b0e241c2415d87be0572317c51104f709ec32341278592036417681270495188613085b28c330f3c30c45e58bca144230ec49d0a61186607d80090a2109ee324863684f309e41dc827a8b17162c286460f872613cc1ce460585720bb22c4c0e5052616222ffc12f024e0bc22f5c4ad0a3917964ff863682f30f6c1e381788bc702cc10985df85ae0c022cec6510b39172e31b85108943128428145c185ae249a283c6510bd60eb2281c5030a0e103a068c2cb01a2129a139c27305e115a6258851481a315a415c80d08b7316ec2dc42678bfe0ae413345ad8c56177a2d5c06101fd168614e81088b3703b42ccc2db0275162e1d3833e8b13) (ReplayFast.packedGroup 6 0x17bc2bf4a4d8ad6290a516c3b3076e0d4a512c0e9143d27f62238a2c9187064c0bb43e987d227aa446c3bd0ac91f6e043801e8fa705c413847cd81ce04ea3e5c37d07190dde1ac83768f8703ac51247c1844a121a30fc2d90c3e0b6429345e589e617923dfc4770a3214823dec3170bcb17941cc47ad814e230a088c117059a03840888a1e8f4307fc2964713878e1c4a3cfc0d902222232389c3c1079e1d2a388c5c506dd1c3e0a8811e8577057c091c12305751a8606d80fa8d3f0c5c1cd469b8a2205860b083e48d330f3c2eb85370a2a0eac07d4657844a077a31dc3c109e61e7a300c2cb0b5f13dc1764513944606ca239c4f30a2101ee03d801e8787027c1c34361843e299a0e7c509091503fe27585d713e5002e2ce855e801310cc27c4007811e0f0c004800705a6142407f800b0e3103fe284808f05a603fc00587d681ff142416980ff00161f4a07fc50905a6051407f800b0ec503fe28482d301fe002c3ed40ff8a120b4c00580d907260f6c34f86a109e628bc4f885f70bf228344ff8261073a030c06081170a3204b41ec851d011a0254048846106ca1eb2005c52f0915001e0a280070e2a1c5c38986fc800f051400387610ebe1d945378a6c800f0f0c1ef80d90016073c3e887d90f4e1f041c982890a02018427980ff0abe1584003850713fe18f41cc83370a25073e00580d9078611cc3df87a500c20a244f6400b81b20f7c1e183350b5e1a6434d87d70fa21f643d383930512140427981cf0186030408b8519148615ac2b689ff0ba2175c29b83ad0732144c07f804b0bb2105c21e87cd089a0d842f7800a8b5f11cc3d285a7949a0f92239c4730a5e0a6c06c83e50bee283408b82bf045604bc162830288e71f6c53787a881d30fa44f84009801211cc3e087170fb201843e883c309e6112c07483170f910a362798a4a833b0b5c254852a801f0ee40a0400987b611cc1e1808f028a002432b87110e2a1c6c37e8a4508960e4c4f884f30bee17e42fd8a0d020209842eb85170a1a0eac2808601022e1464146812d0a3a0f642d3808d08e216ba004c08f028a11cc1e18009001e1d7c3df89eb01b2018422585f70bf628342eb85cd0a6e0a5419f80f9074e02fc15f850d09d60b4c10f819c801f023c1e18473001205144f885fb0bae173429b870f0eb6023c4f885fb0bae173429b870f0bee0b4c50680d9022e04b4007808b012a0bfc31d87bc80131e843df87a500c2112c00447a193e217ec2eb85cd0a6e1e8438787c28f43175c31987a100c217a20c0c181003d1c4e510870c8d2b05ec0d4445188a2115c20745a58c120972239c08f0536169438a87d113d617e413087d5078611cc28c851d08ee1f1a239c2bf0fa227ac275847313fa29f43d2447389d60afc0a2875f01b21f444f585fd0c5217ec29b85f7141a0bfc17d87130f4a067405f80fb01f2142c08b812d0116029c0bd84730421067606c86950d2e097412c816b0466045c096808b012a05ec108819d0f95169604783c30536169438d87d913e217ec2eb85f7141a05143b28a7b14f229fc06c82d30a1214ac08b812d012a29da53fc9f30f5529e60a2876505fe0bec4f98a790f5529ee15f87d913e217dc50684eb13fa1eac53d8a7d85a6299253dc1450eca0bfc17d8a7981b2045c096808b012a05ec1088a7789521f3a4fec21f0e2717ec2eb82890a02220c2238a668b4b023c1e189fd0e2e051437e8a210e1a1694007c2d3001d169604781450dfa288438689f10bf227fc1ed839305fe0bec279811707320e7401885f7141a1c4c09683a90b491c4e04580950c761c4a538c4a904210fce1f98237063929362fb8a0d1485288607089f10bee283408b8a2093fb27f404784f3028a1d8406c8a4d14e215aa526ca4d011602543e68a7586661a42539c00701fd27f6047829b13e217e413089fd09e629cc4f885f7141a023c08b888d057e0b1453249fd93e217e413089fd09e629ce04781450a32147423b875c93fb023c17d82ff13e217e413085f7141a29cc06c84f3022e04b44fe808b012a18ec3e24a7394e627c42fc826109e629bc4fe87a294e71e9c27989f30c6e29c613089fd0f9129be4f885fb0bae18ca536c1450ead29ae04a80aa94d302540964a678bf614dc2fb859d01b603ec07f80bf00b609640d7822d02e209ba532c21f06050f0e1e1871507921f421e1c3c3077a1c5a46dc9e90b8615fa252c981072e236a0cec4a50339298e216832694c3191428e4a3f812a28fa52fc51907b11d6614f810c8c7f1d6409645718ae218fa52ec49907c9295614f8108948f0ccc1bf4a3987a60dba518c49907cd28a61ac83d882170ec41dc810a90d7010419247b9877204323dbc32d06e51ed61de831714511ece0a0809b812e026c00f4601865a18022d2c3ab0bf6175c2fb85110a0e038406e828d018a15642d247b186f2029c25b47ad8b5e002a2f4c5cd0bae28c2047c7b50f72023c3d687b3077a2952047c08f0f6a1edc03385e88f5f0954503825c8eb30ea41ba45e98f661ee43ac808f07a217a23acc08f07a20ef40a187590f5e0f942fb85fb0202175c2798a2f062a21ac1a783530712111c3d8850d012a0d641d3837490d70ccc4358a3894870b3408b8a1e8f6f1ed43d987b7077a0f942fc82610f7213cc3d789fd88ee28ca44bc37906ee0ea41ea812c911f))) (q (q (ReplayFast.packedGroup 6 0xedc1dc80eb00ee14b400f87cb0e3118f6335863d0f0e02fc1e3874d0512159606d85648f0f0b44401463d8cd618f4168874d10060afc06d828909d627ac4f685fb00b6175c14d84e304ba111c3048a768cd718f4279866b017e1e1c3aa828901b622323c3c2d1101519ae15f863d09e60b440a2880b0eaa0a2406d84eb111a0e5c2d2c29b0b4a244a31ec2d10cd61d3431e88028cd70b443358755101618f64f9863d093227aa38cc035069d19ae1e382d1028a0f942a185f9062a27fc30780bf099e03ac07383c707ca17ec2eb82bf02520f1c3c3850113e61434335866d088e28b438c803515751e1e35886b30f52265c55d477f81160e1a2e3c8110d0e209a087c299021d0d861b0882f06c21dfc2e3882a8e4f13cc41346af8586023a2e3c6af104d0d8642983610b8e1c9c3cc45a18292034c2d04727878e05243ca84f30d0e181c3c342978a120b4c07282970292178c084470990061a1c3f745c78292034c15f829d02121ee42e380e505a6178e56083008b8f034c0a483df0bc6201c28080e1022e1464166885507260f0429f856b0b8e04d4195808b15b20e4404a8381109d14fe13089ff078213cc1cc853f0a2d1a1e18b8a008bc70f1c15f80d3152e052414e810900b601f41f286030aaa178a1b0c3610e121c9c3b8879910a60f3c1f285f90a32142416986890d0e1e5413089ff09e6183c28e80bf08de08c456b47278f321c244298a6f0f290d861b0875110a61c9c14782bf079e1bcc37a82d30a12146442580bf01aa033c42a84f30b3211bc0bf87d7003e059c042865694e312a4296486b87060e1c199839090971424169828f057e1bcc37a87d70462059c12e842b0907120c29647278ea21c9c42947db817e18ec42a4727900e0a2428082bf01b20f3c3938a43059a15b42eb85670a2209b4275822d05360962393c0bf0b9621521b0c36110a61c9c357874c84630a3c15f822502ce05fc12a81d90cae08c403c87da8e4f0f1c1f285f7141a1abc06c82d3022e04b40458095043e05ec538884a8d5f0f1c1f283930a8613cc2fc82610bee0f7c08b851907b214fe1b2851c86c3214c1e383e50bf614dc1b080bf0ca21d34401828910cd0d8614d82bf078e0f942fd85d70a7e1d344018501051227cc27184eb088e0d8229fc2bf078e0f9430185550bee28342a1831b0a7e290c393453f8a860c2c3288a6f01821abc3d4816711fa09743d7842b1132195c02d807d016602ac10b8091011a14fa429c85b0f3a214c3aa8aef0292216415f858907a220fc4358317072224a2577c80b15db0f1c2d3485390b627ac2fb8a0d1486202c06c8117149204b4162808b012a214c0b4c17b043e29c2032c06502d2069a575ca0d1491264e29d89ea90d721ac4c9832495d30ae409345ad86b2025409685ad06e92b9e31082f281fb059c06d85010bae159c07e89f304da02fc275822d04b517fe08b82c90bfd2b961e7828b0a292b8e1b4897e95af2b5c3b24ae182f608640b3896d069a1a524d5c49d05ba0842303c0d315b1082610c817b0c0e06d41044997810e0b0c4c9c0d5025125b61488167034d258e4b1896d132e0a9c4d549639326259c150896293270ac4151899295bf28b430481b08f730ec43dc4add884e28d228bc3930ba1143e287839f0a2d2b6e08b8a5e93a70f044e9463985ba142407282990c7119d604c83868ce719cc33a801e8d171a2c346801e95b3019c52a475981a61d6256bc4770ec52b3e18b85e494970b0c4cf40fd81b614041e785d70a6e159c27180fd04e2111c02d817102ce06aa522c3cf149528be1e28a448c570f14315448588d6121244cc29b159d220e20c815e8a870ef451744e3879e220a1cac3cf11310d8e1ca84e2861f0c3c1b1430d861a150a198c30d0661047e0a6811e845708ac181c52f06050e9650683df0a32092c08b83a507b106b60a181ac91fb097412a84e709f1128e15c87be85cb128c17282e711f92b5614e830095a713cc4f149d389e616624e8c9d1130612bc4e94a8d951a1bd24fac3d106220c4c22c89f495a30c4c2848ad08e230d6438889f095a303941dd40e981d204ba242c1bf09092b3e0b3822503612b361458a7c9597120c29245998b320e72328c3c70ca12b2604a8132958f0104562c42d14692b0e02d80b29417053c5054ac1831a09fa13ac27501892afe2a4857c848b091408d81d6957b015c02a820c9577021400f4181836a060255cc4630365144e2328512956f117c23d419383262a9a324c2a90c912ad6069814a956701245524ab184ca1572557c07103652ab623281b2955712c4554c43908992a9e0268aa5888605da551c4ab09051a56148869495430cd41c54a9f809a10fc0bb426b8bde161a11dc23b036509a613583ab04d12a7601389e89537107454d8a1b08f529b621c841914da2a6e01589e895330d240214a97829204a254ac0950c4604c2241c46909010d2e2098482864f00ec213834b064d2a4e19a845a95230974547c0bb04692a3622586d095170894181496f854e25ba544c5550c052a1e15888fa950b029c4624a8383ee06aa540c3c900c20f9429d88988c2318442264a7f8716137626e837d09ad174e2e9844c82a7053c0a9826e8e231c442fc4a7d879e03ea53dc0a7119929e62238514860b14bc16c83048943149c250852894ef28b42674a6d889a) (ReplayFast.packedGroup 6 0x18761f788088533039403382991405043e072810e86770f2c18b83990a160cea1d6c359059d02061e0839306b20f7c19683170c3a176c2ee85c513fe0eb41b6869f01ba037c040807f0a7918b60bd81aa8bcf07640eb846f10fd0d5e1cc85e713fe0d5c31b862c8e332814288462185720b241f7862105d91bde10a82f28123024429946c9814e0cf230ec359147d049e10e81268bbf059c04745d18a122212245c50905ba122a2d6ca0f015d15c610c86c88aa7086409343a382f608844d5411587be0d6404a85ad025a0e8c2e8856a8227142416e852a809f013c08981150a7b14f42ad80c48a7f1404143851081fb03f43a9801901fa1cc41fa85278e4a100614380d085ff0a1c070815c824f05ec4b640fd87ea0bfc14582c901b2049c20085ff042603f2241c25d085623f222dc4f30a3d03f614580d915d2092c40480fd0ad9100657487d8824f0adc09342ff803220b41fa87e500320bfc279882487eb00641d9c50905ba149c30e852c86370b2441242f985921cc214bc28b15d109161fa855282230fec200845a80330afc088814901a60a742d08019152d08c61c384c30701006614b85df0032065c1184019806a00641d9423191fa0c6c12a420f87be045c28c853e838b07d40d4411185360442032c06504110446118811104361f62088c2310ea60b8c33582bf038a13ac3ec82450222083c17c811b060d0be637c84ab05f10916171866b095620dc11881c5057e1d4c27587d90ae20914088c809022202fc17a424594121bdc37c84ab05a61424241816f04ae097412280bb036a1e522b8c20f02ce2a4412b41c584620b8c3358713057e1d4c42b80d90df20bfc404821f0a120b4c25582e3041e001c0b382f9017e046c0e2830700b6120c21181b085f3059c16982f90c220972291c46b03710bfe4f9857114850be6112871884630be415f84eb04620bfc17187c1105e046c291482f84620bfc17c84eb09e61f0414d82bf08ee02fc48b88f9105e1f423e0c29b057e12ac2438837044a059c12b8a8f041e0914235848108461a52320c3470c81195e14d88b68a47001c183c1670cad0be6118811d04620bfc23b84ab017e0be4183885505360b04112830105a6148c47c8975134e12c4287863704c228ca183c29b057e0c1c3e089e685f30a6c11882ff08ee12ac05f8611057e22dc16988f9134a0be442748f991f214644e9880091f30a2428c89d30e9522de10f830090ab121c49e484b8066108446d831e8fdf11ac240455387fe12022a1c879150a241a17fc2e30cd50b3e04a837484ef150c11ec8fd0f5e09540d483f904ee08d2118c29b047a0b3c11841cb8396121a167c2bf05c60b3a17ac16704b908f611882e30cd611dc3f78611057e0bfc17e82f5137e08f44e442ff857e0b8c33582ff10a90d860ac88fd03be0fec03c8087017a14243ca42ff85c61fbc3358231057e0bfc003861109d611dc0b387af03be076444c81a900fa021c02d817b03ee07e41b085190a3a19143268a0d0aa6290c53587fd06660e1a118c29b04611bae49282a311f108c63f782e30cd611dc4ce8a010e2608c43a5839309e61464425851d0c9a16ec1cc8367116e1bac427871703920972375c2c10e2d08c649e84f30dd61bb448b828910021f4416985090461280624382c1025220ec2ef499d85c619ac15f84eb043e213a489c1bd0f65213e23b884f060122360208a348c2320dc308488181b229a211ec23d0542267242ac4eb08ee213c53248538a1214aa427c2c505a6146428e8645141a29245218724909714643ed8a609077074424347198a121c6241bc3f908061202417c2d3104f086c18047ef85c612ac33547db87be2b6a3dcc3c1079620d2307c7130c1e1d2a088c289079e04423d9c07901111e560bf801e8c2310ac27c4567851214042eb856713e609b4275822d04b11566223805b1131111617a8920813b027400f404b887a012c198c3310c210c6e1fc8234861b135c24f838a80a70e4c1ce83990a0e02e418d8053088a03142ac830c86c30d840d847878a5e250a181c22906051ce6147830385a60c0a393c277035119ae33583408e330afc0b3823102b20762384c47d081d0d864408068859f0d8412e420f859e0c020c0c2110302083a379c4590d93059c34a41cf85a614bc0e7466b857e171e16b829b04550d860b3800686830d841a083b710560f1c0a1882f0e4e181c2e343b781c6133a1d9c22501110d061b083b310561ccc1db881100c2209c1e383e50bf614dc2e68687062e0d0419e850b075227b21dbc361076620ac39983b70fce209c537882e876f0d841d983b7019e035407686cb0d9218f616f87b2876f0d841d9882706c20ecc1db882e8a8700fc0b38088876f0d841d9853109e603b441583c70e660f942a185f90bf6180c18a82610bae1554328808f05860edc288850f09f60eac22389ed00b60b7c29583510f9605021dbc28301ea059c3d785190a3a0da405982130d290ece16883b3076e1d44403883b079e0a2416888070a02216c5678854876f0edc3c3874d150220da1dbc3c705a20edc31e868709e62a043aa463d85a20edc41f8a6f0e710ede1e3870909e6202a1d9c63d0ea2215416888070a020a241d987db10b50ece16888070a020a2415f83cf0de61bd40a2812910b6179418a814505b2133c3e6813d0766)) (q (ReplayFast.packedGroup 6 0x14c41f484330fd216bc28482dd07e910ce08b83c7041e1f8c28482dd0b5e16b429543e98c721f7a1ebc3c707ca17dc5068a430bf20f5c31c87e887af290c1eb820f06561f8a1ebc32b0fbd0f4e06c828b0bfd0026004825486f301f4561436d8a320f940ba852082c30e5c40240fd850e0b2c07e816106da0adc275822d053e096214ac0671405069e04a8101141a0f5c1e9863e80cb0afc2e38064813b01841f04099813202720b5c5bd0c1903be04a889680cb05241e3806501de0f942fb8a0d14860b5c0d3816b0e510826284852c834f0f1c1f285f7141a290c16b85f902d61c84107872281df045c03280d907d2292409682c5011612a4077416b8a1229c2077c3b50a5902f606780bc80cb052417183c7022e019433588410e86025406c862480cb045c0a483c707ca17dc506806501de1d242d7874481df290c08b80d9149204b4162808b012a1ba437387ff043e05ec14a8279042208cc07784350866109434a40ef852a09fc077817b043e0afc119843502d6097434a81a708ae090a032c3c707ca17dc50685fb0b9a175c2fc82610202045c0a4851900ca082428e84770e7a025409683a90756176c1bc4209878e13cc3a385af0e7d01961308a43022e0364524812d058a022c04a85190412162c28e847710621fcc36a86d70f8a05ec14a827f043e0192104c4eb09e60524171829b0dc21b8c3fd800704fe2824104458b80c2162a2edc5eb0a1916be1f285f7141a04041ac80950c7d16b6254881c8b530b343f145a3868220622b9c027083a27a229ec41d02bd149e143828b0e490bbe22e82ee89db17c42c343738bee04041b9449b8aee27a2140c15b02ae0a02239c23308a11006196833c87eb14ac2548822875f0b342b943a581a60afc54b439d852209fa17cc3c108e50206279808085d70f2c56742b5878213cc29f822f84f60fba027c22f009e08f600c8848845f08bc11e82c9022e0f1c02782b5050e2a543ff83e50bee2834125813101ae022c3ac83af0d210ad61648117078e0ad415b85a7078e013c3d580d3100a0f9407485fb0756175c28884eb00a50ad616483c70b5d08f61e3804f0c460b2408b89ef14921ca2117c639009e08bc11e828b05920ad4175871b05ba086448042b5856a1c6a17ac17b13550ad61618162847b02fc1e3804f022e0b243cf874f13e211742fb85f90bf60bb41788a0d13fe175c15b821304960e7438d83ab09d61454223829102ce24443938256845f013c15a8283051602f408b82c908ba08f415b81290e36021410c822e847b02f417782130e360b0c0b3823d12350ad602782c9022e02f413b845d05da0bc415b821302521c6c0428291045d0ace2d6813084ef0b2406fc3c70c462922027c04f00e6037c143825f80321fda06fc3f508022002027c639009d01ce20080de809f01cc02782970a4d013e14b80df009e126a039c29704be037c039422f84ee0b9206fc3c707ca17e413085f70b52283408b82c9057208ba039c2e30cce199417c81170e261d2c27983ef0c8a193450683a50b76092c098860f0732037406f8073006214f2117c51907de0e9412582b502620acc29084ed08c2037403882f5045d013e27983c107260f7c28082870596038429f85e50c7618d41858031141a167428389ef0266054c02744c589e60fba24dc4010e450fd6279862087ab02fc31d412f898a04ba13fc17b0a120b7413f43ad834a24ca1b6c50101c209b452e85a282c3058429f43618be215fa1abc3c70d350cae24e85d086370e8452942f5947606ca14cc0d9025908fe24f84d682c70b7448d415d85960caa07ec3c7050e1802068c3170bc1020618b844b06ad014e14f82f4803303f4040805300320a1c31c88008033014c040885700320344400401980a603f400c831b0102215c14982b905ba292c3e8405380a60204279815d050e0fd4404415d80a613cc07e84eb053202041fa82c910121404070883d062e058c136822d01a6045c0ae82b706c1058e07082cb0b3e168c2ce85c502c616c450f813305e20f54052836c80a7020407e80f1047e0a1c24d82cb050e14041e087bd00a508fe1fa880107ea0a643f68081062e178411f864b0c390a660408299075a0a1c2ed83ad050603f40408299050e019c0698a0301ae092c2b582610c3917861e08398875b0a6404080fd075a176c24d83c101a6019c14f87951405176e40084f310110eb607e80f101020cd414c82c9075a014c24dc0d110ad014e070850107be0f0428886350c6e28342ce89ff00a604ca1d6c3ad00ce084c10a829f0f4e201c0b3845903610eb61d683a10bfd0eb616485ff07561c621b0c25b02ce1f6214cc0fd01a60a62195c0e1159104560e087b280a709c4136809500a5020600c882d01021f94412820f1499020607e808107a2006441680e50a121464412820f0ad6176c08a83a911260caa08ac117022a04b440f808b14e90cae1d6881e8103006441686c50d8203f407883df101e0f2c1b087e50a0203844128393062e13cc040839906ae207c2f0844b0a0e20ac195849b141a038408b82cd0efe04d21b0c019101e0f2c4168825062e13cc1cc8357047e112c325882b003220b441284f301fa0a4c06980bd0a32147c28e808f056e11bc0b3822703b208f41b0479581c20a1c2808a430bfe15b410985d714f22b7a1abc3cb06ad) (q (ReplayFast.packedGroup 6 0x13cc3644135850a16aa071c12701c61b4436982b90a3205e427986ce81c7038c09a8009024e0e2c1e283e50bee04043db848d0c0616e42fc826106b20cb411085190572147c11084f3059e1b0435585970d0508860098017059e1a3430780690b4a000a09ac0e3024e0f8c2fc82610dbe146415c851f09e61b6a071c6dd00120c441c582f501c6018419c8669026a029c110897e826b0c4400d801711a2183c05040e380120e2c00980170d420d641968135059e038c3424135879617742e681350679038e0718359065a0dd4045869a85eb0d641e5832d05ea177c19f85c902021edc1ba82cf091a022c342822105c2000c0ca82108bbf016c030866900321a140a1863a85eb0c444e58135862e1bb2093c12700120bd424686bf0d8e27c42fb85fb141a175c09a865d07aa19f417086cd0a6218cc42986a6826b18e430786a70cfa025409a42f58d961b1c004831106261afc4f885f70bf617f408085cd0c520bd435b85df0cba019c1e8838d069d177e00486cb0d8e1afc4f885fb0b9a17f431485f702020bd435b85d708120fec366853109f218cc279808f0d4e2b844ee42f58796112c19686a2824f1b1c09389f50d6e1b341fd851907c617e4130829f01a61afc279851f056e177c47e41278cba27ac17a85fb00b6175c35f86cd0c66023c09386a685eb197400d801713d617ec29b83950d4e0a4413f80ed0442028417a461f877a1a1a2d2c66f00c21b4a153c91b054e242a1eac11711010ece16b8a8a860f128c32f4009860e198400486bd05161b941e486e907ca180c2dc843507661aa2183c6e50dd21b8c00486bd09e601cc340814300121af403986810b361aa4180c2b90a321404143862e80cb0b2c2d240098dd201943548501003a102411a829d0cc20a2437183d50812019400e8235057e002214ec2bf08120a7430f40098536002215ec2bd060d0196372828f057e0194169830104361a4a032c065028a1a0224ac45f083a11e450d8a9c8927124c1f684948e1311fc38446a5814a2332351c7b110d91006196831706b2100443d83748a77036c144833194fa14ec1f341698c8e16aa096c7d906621eac09686010ec904b6096808f0ee209dc38d412d86621eac16982d10eca045c3b8871b01b20f241f285f7141a04b40458a6902d21f3a2d2c11714490cc619887650ee21c6c166875886631f543b8871b0fb22a04144850107920f6c06d86a50d460e4c4f8889b0bee17ec301805d0b3a141c2eb85370b7227cc2718a7d09d613d421e80bf072e169404782c704da0bb41788649042a174c1af83308b4b051415f85a48ee31dc430787648ee31f543ec89f10bee283431c8a430f551d6657585f713d61f622c4c2d3057e16223a3c0e30d3508be279822f05f1174e27a84ef0ba515e61e685788e870d341c84241862e090239ec53b0b7903d607a802500c51b8622686e10c1509ae21f844d04d628420a8c15100e2011c29947278bda1242390c34906491c661cb89308dcf00ec53146e19456282a36bc93b0a16246236ac33500d11b262fc826107dd025e04b87c28d8b0f0427984350b9e14fa360c28708691ace0a180e3013e04e2358c2bd104d1a8603480028d3f018405942d59016087e10f87e7100613cc1f7864d09320f9c403421f85ae087c40382d50ee203f414d82bf06010b5640586b30d620b540a2813b0d3e1f0c4cb87a88d3f0b5415f8803028a04f44038077025202fc328427982b6055c13c40058886119400243299456288c50883ed06511a6e0a181388cd703f400c466788461202332c2e10a5918fe04d81fb0f9916260a485888b5b0b242d6463b81a629522dfc5bf010518960ab81590419178e22589828b13039414e85890b420ec42f146239386142c4dc462191b60c7230fc0d3001118760a2861e82eb05d41f245c7879213dc2e3460f85c228722d7c2db0b5d03ee06d828901f51806076839c801f003c29643f386160fca2a0ca41065113862318aae8173138405c85408bd70a9c48d82a1056223ca2f4c42711190a9e15082a711e9064e0c989e88bc300bc274c41d13d215d451184630651139627284e904b5163e2c3858f000b05dc00281b28b8f0a1421a45bd850a1a822d5c3cd0b55166605f85988b5f03b404f81408b5b045c097458b924e2a1c486458191160ce44d845578aee047a295c4b109662792290c369153514461f38a89015d11764c484b113a904d608b80e1059a04d21d0c3a107520cfa1d2c0e3074a168409c80350b01115e1e7828b0a21031e2ab80c681df03bc2fb83e68047008c209836906720c7221ac2c70c09096610a863107cd002600482588263045c164813081df040450680ee88670ef41cc43f5878e1ee21f4c3bf0d3d0f5e1df85e8851b0f0414643b5876a14aa048c08d01210e161f381330bed0cee44f80a9118d04ce0808a0d012a04cc09883a914250a561e88ad081fb03f4032812b156903f6095806502960f5c07e853107660f1c1f285f7141a092c06b8a43022e0b2422e80731016085417887ab050608644c48295072103f61eb80730592045c1e3849d01fa0f942fb8a0d1486092c1d4832b078e0f942fb8a0d0262022c2fd85cd0bf227fc22e85af0ffe0e143f8880506760c5c36482f081fb01cc07e86390ff103f61e380fc87af045c1e383e50bee17e45068a4307ae) (ReplayFast.packedGroup 6 0x12a4141897b09f615a44e045dd8bba111232cc48705f626fa32ac341108d177600c87410c82177417bc2f70fed19061c689b485ef0b3414482f68c7f0b743fb463d842a08644bd463b85ba0b52318c0a9111518be3cd87bf0f190bee17d812c888b052c49042fd8e82006438342fb8fae11dc3e442f785f60bf417b844485f7243c4d182fb133d0bf617e89ac8c4b059c11381aa8a2b140414385148c4305040458a1689db1194024844302ee13b424745d3850e0aaa1e5c0490795173e17685cf08ad0bbe16482ee86eb12b41ba4491888612422e4c4130b910cb60fd87a086270c4c19645c1804e0032282c3690b811286020864088f7021424341a7879e069a227c1590c7d05ee16d817a87d70b84250432d87f6102419642818a1203b416f828107d5100630d847a851f0c4c14743dd877e10021e1c3dd14510cb62e983c300110ba60f2896884530cb40808a16827f26b417489a281370b8409f87cd0012026a09fc2e10452027c1dc813e84230b84108440f858e1dca097c2cb01c204ba105c285110e16f20bdc17b043a0a442b88613089e1154119840f036e082a13ec50504f917ce24181d88bd712cc49945e590d60e322eec50903390bf617e891a87d711541f58208851f0e1c00440979086025c3c585dd102a0f9c2fb8a0d14861fd4169828f0f8e03f435845c78292248204bc0970b8e205204bc145012e265c3e340978db61b6416c8145027a025c26745c78b8e21122efc2150c61171e2ee878b1086183c39f85c70c021fd22eec84300e62112105c5d304150dfe189837f0011174e24f800907d5026e04d813c8b2f084c053833a854f0a9c2f58597054623c21afc50115c9044608889f081f714dc1af80bf01f50f36076863c867b0f342e68537147a0cf22e4c4ad156d170620d802d063916de4818875015222821d2c06f0749169621f85408b2f17ac48442b1935a0ac44ca415782ae056410542b1856225a22c5c1750f7d0ebe08b83ae8acf08144ab455d895e117c1b4847a830b15d40c2426384c6110c2ae416b82d611322b2c43f009a230c0c2451f80762b12252c419087e113224bc4c10f95112e40780fd0ee90fc64e689d906d222d21e5c027030a2afc03143a588ca2acc51381b2873f13cc0684123824627a21bac41308720fc42f9844c86e7131c3e5409d879a0272154c033055103ee1e780fa828f051c1d241818c4a06021afc0db0acd0c1e1e48564860b0f042f242f58792219a177c11705720bba155c21505e228c42db42a98842188214ec4a513210a563c984f30f3509663c084f30ef508a62548664801f0b84254809f001d028605086f8843f059c3d741b993aa276425689da834f140406d850682670e7c1d3837307c9044630185550155028627986ec8013044409980fd0012069c00e8409046a0284202801b0a5e243410f82c50542162c49082c10371087e2e080a0834f00240e780a08013087c0998009034e1bd4114866c834f00240888133078e087c08b83e70bee17e42fd8a0d04c2175c11480ef034e29a41d5866f0bb613cc331422987ce17dc50683d4822304440994223871e24e210fc0a1081200742c48235053904ce111821f0266028420483fb0d1a13e434184f302921e1a10fc2230266028433886550026007400d801704520b043428739043d088e09980a104460afc0a28304826704cc3428689078e1a3428c83e50bf2098412c81530a39096623b867e843f19cc28082890d1a0d5c0a9c4f30d0504ce0508145024f0b64071c29b057e22da050c13301c6054c093812b052a0282093c15302660aa4093840907f61bd4342821501da1bb416f86f90a6213e40a0885309e607cc4c8415382661ab40938133050e0aaa099c2a901c6049c0048013003a006c00b83c705ea054c30783e50bee180c2dc8133060e1a243398215050e0bc2099c2c90265054e1e383e50c0616e419a835f0516087c35a82c705e208540a9421f8572171c12c821e86bf1964360866e860f004c00e801b002e0b141638a1d0ce50bd6071829505ea19bc1e3812707ca17dc506828b092e0bd415486fb05ea1a3407683c7024e0f9430185b905520b6c0a0853110a608540f981ff05e20bcc151896085eb049c1548073057214641f381790bf213cc13086830dde166c0a1830705160962154c0e313ea049c17a83c705520f942fc82610cc6131433742a986be1804154435f824e0bd413b82f5024e0f1c1f285f904c21a34262868285eb038c17a82a90dda049c334828b0df20ae4262864f0b720bcc10986f30d39028609386690516002400d80170d0a052c0508095052222ea154c0e3024e0aa44fa86ad0a4e0aae37c85010d8216d42eb82f90dd90aa6071812700120f1c17a82a907ca17e413086b5098a1aaa154c4ab066a054e16382870a020f1c1ee830907ca17dc2fd86030b3a175c29b85b90a7e145436082ed082a19bc06d83950b7a054c138826d004a10fc15582a90172174c1c9835f07b10bd64fa80e2859f1a14088c0190db9038e20483fb01c614c427c8111059e2a3437c8ad30dd90b3e20483fb024e038c29882cf09f2044418882f50da61bc422589f1139e278c2fd839711c6034c337828b0d310bd609380e30a620b3c1fa811105720f942fc826107de13cc34b86cf08960b0c4dc42cf8dea1bec377822193e2))))) (q (q (q (ReplayFast.packedGroup 6 0xaa42ba89f11456288c2fc80a70b8a23341b7810506ba27045568ab3008625a2014c023005a00a40cb894b137e26d401a891312d21074231803d1372011c19a83491362040c08f89c10afe17bc0284047807a26e41c884c7138210e401a891312d206341138957011215040ce403d89aa1d0a014c023005a00f44da897b006a26fc54c89b1083604544b48047066a0d3402489b9119a12cc270826b0b1a288c4ab80290b222aac10b819b1382080c09f404787220e2c0cf823e807b26fc4bd894b005a04bc01e89b5066a107442f886106920d344d889b90066047c42584b30af615fc1de89f10ab615142f785f70bf611342eb83ed087610f423c85070ca20be407980b7018900f64da89bf12960e441c58371047e12ac19384c11362270408f845f0aea17b4248819512ad00b6011802d007a26fc0cc89b9039200fc489808912d201dc23188cd030616944ab403d804600b401e89b512f6222c023833514f601264df89b9082625ec259803f00ee02240e0896908c601244ab82051382135c5558439071a182c1b88726809310fc22685ef0b1d011e4bd888b14f629fc1c8403d937e26d44bd888b14f6222c01f8077092e02244e081c112d200f425784ec807b06244ab402d911626fc011812f12961074016897b0ae615fc2f7803d066a029c4668047137212cc55584a50acd011e4da8573066a029c46685751446217c43084a113620aa4425836513e217dc24b89c1095e12540238969155a01d452f40478ae6029c466857514562acc021c1f712ad00f6445812f004600b44da803d061a0e4201ec94b137e15cc4da85750bda0e441c584ab09821372016c9bf1296107444589b50ae600b42ba857f094201042f685ef1372244c4b4803d066a01444e08373119a0ca4222403d936a0e441c584ab098e0dc44fc89c0805b26c418589b5083a222c013811f0aea15f42bf85490bde00b41c883351096010c01e88df009226e402889c106e6079c466804712d101462568aa88093063c0d089571346012407a4043936226d4445841d023e15fc2f7802d07220cd403e8913008625a2023c04702a2018c06082f68087212c4f886030aaa047c2ba8a230426010c4ab81eb09c22332021c329015d00b625584d5098e26e44e083391551008e011802d136201ac01689b10c1222bc4458043063a252c45780511115010e01689b10046010c035c3491369010e4df802d136222bc011860911160c744a5888b066a26d41a389b9014623341b989c1095a29b2016c02300860cd4035806d115e25ec01689bf136a0d344dc8417010625a403780a5119a04144e08aad0b1a00a45554083885e11ac0e18488805b0cd42e3841b0a0a08dc01680a50c3626d403788cd018e25a2036c06b032e010a035c043115e008c19a894b084201b44df808312f626d41a689b900d615fc2f780a5020f2aac46689c1020b12fc3e54083915e008c021806d137e17744a589b509a20d141c6808312d2040c4e084650476047a081c37303da23344ab83290aea047a041c1bf03ce19d4291402d805a05aa036c02d066a171c28282370b86186c2a6808300de01b44b488cd136a031e1a681ff137217244e04043915e010c318897a8087010c06389b509a2072a063c88b115e00b40118335137e0da428285c30a9a028c04188cd00de0ba2021c88b115e008c19a894b008626fc028c9b50bba01444dc85c10aea288c05188cd06e607944e08aad12d101462688423090a25a4051838d119a0df42b4404392960da4154402380861484021802312f622bc197863d067e12ac4da84cb097e26e44e080510a9616140cd81871346255c1318623048e2652028c039014a233452c838b030e066c1b8837b12ae03c40168417025e217c4308921029204140a181070206237c1dd84fb0aba01fc1f385f700a22aac30585ed092501460a7830b078a0cdc18b850700a202dc063455d814a2334097808300de25a40fd80fd027e1dda19fc63d09560cbc457833f0aea17b44da84bf071613764e0837109250cfe4a58421005a27a2197c8af0086008c4da863d065e25ec1c586a5033e1372197c63d115e008c021805b025e077c4df836912f61eec1e284ab136a106c1c580a507c60dc446685fb06fa13742e689c1088e117c2ae833f0c2a0cbc393431d815225ea021c02312f618c445740238c7a010c011416b8b7e0c72011c63d0956008c4df89b5098e270422f8197129605ac290ca37136105ae29088ae804722bc31e8023137e010e26889b4804712ac4da84d5098e270401183710715008e22f89b90872222c01189b10086252c2b987270ae9008e21c8413067205ac01145dd80de01b42ee463d872226d2317c42d0d1d177617488cc8b8f0da44da8349136115a60f589c1074a255a2b3c56713810bde46f811b1241073e4458089014e067603b88cc825f04bc43e8641001e04be097819d039d05a606d828502d20bb20e7c1cf022e122c17b82c905fe097a17bc019102d073e245877d0ede1404143879b045e1e4a0cec12f0b8e06742b481cf00320bda0cec5c70e0e073c0ce876e8ad300643a0444583da255a0cec2890536268a097c12f0b8e0672097c12f0cb21e6431e877c825f006440b88470592085408b89ad025e18fa0cec5dd088a1c1c3cc862f0cb2192c2eb89b5071a0f3c1d9821b033a) (ReplayFast.packedGroup 6 0x51c1f286030b721d8c14582250ded051e195810882531804084c109011e01dc1e4812d07ca080c2fc41098252042403b825b01bd04a60848077079204a40938a6f025904a603b8757099e0b641dc80e7027a04b419683e50a320a9c2fc823504c2139c09384f30dd6116a084c2e301e2001a044c063025101de03b8147011e0b1c0e787a680ef0424031821b02861d1c069808900ee04a210dc147011e04b415c8717039e1e9c14282ed0b66080e13084c5024d073e3008109839e1d82044c063025204240444147828e080c38b4147839e051c3b04203839e1d84168861d0f4e049c297812d05121404279851905f218dc13082fb0a39073e00c87c8821300d43e485a1011e049c084828305261e9c280822f025904260698109028600643b0415180c205441f141278fa2086c0478203000e073c093875e8437073c3af821b058a0b1c3d280ed0a12293a10dc2030e2a0f2427b82030e2a086c112c2b90259086e14582ec8407073c307875e839f073c10182c9011d080e07e825b039f073c1f385f701be283438a8a430b121e920e7c3c7011e09dc38a85a70c721e920bfc21302fe27420e5c45d13b506264c18229130905fe25889d682f303f43bb40fb81f60b440bc823d01f60b4413f817901fa0f1c3cb82c101f60b4411282d30d1a059c101879107ca17e44ff829b01fe06243c4417981f60b4416082e302f2072c32a817f0f1a11dc28c829b0f26274c05f81770ae105fe14d82c101f609fc28482d30396052433586dd044a059c0bf82030d2a154c0c4824302ed072e17180fb05a20b040bc827f01fa09f40a483c707ca17e4130829b05a609e428485190436072c23b851d09d613cc504868302ce1a542a9861302fe080c119845100d1072e04b865102ce1a5405f8176831309e40c441c5839615e20c4c1670c2611cc34a417985360c0a0b2c0c3018214e207fc0d1039e1ed207dc18901fe03ec12f876e81f705e407f829b02ca0b3407d8a4282cb0a2428080db05360a5430c8a45017e016c0b2417981fe05e417e40ff81fe06260a2827e82cb05dc44c40ff82f21c4c14d827f01fa05943b9870b0f2e27c411280fe82cb09fc07e81790e260b0414d83e50bf217ec2e282610bae14dc0b28189038a097416a41c583121db432880bf09e60a6c0b3816b057a01f452d876a8313138c2ac839482cb09fc0bc871307ca17f431486030aaa17ec2eb85f904c2171407e82c105360b8c37f87050a02194427980bf0a1a111c1128167035205ac15e81d900fa07d4381822b068211dc51c816482f3086c06981490536098c0b3825702ee071207dc0fb0ad905962ed850d0a3a12cc0b240bb832e02ec0c440ff8a0217ec07f817884ff0a6c16b86b08017002c037427d86821e3a13dc96f133108f611e879a84d7264c17a40d9879203641f0426380c62b5212ec52f0765096e16280e284af018c2f94037806e065a12ac31909ea10ca120c26506ad08fe4e382a312e108ee0ad8155031108a62568986844f059c0ce417b830209e40bd421f846609f2104c1f90a59080e104846d08d207620e7c4eb039702fc0cb41798bf6175c14484e3088e05e2024c5270091071e01d872080df0a24037405380c6014a0e1c06309c90676031825a832f018c12e418980c6095a0c1c06304a90606206831282f3018c53340fb80c603ea0bbc063043d05d6147818082d7018c2414165896e12d4223846f03620de40ef4151867a17ea0a7c4f3027104fe149827e827305d40b2407585be2872031c0750272018a03ac06300ea04fc1708a1d05861c5c0a786010f4d053e1458501045e1f4209fc13f00c50506163828705d904fe1f386030b7217e41308075098a1b0416186010f4904e603a8139056e01cc161851902f213cc3af4139856e04fc09c82c3022e0b2417f86390f4d04fe161876082730b0c14b8716825f0b84254809f0769044e254811281e722ac079898c822b191c360410794860b52082c2290ba9040e1df824081eb22444348369113903ce1b48980818f235438c8942818b13cc17c827b02c902de1e7828b098a08bc32683ab14e5025604a876680eb0afc357406f8a022252036c2cb05fd01ae279809680c70b0c096405181ae0e72024c73105121f92016c02d11fd011e19a839080871f0c09c403f8f860502016c02d117900f65118004805b029c438402980ca0b52011c12f004600a44da803f005a00d401e403f805a010c0e9819f1372061c4ab8035022a02244b4807708f623342558a9f0b0e17c44da819f137210bc54c803f1362270420b89f904d60dc45504043805a010c4da4001883210fc252860b0c1a28ac2bb8177000227a2021c94b12f600d402387b312d2010c4e084bf090d011e237807d038e25a402189c1097e1f2c1c888cd066a0d2403889b10e1e212c154857513e2288c2fc81b30b8a119c1b74043808626e420c8047066a0d2455589b10c1a15dc3874047808626e4258838b0dce0dc44d889f906c21c3a021c4cb0e8500f60e884d108f60222016c9b5005a134441d402d807a00b201fc4bf111d00f601f81d3039e25ea016c9b5111625ec4a58027005a26e420c803d066a27a420c857f0bde029c083403d929610644bd8391097e270431789b10b022aac2ab860c805b252c4bd84a1136210842658391066a11bc03e8a9d1096)) (q (ReplayFast.packedGroup 6 0x8ca06ac06301a900b6031802c830b018c158418180c6077a0a9c063030102860318152811f018c047401d80c6007203cc06312ed01a603189b4808b018c4d1403d80c6247200fc45504fd0036031801f12f2003446580a5115a048448f400d80c600344dd828f137e130c3e5401f80c600344dd803d00c6007c456800d1376028c4448045037607c4031819f136e258c12389bd0a1608e2022c063001a096c4dd403d83e6232a00fc063001a26ec0f38967003e25540e4894903e60734465401f80c600340f689ba801b059c031800d0302048410c400d80c6252401e8889051e00340f581e512aa023c559801f0b0500f6031803d034626da01ec06312921064006815f0aea018c0f581e512aa00f44b3402f804e00f40c2401f8aee007a006c06311960634006888900c6029c4bc401f80c60782006c06303262524147800d008a015c4aa8aa50b0615dc08f89af0942220c4db400d80c60a3c0e38193006a06344bc8949051226dc00f800d00d1007e0318248801b018c13380351292007403c801f016a03c405088dd005e00340178274851f018c4d941c780c626cc031818d12f225241478195136e10640e389af023e15fc2f7804715550a3e03188cb129225540268aa50b0615dc031811f135e0d241c84249866a0d2420c8aab135e1834019849a831b018c14a8889032606f44b388cb049216342c2818d00c60a3c465429580b6018c4658193129222244d981bd12ce09242c68a1903c317044db84a1023e26ba0c9c063119622b40c980a31111064e03181810346018c047818103c2018c4a489b7083222b4015819312a90a3e5538954847308e44d0428980c6134c4df4281904a1f8c39783af0ef504ce0998356835f06bc4f089df095e262a0d7c52b131a12b4259898e82fb05f455e81ae84bb0974416422583fe089213fc07b0a5909e60b381770361099e0aa81590039098e0a5887884bb03f43c0400980120e0a0c4c15b031102ce05985510bfa0f9a12dc1e7011d025604a87e084af11b4234801c81ff059c07f4243810a007a120c0d302d508ce26a84cb030106761e4873d13d505a61638168820b0b2420740cd8516173a054c317019a02a4053810513f5040e1738988819b0f740528102808703340214189881613e40ce416d92062304053887481ab021c0b68180819f06240014013819e0354009421d885e0872115c22d000d08a648188a1014a2302113c06b012d06262cb833b014622a20bfc18902fe12cc4e8422583fa00fa10ec42909b107560ea84328437086c3aa812b0e9a0ef40a7421b8eaa039c15c87328433018c48f420580c62482011c0630045001e113800682f705ec00342038c4a001a0bbc177000d04a6094800683bf179c00341dd8ae2001a0bac175000d076e4cb800683b3282400341d383a6001a0b6c16d000d07060e080068393072400341d183a2001a043c087000d06ee0dd8006837f06fc00341bd837a001a0dbc1b7000d06d60da8006810b0214003416782ce001a0ebc47d000d073e10e80068303077c003416f88fe001a0b1c16f000d054e0eb80068257039c095875100c6216c298882b0c1e1e6415c82c9022e26b417f863a8257018c42d8007105604ac0a982d501b6058c15c8167086a16c42da859d0bae14dc2d5853100de138c000894a82c70b1c415415390b604ac41582b915d21e6416f815300c614c44d6412b90560a1416a812b02a720ac16481528257018c415828505aa0ae409581538c021e62095c0f10256052c0b14149887e1b8204cc27d05c614c2029c053000d00f6515803c8013002404c40438012010a01fc009007d051600483ea825f0024140412d80120f32094c0090e110336004844e81430024066407b8012140a00fc009003d01ae00c87928053177c1f2401d83b2001a00bc2dd0051004e004815900f5002600480e70142004c36686bf0d7613cc30f86b70bb2039c00986cd0d7e13cc35d840907f613e420284810a6214d436540138142004c00b8181003a01cc0a9401d8252004a00bc0130142039c0048531002e01cc0978688802f039c29883fb081213e400d8017042a264200bc01b01ce14c41fd84050902004c0358477042a2632009c0e708120fec27c8311080a1bc436f8013090214c437d8215002e006e10c8006802f0a74079811b120d004e36f86530de2028400483110612004c00e801b002e06042ec849f0d161b4c1bf866b0c3e0c5c2778931125e1334269892d069624aa094c0a1078e049e36483e481f7018c4e140a1859e060436e80a10df2039c20483fb09f2101437a84810a6214d2071c06301c5039e07d800681c7076c003408f83ba001e03180e30c1e001a03bc6030b721b02003c007025a039c047807707ce180c2dc81270d821c32093c60101c5039e096807701c605141688007076e133c16c870d0772039c09e832d054e08d4273852d024e081427988ed0a02090449240e380ee038c09482030eae073c30185b9025a1b040478149024e181c3ad8a2f0eb9080e0968129024e073c2fb8a0d0bf2290c10787a2825318e4071c077000e0f1c37e80e30b4e1c32071c0070dfa04a4047807701fa0b4c071412980ee03f40274109842a0bba003c1090252023c16980f1000e195a094c07704ee04a20e7c07713e2049a0a3c26707c904a603b83c90252) (q (ReplayFast.packedGroup 6 0x10e4247403d82ce01340e7801d099224e2013c083009a059c473832710ea009c0b6801d126a10744f485751446013447b803d157201c415188c103de248a0b6c083064e21d402688f702da074445080a3118207ac47583a503e624da0b6c04d02ce05b2041c04d02ce020c0b9c01d02db2b1c050408382ce013447b803d0106023c45082a31246147c43a80a303de2302041c1cf03a224d400b8933095a24dc02688f7007a07c41518922809b01340b98083002e073c11485b703fe05b20b9c01b009a239c450803d120608a42db82e9050207dc4918251126e23ac17385750aee110c51585931562085c48a84b10759020e02681bb0106240c2db8935033e17aa0b6c083033e05fa026c16d031607040268159005e07fc0fd82f702fe007e00f801682db0794026c1bd1182240c0b681c10316239c49a853d0aea15dc5158593032a23ac0268aa7153e05cc49b8933034a245413281fd1245065601e8191032a24542f5820684370c0c00b4209927e146c4a1417f82fe052626c801682570b5c18884de825305dc0ee407b80f60822083c49f002d040e28083010a2a13ac2788007045a052413740ef839e005a076c5f70bf616742eb806f13fa0d7a00bc01705c203bc284801701da293a077c2d3002e287416a80ef0426086c09582c7050a003c4f586030b720bb41c68275020503be10d82d3058e0a14094409980ee2b741894017813204ac1f385f7141a041c00b827501de044c14e421985ae0e02077c09902560e1407782c5059a123416a827510a5005e04c8219059204ac13a80fd124e005c42c421984ea08620a7c14f047108960ac822482f70a440bd4321866a0c8a18ec335064901de1aa807686270d3c03b4311871201da187c34700ed0c361a4807686130d0c03b430388b201da17fc32100ed0bee229807684fb0d3403b417b85b605ea139c9eb0792036c1428546813309cc04c802284e71e7415c827c84c72b6403b4201895609d20d1c30f0801064e23781a282c7275419c89cc805f06dc017414f85721d4a094c21b04e604aa085c8e510de029c45c40c990ee1eb448240c782c6054a005c8090ea6002c2de409b87a201da017c1930806101c1fb80a1010e00bc55e814f016a04940908a35013624c447488d50066047c2bd855b019213e4063409b880e00741ff8403025209d2017c02f024a0282017c0a1080e0ffc201801d0252064c090802f0bca05b2017c3ff080e100c00e812901420fdc090809b005e042c13a8aca8137101c0508121010e026a017c3ff080e100c00e8129032600bc10082750a5100be050801d02420ffc20384030252064c13a826311d223ec4a0802f11dd0bde49a8937095e240a104c1f504110bd61a9807685df054c21582e285d307ec05042e382a61fbc05042dd85720db20e4c4eb03910b660b3862c84e709cc4f542d7866601da140c1ff03e60282073c0e705010976073825c84c7039c131409581ce0252169c0e70b4505e607381788093039c024425981ce0962168c0e70b510b3e073867a8597039c33b42c381ce19e2160c0e70d85052e073814a857f039c32d42bd81ce1fa215bc0e70eed0ad607387de8563039c35c42a981ce205a153c0e710390a7607388208537039c3bc429781ce1f8214ac0e7103d0a3e073872e8513039c3f1427781ce209213ac0e70a61099e073882284b7039c416425781ce20a2124c0e71035091e073872c8487039c39a423981ce1cc2119c0e70e3908ae073877c8447039c3b3421f81ce1dea0f0c0e70f01062607387008307039c3f24155833e06940cb81a5033e281c0c1413f82ce0a440cb412f86a201da093c3fd02aa0622033c06700ed0426523807681d3059c0d840e385be03b40e7829102ce06c410f812e81c3038c05080cd885e120203bc12703c201dc06681090e760f244f585f70bf616742eb853701c21fc4163839500de145402d8171088e080a070c60101d20382093c0e904550426074860f01c31e243c180cd078e049c0f0407781c207840748077107d03a606681e100e603a40f080cd04ee1cea074c0cd03c201cc08b82c91072019407487f101ae04fa070c1e101c20b1c2e980cc81c3078411180e105721fc2070c22303c203843b484ab001e0e3c10a801b00f103860f082150212038414385fe8213088c3f880cd02120782111c1e1044608cc15c821500a216b2006c477001908ce111822b80ee0782111c22303c2033430082770f11088e31c873a826328340984221857201a210cc2b90045078607381e10432166c3ee880d019a204c1108a6f0e55088630781e08433039c066881303c2050c39586010fba29bc40641e181ce1dd406681e107ce17dc5068a4306561f720f0c0e7019a1dd41f385f7141a290c3ee80e71022112c29881130956088a066c0cd0f0a006441940cd8c02039c41e80cd101d053e04382428207040c4e3407780ee1e0c1108784824f13cc093407780ee287403a83f5058a033415c81e1029e1faa0f0c287028d03363f682b5106901de03b86010199077e0738531004503363f6871f13d617e413084c50fd501de03b873701b60f3c280828705720b1c36080cd041616c427580bf03931674115826c80ef01dc1f3413581b604d201cc0350072054a0e3c085036a02820d1c07d02a5018e03182668327018c12b418d80c6) (ReplayFast.packedGroup 6 0x175c2fc85c50bee040414584570a1e04cc1d38375142e028c1b7404b80020f3c1f285fb0a6e175c2fc89ff0bee0f6c009884d0ffe0e4c12a8a8106be069c02583948017004c00380d100020a2c1e780f1047a212442b880901b6140407f82c700c203bc0b3821b035605c4138800b0b3e16742e2863513e60e5c007812510a1004e00380d101de0a4413c400781a2000400980070152018410d80ef05b1001e00980bf00020a2c003823d00a20cc2003c007002702fc068800105160f3c078804f01d2004c16280f71092215c404800b0b7a05c42b089ff07d2019207bc001051603441e7856307ca14ec03085f70bf2180c3fc8805020227fc2dc821b06620e6c17883a9062a029c50b812f01d61ffa074c001047a14ec1358772809f02fc000828b01e2172c074814b044e013c0ce876c81d3000405f828b0b960f3c00982c50572051c105880081a30004145805b01a202fc07b806d0a6e16d4074810f0b961b04400410f8002016c14580d1017e01b40ac823c81d3000402d828b01a202fc03680a9000e08f2054c001051602fc07b85370b6a02a400982c50c09034607480d1024e05540b380ef03ba000402d810f051602dc1e7880113d6051c16e8603058a11bc2aa81530072071c03e8a51007d043e08a839481d3034402d80e90c0203fe000828b1012036c1ca8501148a0b1c0e4855e81d3016c000828b079e0f942fd85d70a6e00841ca831b09d603a409f880481d3000414583cf07ca17ec2eb805b0a6e008418d84eb072a17e42e2856301a203661cb816701de04fc3fc8125001e1ffa068c05b00020a2c1e780d1047a0f9406c85fb0f2e175c29b889b072a0c6c3b984eb027d034600080f10296016c145804f01a227ac13985fb0bae14dc01083ab06360be4275813f0ed90346000805b016e089a054c00100da172c113406d8ac60002032c21b03ed00d600080610a6e0cf409a816101ed001e16d801280030344000806d078e0f942fd85d704860afc032828f0ca213cc05f80070466140417c850d0506111c0778167035206c40b5801d02a600d40da81f50215001e000806d048e03441e383e50bf227fc12184f3086609840328a150a32022c28e83690222016c071400180da03a4032800f0e920b8430080d10e8a0f9c30185b90bf6175c2fc85c50bee16741e38065002603bc39482c7050e14fc28a82f109d6001c11681670e9e09a409280a900020e5c46b40e981a20f9c30185b90bf2098407484c50d821c8a074c60100c90346036874b039e01b43a982390e4a0124362406d8c1e0192035c09b01a606b2032c14100ca08f40a7806b0f1a045c15c806d0c72097a035c01900d613cc1e080d3029e0fbc326864b0b76175c068853f01361dbc033810e80cb05040c480ff029e01941f385f7141a129c0e783e70bf227fc074880480cb03fc0a7809700ca073c3fc4189828203fc039814e81ff0f1c0a780d301fe0ae4029813881ff0f1c1f285f913fe1e443cb80e9853e03fc074405389d6014a0a7c231029e0adc10f89f10bf227fc0f0839f01d1053e0a78097144206520a7c3e70bee283452185f9022e18e415e820f010505060a581410312053c1024189828207ac128818915da08ca128c1410296081415c804f0e15050609d814b035e0bf4128804f0e160f9c15c86030b7207740a086fe84a30bf40c483e70bee283452181dd0465091615283c281d303bc10d80e8846308c411540fd81fa1e42063c15b018d08c600c82a8845307cc01d41e783ce00ea10ec4ab05c5082625587ca808f12ac023412b89560e32026c4ab0099005e0958016840f12ac549420385f6005a0fec4ab05dd038625580e081c7038c00b41df8956077a066c4ab019906360c6801683f7087400b41f78406005a0bdc17b002d07c6255866683d7122c00b41d78746005a0e7c32b002d07361188016839712ac12241bb895618420dbc1d7002d06be26980168327133400b416f897a005a0b6c49d002d056e0b78016802b0514170815a8023005400886d482b30b84009413d82ce0a7c0b5413b8296009a08ec95112ba234c0e68970820b08fc011403b803600ea067c4db023900ee01d815702ce00bc016810504fd00ee016810500762234067403b805a041401d8a34819f00b40b381530142062c0fd80ce821707dc01f4105885a109c0bf40c983e205b2006c2b9001901ee2348386805b04ec187830d02ce064c09e8a8302ce04f40c9813b061e0c340d581f903ea14b40c98159036a04ec1868167027a0c3c0db81ab00f60bfc21681f5007e054c218841103620a0c316831509f60484085802d019206bc082825905760c1416841058572041203dc15900f506be4808873014e22fa09ec19303ce07940e7813b061204f20c9c01b02ce05ca09ec387071904ee023813d02ce04ec190816f02a504f60e780468277010418e412586b227ec0c9836a823b072c00b40eb8622005a009c01b024a004c0b380a0802704ec0758013023a04f20c2c9c70542266a09dc11d0275056e0ad8159030a06bc15182a112c906be0ad815904f606120cac639056903a614f806701d105b60fe801c81070b4450f828880e306bc26b8016809b0e34013403d840a108c2128208804f24e413a816711ce009c494804d11ee12ac0e7801d023e15d42f6803d126624e425e893708ca)))) (q (q (ReplayFast.packedGroup 6 0x62c0df88aa80eb062c05288b3023e15d45158a9f03f22292008c01110920b1c041401180221fe43a280e5109201d4069829301fa04340138047013500060dc800081570874000400d801a0002054c2090001029e2f18000808f011c000409d82560002026c04d000102561038000812707f4000408981c20002041c5d3000102060ef800080e70334000406f8b160002036c081000101960f8800080bf072c000405d8376000202cc4a30001015e551800080ab1efc000405187ae0002027c62b0001012e224800080870854000403f8966000201cc477000100de2388000806b094c0004029896a0002010c2010001007e25b8000802f12e4000401180221fe400083cf051603c4009814b002e0aac01482c500360a441724017800208541e9878c802700042d7812a8023009c3fc800101e2052c50a82df0ba20a2c1e78849040200a40ff823e801700041008112800f042414082188003004c00b8007003e0adc000801101e2052c00584eb043e078c05f808900fa187c01380eb05361c4423a835903aa0c6406180c107260b3c16583c907ca17dc08085f907b6146409c86490a2e0464010811106ee285c02e8441074e0d8c3214021800200441e4800b09d6004c0038017003e087c15b861f01e2052c01380eb05360d641f285f907b6146428b811903c602fc044807d0e22030c06082cf0596024c0b2853301de16542ba82170bea059c472401f802200041e4801307ca17dc50680f1002e052c00380df022e0f5428c82c50532076c045808d003e020c15380bd020e03bc0ba401f801613ac008801300020f241f285f904c214741ed81d50a2e106c23083650345004e00080f1002e052c008800b09d6001c00f83e70bee009c50682570c3e03ac009401f800e092200bc011001613ac00b89f10bf217ec2eb817b003e059c0f180bf024e098407781c70a32147423780d502a600740908042803f002c2758007000227cc15e40178002004400584eb000e27ac2fd85d713e605ec1444011800e08c4300801100b6002c2758007000229140c14011800e09dc00382a9000203c412d80110306012400584eb000227cc31a859d0a020bac06d821b03ee05c4037826f05420312008c00701c608c2005c007001608c40b38007001609dc160825b000203c4300818300920a342808061060a0b8410d8315003e056c21b400b82ce004400581cf000201841e483e50bf614dc2e680170506065c05f80f9074203bc30b40178002018400380348023059c01b800101e2002c01080270296005c00880390096021c04282e1007d012e077815302de084201cc037000203c40058021004e052c077801100c20f241f286030aaa022c02a813701561b5403e8039018e06dc0b7827e806f001c01080ef1312059c4ee8951083e12ec0af40218016073c00080ef002e0184003802102ce06340d48283006b27b40a880db056a0c5c144402180162a84083800b000203c404386d5006a00dc0cf8020806f002c000801700c20f241f285fb0a6e173401b8447034a0e840e2403780020f241f286030aaa01f4055808b01de01c40c5820c806b002c550800101e203bc0c980390daa016402a81cc804303bc0cd81c102f9005e00080f100ae061c0c880370da9002e00083c9000e0f942fc82610016005c077816d05c2055c02582bd004200ec28c821b0a3a059c23780348097180400b4021800e0af42798288802f002c00083c9000e0f942fb8a0d01e2052c01380eb002e07ac11183d5052d005e00080f10296009c075800b000e005c04581d70129005e000800b07920f942fb8a0d002e045c14c4017800203c40a58027035e001c0ee82228027001c00081e107aa099a005c00107920f942fb8a0d02da002c00982e10076086c00b802102ce00d621b801e8043056c0c98144802f05b401d80ef002e05fc0db827e803f05b4077802f04fd005e0ad820303f610da009c00107920f942fb8a0d148600041e4800707ca17ec2eb81e10c66087a005c16d01de001c0ab8a4305c20b0a003c0d10016004c00380170042059c077800113d617e41308073024e0a2c1e7814705ba1314162846f0eda00bc0b6800f01aa007401a801f1542052201ac16701de071c10d810b03ed008600089eb0bf6175c2fb859d05160f3c06d8a81020609ca00bc0d10016005c280800101b60a2c15c8435058e05a42d8821b0b3a1f4c0fb40178016004c000828b04be1fdc400876f0572131411780b70c8a193c1d381010b720bcc053800f142e1ff2005c0d1002600041e7800b07ca005c3fc82c702ce03bc076401780020f3c00583e50bf6175c2fc85c50bee04045068013000e0a2c0788017029603a4044807d004227ec01a88050ee60e5c52b83a708ad00d6000828b002603a42fd85d70bee28344f9839702ba1e5a010c035000203c40a5802701d6012a00bc00b006a008400b804a806b00041e783e50bf6175c009828b006a0c6c04e402180020f3c00583e50bf614dc2eb85f90b8a004c003828b009e01b41ca8021100a0c6c27580d8809f00041e783e50bf6175c2fb859d00260a2c02f804f100a036c280830706be27cc20a80b9058e09b2027c35900020f3c1f285fb0a6e17e42e285f70202034410d816701de07dc0928181009e0e5c56681f501ae0ea4310404f86b200041e783e50bf6) (ReplayFast.packedGroup 5 0xb244be80c9007500662168173031602aa004c00b0022009c02183df003601e44bf8945061610840a68033001200644af80a100fa046c46c811f0aea15ec2be8a230ab608dc1648117055e0acc0468091036603741ad824b0ad615bc28b8551063e1a7c06540198016010c00c82c912f9006600580110086062c4a28033029a0c2c174811f118e15d404880dd049628342fb83e7003100260058043003625fc4a28033029a0c2c013801d02a626140318087023623642fa85750592045c4be82b30192024405a8008801b0034008401d80222b8c4c2400b8022009400c8011001600940068aed0579002e005801c804b0044012800d03c10096007801d8022003412d809d004e007404e802f028600441f385fb0a6e175c0068243057a0084271853b072a01a402580250246059c4a8401d803a0132017c011009a003412e802105be28542e8809d03fe041200ec011001a0972009c077005a0bd2008c01100260922008c0130021005604d80988027004c15c808080270aa40098247012e194453780bf056a0a44094401381a6008400a813d0025005615483e70bf227fc1e3809709e60e6418a80d30bf60084141801500a2011c0bb8162802b034c04d8263035a05e2009c2a9012e0f9c2fd85d70bf227fc1e382b10ca213cc17c804f0732143c28084fd09fe00c402582b507e60a4401b89a4801b0074017800d00420ae4022400d805e0a2c010801d002a003401c80490442004c17e403982ce0902006c00d005f005413b806d04620074035801504ee0f0427980210462007401c803d005e0174024813f0a32166201ec039134a27640098048805f008413b805d09e626a200ac519002a0074010803907ce17dc2fc8261041e14743358039004e24fc42e86d7005a017c3ed803d12620d9c04a88a31096074c4744015807e0f9c2fc8261003a00e428c80550a3a13ac010823b03b2006c0b380bb005e04b400a403f87ce17e413080390a32016412c851c803b00fc00e802100e213cc14f803f04ee0f1c03780650522039a038c519007203ec28e86450c9a12641f3807080cb0a44010803902ce006c0178015801e0054170809d07f227640c2823f00ca08d406781ff13ed01c65068291030601c4521822a80e3003c170809d052a271c4318244807f010c14182b915ce016201ac42d00ae00ea00ec03503420934049824f006a109402e84f9034a070c09080210a860cb400e4035806a093400d8092806b093414f801b007e10ac0178034807f02140438021003a01c401f8225029500fe010893f120e00fc49d402b805a06fc03a8083005607e44a9402b80561592041c02d00ea)) (q (ReplayFast.packedGroup 4 0x111c0f4801f000a257200ac003000e0274009c0211311000e010800280230fc4008400f86d20042006c07f0021002e1b2801080130d9c00840078086002a001c01b00160044004809f000600b4007800700860b5c079898b119201ec0448073128e00ac1c340098016003400182d7000e00240098043047a0f9c30185550162022c348401380b6028c00980210762026c0a588c501521492007c00705ae01f400d800f0042002c0068043120e052c04d801300b602cc11e4007801e000c13e830f000e0024006800b0022111c0218021047a0f9c2fe8629002e11bc1b480f301ea24c40c781990296256c4a780f10795002600580070086008401188ab001207940f788a7054622c2003c00700130b5c34840078016003403e8043011602bc288854f02621e6a001c0030432027c09d800305ae026c00380670625001e005800d00060b5c0218009000e01f4020801500b61acc059879a800f182400380038006002400c8143004d00660068797002200343cd80d300a6187a001c00f001a0024385800b00c2000c021801b0516029c0d289728013059c004801d085a006402b8382803300641148008803b002c013801d011e046c00c8009007608a40f680c9059225644e2896b119e25342f088e0803b00640f380088033002c00480430032) (q (ReplayFast.packedGroup 2 0x16001809d002a059c4a8806910ca218c10989cd000a11bc0e881bf116a25c40068009055e0ab41ec811f0c4e15d42898028800b000c04e801502ce25444e6803300d22194431821313b20044007800b037a25c408f85751456288c11f82af055a0f642a78627000a016c0f480ad09d22572002c213025e) (ReplayFast.packedGroup 1 0x2011c003801b002500060108009000a00540018167013a002c0f3808f0bd207b4000400b813a079c04785e9000207cc08e4009806a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19118 : (runProg 6 (evenMask 217) (s19118,get4 s19118 0) p19118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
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
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h40 h60 h64 h78 h84 h87 h90 h110 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u109 (R u78 Z2359 78) 109) 110)
  have u106 := (R u110 (R u109 (R u78 Z2362 78) 109) 110)
  have u102 := (R u110 (R u109 (R u78 Z2364 78) 109) 110)
  have u126 := (R u110 (R u109 (R u78 Z2365 78) 109) 110)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s19118 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5693 u106 106) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u87 Z1191 87),(R u113 Z2513 113),Z3763⟩,⟨⟨(R u8 Z260 8),(R Z6823 u40 40),(R u8 Z260 8),(R u8 Z260 8)⟩,Z1412,(R (R Z2781 u102 102) u126 126),Z4228⟩,⟨⟨(R Z591 u16 16),(R Z7335 u16 16),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1672,(R u60 (R u43 Z3009 43) 60),Z4927⟩,⟨⟨(R u87 Z979 87),(R Z7672 u64 64),(R u87 Z979 87),(R u87 Z979 87)⟩,(R (R Z2044 u101 101) u111 111),Z3498,(R Z5275 u126 126)⟩⟩,⟨⟨⟨Z35,Z5770,Z35,Z35⟩,(R u87 (R u84 Z1234 84) 87),(R u49 Z2532 49),Z3820⟩,⟨⟨(R Z348 u72 72),(R (R Z6926 u16 16) u40 40),(R Z348 u72 72),(R Z348 u72 72)⟩,(R u29 Z1467 29),(R u127 (R u87 Z2828 87) 127),(R Z4355 u22 22)⟩,⟨⟨(R u110 (R u78 Z712 78) 110),(R (R Z7369 u16 16) u64 64),(R u110 (R u78 Z712 78) 110),(R u110 (R u78 Z712 78) 110)⟩,Z1773,(R (R Z3182 u46 46) u64 64),(R Z4994 u102 102)⟩,⟨⟨(R u84 Z1033 84),Z7737,(R u84 Z1033 84),(R u84 Z1033 84)⟩,(R u43 Z2214 43),Z3575,(R Z5445 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5819 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u90 Z1339 90),(R u49 Z2587 49),Z3866⟩,⟨⟨Z463,(R (R Z7062 u16 16) u40 40),Z463,Z463⟩,(R u78 Z1559 78),Z2872,(R Z4569 u112 112)⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R (R Z7396 u16 16) u64 64),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,(R Z1863 u40 40),Z3326,(R (R Z5031 u102 102) u112 112)⟩,⟨⟨Z1127,(R Z7795 u64 64),Z1127,Z1127⟩,(R u60 (R u43 Z2245 43) 60),Z3639,(R (R Z5476 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z6599 u64 64),(R u8 Z159 8),(R u8 Z159 8)⟩,Z1361,(R u49 Z2687 49),Z4096⟩,⟨⟨(R u43 Z531 43),(R Z7266 u40 40),(R u43 Z531 43),(R u43 Z531 43)⟩,(R u127 (R u87 Z1618 87) 127),(R u49 Z2902 49),(R Z4650 u106 106)⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z7577 u64 64),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,(R u45 Z1905 45),Z3433,(R (R Z5217 u22 22) u112 112)⟩,⟨⟨(R u87 Z1175 87),(R Z7847 u64 64),(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R (R (R Z2456 u40 40) u46 46) u64 64),Z3707,Z5665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5700 u112 112) u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u87 Z1195 87),(R u113 Z2518 113),Z3773⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z6852,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,(R u60 Z1423 60),(R (R Z2785 u102 102) u126 126),Z4240⟩,⟨⟨Z612,(R Z7344 u16 16),Z612,Z612⟩,Z1678,(R u127 (R u107 Z3044 107) 127),Z4933⟩,⟨⟨(R u84 Z1019 84),(R (R Z7677 u40 40) u64 64),(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z2081,Z3517,(R Z5283 u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5777 u106 106) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1242,(R u113 Z2552 113),Z3829⟩,⟨⟨(R u8 Z365 8),(R Z6976 u40 40),(R u8 Z365 8),(R u8 Z365 8)⟩,(R u29 Z1472 29),(R u127 (R u87 Z2833 87) 127),Z4488⟩,⟨⟨(R u78 (R Z718 u77 77) 78),(R (R Z7377 u16 16) u40 40),(R u78 (R Z718 u77 77) 78),(R u78 (R Z718 u77 77) 78)⟩,(R (R Z1782 u102 102) u106 106),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R Z5000 u126 126)⟩,⟨⟨(R u84 Z1037 84),(R Z7768 u64 64),(R u84 Z1037 84),(R u84 Z1037 84)⟩,(R u43 Z2223 43),Z3589,(R Z5450 u22 22)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5830 u102 102) u112 112) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u90 Z1344 90),(R u60 Z2639 60),Z3875⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z7117 u64 64),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,(R u29 Z1575 29),Z2877,Z4574⟩,⟨⟨(R u78 Z815 78),Z7457,(R u78 Z815 78),(R u78 Z815 78)⟩,Z1876,Z3357,(R Z5040 u126 126)⟩,⟨⟨Z1133,(R Z7814 u64 64),Z1133,Z1133⟩,(R u43 Z2249 43),Z3652,(R (R (R Z5483 u22 22) u102 102) u112 112)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z6730 u64 64),(R Z189 u72 72),(R Z189 u72 72)⟩,Z1381,(R u113 Z2708 113),(R Z4104 u112 112)⟩,⟨⟨(R u107 Z554 107),(R (R Z7306 u16 16) u64 64),(R u107 Z554 107),(R u107 Z554 107)⟩,Z1630,(R u113 Z2934 113),(R Z4668 u126 126)⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R Z7604 u64 64),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,Z1962,Z3460,Z5249⟩,⟨(R u87 Z1179 87),(R u49 Z2490 49),Z3713,(R Z5670 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5757,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u87 Z1199 87),Z2522,Z3799⟩,⟨⟨(R u8 Z305 8),(R Z6868 u64 64),(R u8 Z305 8),(R u8 Z305 8)⟩,(R u90 (R u84 Z1441 84) 90),(R Z2810 u23 23),(R Z4331 u22 22)⟩,⟨⟨Z617,(R Z7354 u16 16),Z617,Z617⟩,(R u113 (R u65 Z1714 65) 113),(R (R u60 Z3075 60) u64 64),(R Z4957 u22 22)⟩,⟨⟨(R u84 Z1023 84),(R Z7687 u64 64),(R u84 Z1023 84),(R u84 Z1023 84)⟩,(R (R (R Z2101 u72 72) u102 102) u112 112),Z3545,(R (R Z5290 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5789 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u90 Z1283 90),(R u113 Z2556 113),Z3848⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R Z7015 u64 64),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,(R u29 Z1477 29),Z2847,Z4498⟩,⟨⟨(R Z748 u16 16),(R (R Z7382 u16 16) u64 64),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1807,(R (R (R Z3316 u112 112) u124 124) u126 126),(R Z5016 u112 112)⟩,⟨⟨(R u84 Z1041 84),(R Z7781 u64 64),(R u84 Z1041 84),(R u84 Z1041 84)⟩,(R u107 Z2229 107),Z3614,(R Z5466 u22 22)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5845 u112 112) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u90 Z1350 90),(R u84 Z2664 84),Z3881⟩,⟨⟨(R u78 Z496 78),(R Z7152 u40 40),(R u78 Z496 78),(R u78 Z496 78)⟩,Z1604,Z2882,(R Z4604 u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7478 u40 40) u64 64),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1886,Z3395,(R Z5047 u112 112)⟩,⟨⟨Z1137,(R Z7833 u40 40),Z1137,Z1137⟩,(R u107 Z2277 107),Z3668,(R (R (R Z5494 u22 22) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z6770 u16 16),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1385,Z2736,(R Z4196 u22 22)⟩,⟨⟨Z565,(R Z7321 u16 16),Z565,Z565⟩,(R (R Z1650 u16 16) u64 64),(R u60 Z2957 60),(R (R Z4688 u106 106) u126 126)⟩,⟨⟨Z936,(R (R Z7622 u40 40) u64 64),Z936,Z936⟩,Z1996,Z3465,Z5254⟩,⟨(R u87 Z1183 87),(R u49 Z2499 49),Z3733,(R Z5678 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5764 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u87 (R u84 Z1228 84) 87),(R u49 Z2526 49),Z3813⟩,⟨⟨(R u87 Z342 87),(R Z6872 u40 40),(R u87 Z342 87),(R u87 Z342 87)⟩,(R u84 Z1447 84),(R u127 Z2818 127),(R (R Z4349 u22 22) u112 112)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z7361 u16 16) u64 64),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,Z1748,(R u45 (R u29 Z3115 29) 45),(R Z4962 u22 22)⟩,⟨⟨(R u84 Z1028 84),(R Z7711 u64 64),(R u84 Z1028 84),(R u84 Z1028 84)⟩,(R Z2176 u46 46),Z3555,(R Z5303 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5805 u106 106) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u90 Z1335 90),(R u49 Z2576 49),Z3860⟩,⟨⟨(R u1 Z414 1),(R Z7053 u16 16),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u29 Z1523 29),(R (R Z2866 u40 40) u64 64),(R Z4557 u102 102)⟩,⟨⟨(R (R Z772 u77 77) u111 111),(R (R (R Z7387 u16 16) u40 40) u64 64),(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,Z1853,Z3321,Z5025⟩,⟨⟨(R Z1093 u93 93),(R Z7790 u64 64),(R Z1093 u93 93),(R Z1093 u93 93)⟩,(R u107 Z2240 107),Z3619,(R (R Z5471 u22 22) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5858 u106 106) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u90 Z1356 90),(R u84 Z2673 84),Z4076⟩,⟨⟨(R u43 Z519 43),(R Z7232 u40 40),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u127 Z1608 127),Z2889,(R (R Z4626 u102 102) u106 106)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7540 u40 40),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u45 Z1892 45),Z3413,(R Z5212 u22 22)⟩,⟨⟨Z1143,(R (R Z7839 u40 40) u64 64),Z1143,Z1143⟩,(R (R u45 Z2312 45) u46 46),Z3680,(R (R (R Z5501 u22 22) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z6778 u16 16) u64 64),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1407,(R Z2756 u22 22),Z4214⟩,⟨⟨(R Z587 u16 16),(R Z7330 u16 16),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1660,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z4704 u112 112) u126 126)⟩,⟨⟨(R Z962 u23 23),Z7656,(R Z962 u23 23),(R Z962 u23 23)⟩,(R Z2021 u40 40),Z3491,Z5270⟩,⟨(R u87 Z1187 87),(R u113 Z2508 113),Z3759,(R (R Z5685 u102 102) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5694 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u87 Z1192 87),(R u113 Z2515 113),Z3764⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z6833 u40 40),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,Z1413,(R Z2782 u126 126),(R Z4232 u106 106)⟩,⟨⟨Z596,(R (R Z7337 u16 16) u40 40),Z596,Z596⟩,Z1673,(R u127 (R u107 Z3037 107) 127),(R Z4929 u102 102)⟩,⟨⟨(R u84 Z1016 84),(R Z7673 u40 40),(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R (R Z2046 u101 101) u111 111),Z3500,(R Z5279 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5772 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u87 Z1236 87),(R u113 Z2549 113),Z3823⟩,⟨⟨(R u8 Z354 8),(R (R Z6931 u16 16) u64 64),(R u8 Z354 8),(R u8 Z354 8)⟩,(R u29 Z1468 29),(R u87 Z2829 87),(R (R Z4361 u22 22) u126 126)⟩,⟨⟨(R u78 Z714 78),(R (R Z7371 u16 16) u40 40),(R u78 Z714 78),(R u78 Z714 78)⟩,(R (R Z1778 u102 102) u106 106),(R u127 Z3246 127),(R Z4996 u106 106)⟩,⟨⟨(R u84 Z1034 84),(R Z7740 u64 64),(R u84 Z1034 84),(R u84 Z1034 84)⟩,(R u43 Z2216 43),Z3578,(R (R Z5446 u22 22) u102 102)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5823 u102 102) u106 106) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u90 Z1340 90),(R u49 Z2588 49),Z3868⟩,⟨⟨Z474,(R Z7066 u16 16),Z474,Z474⟩,(R u90 (R u78 Z1562 78) 90),Z2874,(R Z4570 u112 112)⟩,⟨⟨(R u78 Z804 78),(R (R Z7397 u16 16) u64 64),(R u78 Z804 78),(R u78 Z804 78)⟩,Z1864,Z3327,(R Z5032 u102 102)⟩,⟨⟨Z1128,(R Z7796 u64 64),Z1128,Z1128⟩,(R u43 Z2246 43),Z3641,(R (R Z5479 u22 22) u126 126)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z6669 u40 40) u64 64),(R Z165 u20 20),(R Z165 u20 20)⟩,Z1362,(R u49 Z2688 49),(R Z4100 u106 106)⟩,⟨⟨(R u107 Z545 107),(R Z7286 u64 64),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1625,Z2916,(R Z4652 u106 106)⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z7584,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,Z1913,Z3434,(R Z5218 u22 22)⟩,⟨⟨(R u87 Z1176 87),(R Z7848 u64 64),(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R (R (R Z2457 u16 16) u40 40) u46 46),Z3708,(R Z5666 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5703 u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u87 Z1196 87),(R u113 Z2519 113),Z3793⟩,⟨⟨Z300,(R Z6855 u64 64),Z300,Z300⟩,(R u60 Z1432 60),(R (R Z2786 u102 102) u126 126),(R Z4246 u126 126)⟩,⟨⟨Z613,(R Z7345 u16 16),Z613,Z613⟩,(R u49 (R u1 Z1688 1) 49),(R u60 Z3067 60),(R Z4935 u126 126)⟩,⟨⟨(R u84 Z1020 84),(R Z7681 u64 64),(R u84 Z1020 84),(R u84 Z1020 84)⟩,(R (R (R Z2097 u72 72) u102 102) u112 112),Z3519,(R (R Z5286 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5779 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z1245 84),(R u113 Z2553 113),Z3830⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z6981 u64 64),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,(R u29 Z1473 29),Z2840,(R Z4492 u106 106)⟩,⟨⟨Z724,(R Z7378 u16 16),Z724,Z724⟩,Z1784,(R u127 (R Z3262 u111 111) 127),Z5012⟩,⟨⟨(R u84 Z1038 84),Z7772,(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R u43 Z2224 43),Z3598,(R (R Z5452 u22 22) u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5839 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u90 Z1346 90),(R u60 Z2645 60),Z3876⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z7141,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,Z1578,Z2878,Z4576⟩,⟨⟨(R (R Z828 u72 72) u112 112),(R Z7460 u64 64),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,Z1879,Z3375,(R (R Z5042 u106 106) u112 112)⟩,⟨⟨Z1134,(R Z7818 u40 40),Z1134,Z1134⟩,(R u60 (R u43 Z2250 43) 60),Z3653,(R (R Z5488 u22 22) u106 106)⟩⟩,⟨⟨⟨Z194,(R Z6742 u40 40),Z194,Z194⟩,Z1382,(R u113 Z2714 113),Z4106⟩,⟨⟨(R u107 Z556 107),(R (R Z7314 u16 16) u40 40),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1636,Z2946,(R (R Z4674 u106 106) u112 112)⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z7606 u40 40),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,(R (R Z1964 u40 40) u46 46),Z3462,(R Z5250 u102 102)⟩,⟨(R u87 Z1180 87),(R u49 Z2491 49),Z3716,(R Z5674 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5759 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1201,(R u49 Z2523 49),Z3800⟩,⟨⟨(R u8 Z307 8),(R Z6869 u40 40),(R u8 Z307 8),(R u8 Z307 8)⟩,(R u90 Z1442 90),(R (R Z2811 u23 23) u63 63),(R Z4344 u22 22)⟩,⟨⟨(R u45 Z631 45),(R Z7355 u16 16),(R u45 Z631 45),(R u45 Z631 45)⟩,(R u113 (R u65 Z1720 65) 113),(R u60 Z3076 60),(R Z4959 u22 22)⟩,⟨⟨(R u84 Z1024 84),Z7701,(R u84 Z1024 84),(R u84 Z1024 84)⟩,(R u45 (R u43 Z2103 43) 45),Z3546,(R (R Z5298 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5791 u102 102) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u90 Z1284 90),(R u113 Z2557 113),Z3854⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z7021 u64 64),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,(R u29 Z1489 29),Z2853,Z4500⟩,⟨⟨(R Z749 u16 16),(R (R Z7383 u16 16) u40 40),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u107 Z1815 107),Z3317,Z5017⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z7783 u40 40),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u107 Z2230 107),Z3615,(R (R Z5467 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5848 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u90 Z1351 90),Z2666,(R Z3966 u126 126)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z7162 u40 40) u64 64),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,(R u127 Z1605 127),Z2883,(R Z4616 u126 126)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z7511 u64 64),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1887,Z3397,(R (R Z5049 u112 112) u126 126)⟩,⟨⟨Z1140,(R Z7834 u40 40),Z1140,Z1140⟩,(R u45 Z2309 45),Z3670,(R (R Z5495 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6771 u16 16),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1387,Z2737,Z4206⟩,⟨⟨Z568,(R Z7323 u16 16),Z568,Z568⟩,(R (R Z1651 u16 16) u64 64),(R u60 Z2958 60),(R Z4694 u112 112)⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R Z7646 u40 40),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,(R Z2017 u40 40),Z3467,(R Z5256 u126 126)⟩,⟨(R u87 Z1184 87),(R u49 Z2505 49),Z3735,(R Z5680 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5766 u102 102) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u87 Z1229 87),(R u49 Z2528 49),Z3816⟩,⟨⟨(R u87 Z343 87),(R (R Z6873 u40 40) u64 64),(R u87 Z343 87),(R u87 Z343 87)⟩,(R u90 (R u84 Z1450 84) 90),(R u127 Z2821 127),(R (R Z4351 u22 22) u112 112)⟩,⟨⟨(R u78 Z708 78),(R Z7362 u16 16),(R u78 Z708 78),(R u78 Z708 78)⟩,Z1749,Z3176,(R (R Z4964 u22 22) u126 126)⟩,⟨⟨(R u84 Z1029 84),(R (R Z7722 u40 40) u64 64),(R u84 Z1029 84),(R u84 Z1029 84)⟩,(R Z2177 u46 46),Z3557,(R (R Z5305 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5807 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u90 Z1336 90),(R u49 Z2577 49),Z3861⟩,⟨⟨(R u65 Z440 65),(R Z7058 u16 16),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R Z1545 u14 14) u22 22) u26 26),Z2867,(R Z4560 u102 102)⟩,⟨⟨(R (R Z773 u77 77) u111 111),(R (R Z7391 u16 16) u64 64),(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,(R Z1858 u40 40),Z3322,(R Z5027 u126 126)⟩,⟨⟨Z1122,Z7791,Z1122,Z1122⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3620,(R (R Z5473 u22 22) u102 102)⟩⟩,⟨⟨⟨Z141,(R (R Z5864 u112 112) u126 126),Z141,Z141⟩,(R u90 Z1358 90),(R Z2675 u124 124),Z4082⟩,⟨⟨(R u43 Z522 43),(R Z7237 u64 64),(R u43 Z522 43),(R u43 Z522 43)⟩,(R u87 Z1615 87),Z2891,(R (R Z4628 u102 102) u106 106)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z7551 u64 64),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u45 Z1898 45),Z3417,(R Z5213 u22 22)⟩,⟨⟨Z1145,(R (R Z7841 u40 40) u64 64),Z1145,Z1145⟩,(R u45 (R u43 Z2383 43) 45),Z3682,(R (R Z5504 u22 22) u126 126)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6787 u40 40),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1408,(R Z2757 u22 22),Z4215⟩,⟨⟨(R Z588 u16 16),(R (R Z7331 u16 16) u64 64),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1661,Z2999,(R Z4716 u126 126)⟩,⟨⟨(R u87 (R u84 Z967 84) 87),(R Z7659 u64 64),(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,Z2029,Z3493,(R Z5271 u106 106)⟩,⟨(R u87 Z1188 87),(R u113 Z2509 113),Z3760,(R Z5687 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5696 u106 106) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u87 Z1193 87),(R u113 Z2516 113),Z3765⟩,⟨⟨(R u78 Z281 78),(R Z6842 u40 40),(R u78 Z281 78),(R u78 Z281 78)⟩,Z1419,(R Z2783 u102 102),(R Z4236 u112 112)⟩,⟨⟨Z602,(R Z7341 u16 16),Z602,Z602⟩,Z1675,(R u107 Z3041 107),(R Z4931 u106 106)⟩,⟨⟨(R u84 Z1017 84),(R Z7674 u40 40),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R Z2047 u111 111),Z3501,(R Z5280 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5774 u106 106) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z1238 84),(R u113 Z2550 113),Z3825⟩,⟨⟨(R u8 Z356 8),(R Z6958 u64 64),(R u8 Z356 8),(R u8 Z356 8)⟩,(R u29 Z1469 29),(R u127 Z2830 127),(R (R Z4363 u22 22) u126 126)⟩,⟨⟨(R u110 (R u78 Z715 78) 110),(R Z7375 u16 16),(R u110 (R u78 Z715 78) 110),(R u110 (R u78 Z715 78) 110)⟩,(R (R Z1779 u102 102) u106 106),(R u127 (R (R Z3258 u111 111) u125 125) 127),(R Z4997 u112 112)⟩,⟨⟨(R u84 Z1035 84),(R Z7765 u64 64),(R u84 Z1035 84),(R u84 Z1035 84)⟩,(R u43 Z2218 43),Z3582,(R (R Z5448 u22 22) u106 106)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5826 u102 102) u106 106) u126 126),Z88,Z88⟩,(R u90 Z1341 90),(R u49 Z2591 49),Z3873⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z7067 u16 16) u64 64),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,Z1572,Z2875,(R Z4571 u112 112)⟩,⟨⟨(R u78 Z806 78),(R Z7428 u40 40),(R u78 Z806 78),(R u78 Z806 78)⟩,Z1870,Z3328,(R (R Z5034 u102 102) u126 126)⟩,⟨⟨Z1130,(R Z7804 u40 40),Z1130,Z1130⟩,(R u43 Z2247 43),Z3644,(R (R Z5481 u22 22) u102 102)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z6671 u40 40) u64 64),(R u84 Z183 84),(R u84 Z183 84)⟩,Z1365,(R u49 Z2694 49),(R Z4101 u112 112)⟩,⟨⟨(R u107 Z548 107),(R Z7295 u16 16),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1626,(R u113 Z2921 113),(R Z4656 u112 112)⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z7587 u64 64),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,Z1949,Z3437,(R (R Z5220 u22 22) u126 126)⟩,⟨⟨(R u87 Z1177 87),(R Z7850 u64 64),(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3710,(R Z5667 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5755 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u87 Z1197 87),(R u113 Z2520 113),Z3794⟩,⟨⟨(R u8 Z302 8),(R Z6857 u40 40),(R u8 Z302 8),(R u8 Z302 8)⟩,(R (R Z1434 u20 20) u26 26),Z2787,(R Z4248 u126 126)⟩,⟨⟨Z614,(R (R Z7352 u16 16) u64 64),Z614,Z614⟩,(R u49 (R u1 Z1694 1) 49),(R (R u60 Z3073 60) u64 64),(R Z4954 u22 22)⟩,⟨⟨(R u84 Z1021 84),(R Z7684 u64 64),(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R (R (R Z2099 u72 72) u102 102) u112 112),Z3521,(R (R Z5287 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5781 u112 112) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1254,(R u113 Z2554 113),Z3833⟩,⟨⟨(R (R u8 Z376 8) u40 40),Z7005,(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,(R u29 Z1474 29),Z2841,(R Z4496 u112 112)⟩,⟨⟨(R Z746 u16 16),(R Z7379 u16 16),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u43 Z1789 43),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z5013 u102 102)⟩,⟨⟨(R u84 Z1039 84),(R Z7775 u64 64),(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R u43 Z2225 43),Z3601,(R Z5464 u22 22)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5841 u106 106) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u90 Z1348 90),(R Z2651 u20 20),Z3878⟩,⟨⟨(R u78 Z486 78),(R Z7144 u64 64),(R u78 Z486 78),(R u78 Z486 78)⟩,(R u29 Z1584 29),Z2880,(R Z4584 u126 126)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7462 u40 40),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1882,Z3380,(R Z5043 u106 106)⟩,⟨⟨Z1135,(R (R Z7822 u40 40) u64 64),Z1135,Z1135⟩,(R u43 Z2251 43),Z3654,(R (R Z5489 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6758 u40 40),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1383,(R u113 Z2720 113),Z4108⟩,⟨⟨(R u107 Z557 107),(R Z7318 u16 16),(R u107 Z557 107),(R u107 Z557 107)⟩,(R (R Z1648 u16 16) u64 64),(R u60 Z2947 60),(R (R Z4676 u106 106) u112 112)⟩,⟨⟨(R u90 Z926 90),Z7608,(R u90 Z926 90),(R u90 Z926 90)⟩,(R (R Z1965 u40 40) u46 46),Z3463,(R Z5252 u106 106)⟩,⟨(R u87 Z1181 87),(R u49 Z2495 49),Z3718,(R Z5675 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5762 u102 102) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u8 Z1221 8),(R u49 Z2524 49),Z3810⟩,⟨⟨(R u8 Z309 8),(R Z6870 u40 40),(R u8 Z309 8),(R u8 Z309 8)⟩,(R u84 Z1444 84),(R (R Z2812 u23 23) u63 63),(R (R Z4346 u22 22) u106 106)⟩,⟨⟨(R u45 Z633 45),(R (R Z7356 u16 16) u40 40),(R u45 Z633 45),(R u45 Z633 45)⟩,Z1731,(R (R u60 Z3077 60) u64 64),(R (R Z4960 u22 22) u106 106)⟩,⟨⟨(R u84 Z1025 84),(R Z7704 u64 64),(R u84 Z1025 84),(R u84 Z1025 84)⟩,(R u45 (R u43 Z2114 43) 45),Z3547,(R Z5299 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5802 u106 106) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1306 u93 93),(R u113 Z2558 113),Z3858⟩,⟨⟨Z406,(R (R Z7026 u40 40) u64 64),Z406,Z406⟩,(R u29 Z1490 29),(R (R Z2864 u40 40) u64 64),(R Z4508 u126 126)⟩,⟨⟨Z750,(R (R Z7384 u16 16) u40 40),Z750,Z750⟩,Z1837,Z3318,(R Z5019 u126 126)⟩,⟨⟨(R u87 Z1071 87),(R (R Z7786 u40 40) u64 64),(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R u107 Z2238 107),Z3616,(R (R Z5468 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5853 u106 106) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u90 Z1354 90),(R u84 Z2667 84),Z4056⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z7187 u16 16) u64 64),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,(R u87 Z1606 87),Z2885,(R Z4622 u102 102)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7535,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1888,Z3399,(R Z5052 u126 126)⟩,⟨⟨Z1141,(R (R Z7836 u40 40) u64 64),Z1141,Z1141⟩,(R u45 Z2310 45),Z3671,(R (R (R Z5497 u22 22) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z6773 u16 16) u40 40),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1388,Z2742,Z4208⟩,⟨⟨Z579,(R Z7324 u16 16),Z579,Z579⟩,Z1657,(R u60 Z2960 60),(R Z4696 u112 112)⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z7650,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,(R Z2018 u40 40),Z3488,Z5268⟩,⟨(R u87 Z1185 87),(R u113 Z2506 113),Z3756,(R (R Z5681 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5768 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u87 Z1231 87),(R u49 Z2529 49),Z3817⟩,⟨⟨(R u87 Z345 87),(R Z6880 u64 64),(R u87 Z345 87),(R u87 Z345 87)⟩,(R u90 Z1451 90),(R u127 (R u87 Z2822 87) 127),(R (R Z4352 u22 22) u112 112)⟩,⟨⟨(R u110 (R u78 Z710 78) 110),(R (R Z7364 u16 16) u40 40),(R u110 (R u78 Z710 78) 110),(R u110 (R u78 Z710 78) 110)⟩,Z1754,(R (R Z3179 u46 46) u64 64),Z4992⟩,⟨⟨(R u84 Z1030 84),(R Z7729 u64 64),(R u84 Z1030 84),(R u84 Z1030 84)⟩,(R Z2178 u46 46),Z3572,(R Z5308 u126 126)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5809 u112 112) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u90 Z1337 90),(R u49 Z2578 49),Z3863⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R Z7059 u16 16),(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,(R u90 Z1556 90),Z2868,Z4564⟩,⟨⟨(R (R Z774 u77 77) u111 111),(R Z7393 u16 16),(R (R Z774 u77 77) u111 111),(R (R Z774 u77 77) u111 111)⟩,(R Z1859 u40 40),Z3323,(R Z5029 u102 102)⟩,⟨⟨Z1124,Z7792,Z1124,Z1124⟩,(R u43 Z2243 43),Z3633,(R Z5474 u22 22)⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z6289 u16 16) u64 64),(R u8 Z146 8),(R u8 Z146 8)⟩,(R u90 Z1359 90),Z2681,Z4084⟩,⟨⟨(R u43 Z525 43),Z7261,(R u43 Z525 43),(R u43 Z525 43)⟩,(R u127 (R u87 Z1616 87) 127),Z2892,(R (R Z4632 u102 102) u112 112)⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R (R Z7556 u40 40) u64 64),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,(R u45 Z1899 45),Z3418,(R (R Z5214 u22 22) u102 102)⟩,⟨⟨Z1146,(R (R Z7842 u40 40) u64 64),Z1146,Z1146⟩,(R u45 (R u43 Z2393 43) 45),Z3683,Z5663⟩⟩,⟨⟨⟨Z247,(R Z6800 u40 40),Z247,Z247⟩,Z1409,Z2764,Z4216⟩,⟨⟨Z589,(R Z7333 u16 16),Z589,Z589⟩,Z1670,(R u60 (R u43 Z3002 43) 60),(R Z4922 u22 22)⟩,⟨⟨(R u87 (R u84 Z968 84) 87),(R Z7661 u40 40),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,Z2032,Z3495,(R Z5272 u112 112)⟩,⟨(R u87 Z1189 87),(R u113 Z2510 113),Z3761,(R Z5688 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5698 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u87 Z1194 87),(R u113 Z2517 113),Z3767⟩,⟨⟨(R u78 Z290 78),(R Z6850 u40 40),(R u78 Z290 78),(R u78 Z290 78)⟩,(R u60 Z1420 60),(R (R Z2784 u102 102) u126 126),Z4238⟩,⟨⟨Z609,(R (R Z7342 u16 16) u64 64),Z609,Z609⟩,Z1677,(R u127 (R u107 Z3042 107) 127),(R Z4932 u112 112)⟩,⟨⟨(R u84 Z1018 84),(R Z7675 u40 40),(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R (R Z2048 u101 101) u111 111),Z3506,Z5281⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5775 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1240 84),(R u113 Z2551 113),Z3826⟩,⟨⟨(R u8 Z359 8),(R Z6970 u64 64),(R u8 Z359 8),(R u8 Z359 8)⟩,(R u29 Z1471 29),(R u127 (R u87 Z2831 87) 127),Z4476⟩,⟨⟨(R u110 (R u78 Z717 78) 110),(R (R Z7376 u16 16) u64 64),(R u110 (R u78 Z717 78) 110),(R u110 (R u78 Z717 78) 110)⟩,(R Z1780 u102 102),(R u127 (R (R Z3260 u111 111) u125 125) 127),Z4998⟩,⟨⟨(R u84 Z1036 84),Z7766,(R u84 Z1036 84),(R u84 Z1036 84)⟩,(R u43 Z2222 43),Z3587,(R (R Z5449 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5828 u102 102) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u90 Z1342 90),Z2628,Z3874⟩,⟨⟨(R Z481 u14 14),(R Z7112 u40 40),(R Z481 u14 14),(R Z481 u14 14)⟩,(R u29 Z1573 29),Z2876,(R Z4572 u112 112)⟩,⟨⟨Z809,(R Z7433 u64 64),Z809,Z809⟩,Z1875,Z3339,(R Z5036 u106 106)⟩,⟨⟨Z1131,(R (R Z7807 u40 40) u64 64),Z1131,Z1131⟩,(R u60 (R u43 Z2248 43) 60),Z3649,(R (R (R Z5482 u22 22) u102 102) u106 106)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z6725 u40 40),(R u84 Z187 84),(R u84 Z187 84)⟩,Z1371,(R u49 Z2700 49),(R Z4103 u112 112)⟩,⟨⟨(R u107 Z551 107),(R (R Z7301 u16 16) u40 40),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1627,(R u113 Z2928 113),(R Z4666 u126 126)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z7601,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,Z1950,Z3439,Z5248⟩,⟨⟨(R u87 Z1178 87),(R Z7851 u64 64),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),Z3712,Z5668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5756 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u87 Z1198 87),(R u113 Z2521 113),Z3795⟩,⟨⟨(R u8 Z304 8),(R Z6863 u40 40),(R u8 Z304 8),(R u8 Z304 8)⟩,(R u90 Z1440 90),(R (R Z2809 u23 23) u63 63),(R Z4329 u22 22)⟩,⟨⟨Z615,(R Z7353 u16 16),Z615,Z615⟩,(R u49 (R u1 Z1697 1) 49),(R (R u60 Z3074 60) u64 64),(R Z4956 u22 22)⟩,⟨⟨(R u84 Z1022 84),(R Z7686 u64 64),(R u84 Z1022 84),(R u84 Z1022 84)⟩,(R (R Z2100 u72 72) u112 112),Z3525,(R Z5288 u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5784 u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1278 u26 26),(R u113 Z2555 113),Z3847⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),(R Z7008 u64 64),(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,(R u29 Z1475 29),Z2844,Z4497⟩,⟨⟨(R Z747 u16 16),(R Z7380 u16 16),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u43 Z1792 43),(R u127 Z3299 127),(R Z5015 u106 106)⟩,⟨⟨(R u84 Z1040 84),Z7778,(R u84 Z1040 84),(R u84 Z1040 84)⟩,(R u107 Z2228 107),Z3613,(R (R Z5465 u22 22) u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5843 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u90 Z1349 90),(R u84 Z2661 84),Z3879⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z7146 u40 40),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,(R u87 Z1603 87),Z2881,(R Z4600 u106 106)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7473 u64 64),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1885,Z3392,(R (R Z5045 u106 106) u126 126)⟩,⟨⟨Z1136,(R Z7826 u64 64),Z1136,Z1136⟩,(R u60 (R u43 Z2252 43) 60),Z3656,(R (R Z5492 u22 22) u126 126)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6764 u16 16),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1384,Z2734,(R Z4116 u126 126)⟩,⟨⟨(R u107 Z558 107),(R (R Z7319 u16 16) u64 64),(R u107 Z558 107),(R u107 Z558 107)⟩,(R (R Z1649 u16 16) u64 64),(R u60 Z2949 60),(R Z4680 u106 106)⟩,⟨⟨(R u90 Z927 90),(R Z7611 u64 64),(R u90 Z927 90),(R u90 Z927 90)⟩,(R (R Z1967 u40 40) u46 46),Z3464,(R Z5253 u112 112)⟩,⟨(R u87 Z1182 87),(R u49 Z2496 49),Z3719,Z5676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5763 u102 102) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1223 u20 20) u22 22) u23 23),(R u49 Z2525 49),Z3811⟩,⟨⟨(R u87 Z340 87),(R Z6871 u40 40),(R u87 Z340 87),(R u87 Z340 87)⟩,Z1445,(R u127 Z2815 127),(R (R Z4348 u22 22) u106 106)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z7358 u16 16),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,Z1742,(R (R u60 Z3078 60) u64 64),(R (R Z4961 u22 22) u112 112)⟩,⟨⟨(R u84 Z1027 84),Z7708,(R u84 Z1027 84),(R u84 Z1027 84)⟩,Z2175,Z3550,(R (R Z5301 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5803 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u90 Z1334 90),Z2574,Z3859⟩,⟨⟨(R u1 Z408 1),Z7032,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1519,(R (R Z2865 u40 40) u64 64),Z4556⟩,⟨⟨Z758,(R (R Z7385 u16 16) u40 40),Z758,Z758⟩,Z1840,Z3320,(R Z5024 u112 112)⟩,⟨⟨(R u87 Z1072 87),Z7787,(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u107 Z2239 107),Z3618,(R Z5469 u22 22)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5855 u106 106) u112 112) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u90 Z1355 90),(R u84 Z2670 84),(R Z4063 u22 22)⟩,⟨⟨Z512,Z7194,Z512,Z512⟩,(R u127 (R u87 Z1607 87) 127),Z2888,(R Z4624 u102 102)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7538 u64 64),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1889,Z3412,(R Z5210 u22 22)⟩,⟨⟨Z1142,(R Z7837 u40 40),Z1142,Z1142⟩,(R u45 Z2311 45),Z3672,(R (R Z5499 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6777 u16 16),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1397,Z2748,Z4213⟩,⟨⟨(R Z586 u16 16),(R (R Z7326 u16 16) u40 40),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1658,(R Z2971 u26 26),(R (R Z4702 u112 112) u126 126)⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z7654 u40 40),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,(R Z2020 u40 40),Z3489,(R Z5269 u102 102)⟩,⟨(R u87 Z1186 87),(R u113 Z2507 113),Z3758,(R (R Z5682 u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5769 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u87 (R u84 Z1232 84) 87),(R u49 Z2531 49),Z3818⟩,⟨⟨(R u87 Z346 87),(R Z6895 u40 40),(R u87 Z346 87),(R u87 Z346 87)⟩,(R u90 (R u84 Z1453 84) 90),(R u87 Z2823 87),(R Z4353 u22 22)⟩,⟨⟨(R u78 Z711 78),(R Z7366 u16 16),(R u78 Z711 78),(R u78 Z711 78)⟩,Z1755,(R (R Z3181 u46 46) u64 64),Z4993⟩,⟨⟨(R u84 Z1031 84),Z7733,(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u43 Z2213 43),Z3574,(R Z5444 u22 22)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5812 u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u90 Z1338 90),(R u49 Z2579 49),Z3864⟩,⟨⟨Z459,(R Z7060 u16 16),Z459,Z459⟩,(R u90 (R u78 Z1557 78) 90),Z2869,(R Z4568 u106 106)⟩,⟨⟨(R Z775 u111 111),(R (R Z7394 u16 16) u64 64),(R Z775 u111 111),(R Z775 u111 111)⟩,(R Z1862 u40 40),Z3325,(R (R Z5030 u102 102) u106 106)⟩,⟨⟨Z1125,(R Z7793 u64 64),Z1125,Z1125⟩,(R u43 Z2244 43),Z3635,(R (R Z5475 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z6597 u64 64),(R u8 Z152 8),(R u8 Z152 8)⟩,Z1360,(R u49 Z2682 49),(R Z4092 u102 102)⟩,⟨⟨(R u43 Z530 43),(R Z7264 u64 64),(R u43 Z530 43),(R u43 Z530 43)⟩,(R u127 Z1617 127),Z2893,(R (R Z4644 u102 102) u126 126)⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z7572 u40 40),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,(R u45 Z1904 45),Z3432,(R (R Z5216 u22 22) u106 106)⟩,⟨⟨Z1147,(R Z7845 u64 64),Z1147,Z1147⟩,(R u45 (R u43 Z2395 43) 45),Z3684,(R Z5664 u102 102)⟩⟩,⟨⟨⟨(R u8 Z251 8),(R Z6812 u40 40),(R u8 Z251 8),(R u8 Z251 8)⟩,Z1411,Z2773,(R Z4224 u102 102)⟩,⟨⟨(R Z590 u16 16),(R Z7334 u16 16),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1671,(R u60 (R u43 Z3007 43) 60),Z4925⟩,⟨⟨(R u84 Z970 84),(R Z7667 u40 40),(R u84 Z970 84),(R u84 Z970 84)⟩,(R (R Z2043 u101 101) u111 111),Z3496,Z5273⟩,⟨(R u87 Z1190 87),(R u113 Z2511 113),Z3762,(R Z5691 u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19118 ok19118)
