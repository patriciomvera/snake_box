import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s39664 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457359) (lf 90117) (lf 90117)) (node (lf 810742502000967812) (lf 12080021544) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8412670172895966150788) (lf 15973736558) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 8560118003799113007142) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187435657) (lf 1144021517400522768) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449600039) (lf 136353267253326) (lf 7449600039) (lf 7449600039)) (node (lf 121510062301325) (lf 130851011411976) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735119) (lf 1062950678941237304) (lf 8523735119) (lf 8523735119))) (node (node (lf 44531361898509) (lf 954870335600754742) (lf 44531361898509) (lf 44531361898509)) (node (lf 101717107957911) (lf 9298059832039456702516) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745107) (lf 828759097989333006) (lf 1745107) (lf 1745107)) (node (lf 17114783975) (lf 127556503011396) (lf 17114783975) (lf 17114783975))) (node (node (lf 1253401) (lf 8265042144118633463824) (lf 1253401) (lf 1253401)) (node (lf 1024045) (lf 950360686377500692) (lf 1024045) (lf 1024045)) (node (lf 1728715) (lf 6567806592340562624548) (lf 1728715) (lf 1728715)) (lf 3547567))) (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (node (lf 57728185999399) (lf 113261241024556) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 6272631650169745866760) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 127554489745446) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 13087637548) (lf 11476787339) (lf 11476787339)) (node (lf 819754100241744018) (lf 1116979577059868702) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 100949364644900102929432590) (lf 8560036924712169029644) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 202317522337872) (lf 1071971072335528016) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 114908697043081) (lf 1144030866671910996) (lf 114908697043081) (lf 114908697043081)) (node (lf 1515577) (lf 9298167919530025418806) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 8781587005880947834894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641238713) (lf 130857722298476) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101715094446217) (lf 116558433779736) (lf 101715094446217) (lf 101715094446217)) (node (lf 516151) (lf 14161330214) (lf 516151) (lf 516151)) (node (lf 16980386013) (lf 6789203550022498926628) (lf 16980386013) (lf 16980386013)) (lf 3424537))) (node (node (node (lf 13221568645) (lf 3309941) (lf 13221568645) (lf 13221568645)) (node (lf 3020251173) (lf 105565330604086) (lf 3020251173) (lf 3020251173)) (node (lf 1044949476249747652) (lf 93467615510536) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16846266603) (lf 97867943788586) (lf 16846266603) (lf 16846266603))) (node (node (lf 112709673787525) (lf 16643981347) (lf 112709673787525) (lf 112709673787525)) (node (lf 7852204085) (lf 9150593953745941037086) (lf 7852204085) (lf 7852204085)) (node (lf 53331750412361) (lf 1098975075497836556) (lf 53331750412361) (lf 53331750412361)) (node (lf 112434676557187076642734132) (lf 104465550524466) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1220629) (lf 100065222246416) (lf 1220629) (lf 1220629)) (node (lf 66524279119897) (lf 1004380791356112904) (lf 66524279119897) (lf 66524279119897)) (node (lf 2023623) (lf 7010528441314304147476) (lf 2023623) (lf 2023623)) (lf 2072701)) (node (node (lf 12819095707) (lf 8264916047727113371672) (lf 12819095707) (lf 12819095707)) (node (lf 1144019871287656606) (lf 129756533489772) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1585320401457348688) (lf 8781587017975575740452) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457327))) (node (node (node (lf 10134610055) (lf 3383707) (lf 10134610055) (lf 10134610055)) (node (lf 97318390243469) (lf 139650862661696) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162629) (lf 8707691939896383438856) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 8707908131370195288106) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 81605370651179753903570950) (lf 954870333990141982) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 134702322458773) (lf 1135017065582231592) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912858317001) (lf 114358605185036) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298276040563618513108) (lf 129754720993336) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 954862087250813060) (lf 864770297587630096) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 864792845495992472) (lf 950360685840629772) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1007709) (lf 127553281785876) (lf 1007709) (lf 1007709)) (lf 14093884496544365527102)) (node (node (lf 105563720712336) (lf 9298275989428408090648) (lf 105563720712336) (lf 105563720712336)) (node (lf 46734412161093) (lf 1098994320709419076) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 801737501835673638) (lf 1925283) (lf 1925283)) (lf 3227973)))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 13690830888) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893181639) (lf 7010393326728413020168) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 8707718977986822127654) (lf 16443547813) (lf 16443547813))) (node (node (lf 900803497552822404) (lf 878300893584719896) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1360147564766511118) (lf 136353669906516) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 130305886822541) (lf 7010402336126691033100) (lf 130305886822541) (lf 130305886822541)) (node (lf 139654017663206) (lf 936853187909517374) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1225023080250851336) (lf 900827140743299136) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 101717107859607) (lf 9150512901047276126260) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 1062946278613024782) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 8707908152260916215888) (lf 2039929) (lf 2039929))) (node (node (lf 10330573011789929414664) (lf 9150512881256066826256) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1423205656265392172) (lf 14966489108) (lf 1423205656265392172) (lf 1423205656265392172)) (node (lf 1663131) (lf 8560054952304818077732) (lf 1663131) (lf 1663131)) (lf 3326221))) (node (node (node (lf 1409359877) (lf 3309923) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 138550008840236) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 8707601867903835865096) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8121032745) (lf 134151559610406) (lf 8121032745) (lf 8121032745))) (node (node (lf 7453250302387237781643) (lf 13087719478) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1089971177395601554) (lf 6715425577628246376478) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 113813078204559) (lf 6567806579146423091212) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 1099005864239333480) (lf 16443662515) (lf 16443662515))) (node (node (lf 11879456905) (lf 83572547584016) (lf 11879456905) (lf 11879456905)) (node (lf 66524279136309) (lf 9150539929242110165056) (lf 66524279136309) (lf 66524279136309)) (node (lf 680007) (lf 127552879132686) (lf 680007) (lf 680007)) (lf 136905708339384)) (node (node (lf 253979) (lf 139648178307096) (lf 253979) (lf 253979)) (node (lf 1040447) (lf 1071979318270083114) (lf 1040447) (lf 1040447)) (node (lf 794719) (lf 97867541135396) (lf 794719) (lf 794719)) (lf 3359007))) (node (node (node (lf 11074183301) (lf 3424633) (lf 11074183301) (lf 11074183301)) (node (lf 7315234859) (lf 116560447045686) (lf 7315234859) (lf 7315234859)) (node (lf 1044949476249731208) (lf 882802293115224072) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943819) (lf 7231979454286396899370) (lf 16040943819) (lf 16040943819))) (node (node (lf 918813498284261508) (lf 16912769148) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557072917) (lf 819754091852234792) (lf 3557072917) (lf 3557072917)) (node (lf 53331750412305) (lf 97865930522636) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104664576213) (lf 130853829984306) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10182981059645284720644) (lf 113259361976336) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 66524279021593) (lf 950357387037261832) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510288981) (lf 1098975076034707476) (lf 6510288981) (lf 6510288981)) (lf 14020088513050675347548)) (node (node (lf 105014031999119) (lf 9297969744653746339864) (lf 105014031999119) (lf 105014031999119)) (node (lf 175926223028280) (lf 950367285460631602) (lf 175926223028280) (lf 175926223028280)) (node (lf 106994141370981130044981282) (lf 9003056033251550101540) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506487))) (node (node (node (lf 13356032135) (lf 3506559) (lf 13356032135) (lf 13356032135)) (node (lf 792728653582860428) (lf 123158724870216) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344827939109294114947140) (lf 7674728314962298044424) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 129753781469226) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 113809185431687) (lf 98966985670696) (lf 113809185431687) (lf 113809185431687)) (node (lf 1098977826827436180) (lf 9150395803058917769260) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 114912858284177) (lf 8781713105571002810380) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298262528114529304756) (lf 8781587032269226901566) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 2080563219) (lf 1143993478645350416) (lf 2080563219) (lf 2080563219)) (node (lf 1116998273120780440) (lf 1098994316951322636) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 679963) (lf 130851816718356) (lf 679963) (lf 679963)) (lf 140204578889919)) (node (node (lf 123158188458128) (lf 98966650126366) (lf 123158188458128) (lf 123158188458128)) (node (lf 125907840344261) (lf 1044949469739343952) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852597349) (lf 1044931881714122790) (lf 7852597349) (lf 7852597349)) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 126456052375714) (lf 16643981352) (lf 126456052375714) (lf 126456052375714)) (node (lf 13893165191) (lf 792711608869699592) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 8707745999584586399782) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 954870333587488792) (lf 1006739467) (lf 1006739467)) (node (lf 11879678096) (lf 138553498501216) (lf 11879678096) (lf 11879678096)) (node (lf 8707800064226900869260) (lf 6272631652368769122316) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144045712696983758) (lf 1098982774495150142) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 97316511015053) (lf 1135014321366990912) (lf 97316511015053) (lf 97316511015053)) (node (lf 135802505322675) (lf 9150593965840568942644) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762089264516544363790356) (lf 7010591488410552565774) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13872496543863466164280) (lf 129756331606096) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10268893333) (lf 10200875032) (lf 10268893333) (lf 10268893333)) (node (lf 4362592287) (lf 1044957720103157796) (lf 4362592287) (lf 4362592287)) (node (lf 6510321749) (lf 828759099465728036) (lf 6510321749) (lf 6510321749)) (lf 3457297))) (node (node (node (lf 2483134469) (lf 3375473) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 109963242962996) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 792724803009429512) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835899593) (lf 1044931881982558250) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887797105876965343236) (lf 13423370312) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339638579221) (lf 9371756724247253647390) (lf 31339638579221) (lf 31339638579221)) (node (lf 8781650092566125297806) (lf 8707628891700623392780) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007157) (lf 15839133804) (lf 2007157) (lf 2007157))) (node (node (lf 7674638247921714299016) (lf 7526956208386795044880) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 31339772715033) (lf 8265060189303468556360) (lf 31339772715033) (lf 31339772715033)) (node (lf 974871) (lf 9003083042754686468110) (lf 974871) (lf 974871)) (lf 1024123)) (node (node (lf 1302559) (lf 810731499300388888) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 122607493316658) (lf 69823216672799) (lf 69823216672799)) (node (lf 1843423) (lf 9002839860469435924516) (lf 1843423) (lf 1843423)) (lf 3490079))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 139650191573046) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893214411) (lf 1071953477465128968) (lf 13893214411) (lf 13893214411)) (node (lf 1941613) (lf 9002866885365735079978) (lf 1941613) (lf 1941613))) (node (node (lf 918828891648401540) (lf 107212987236382) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716973740197) (lf 1008905279020367912) (lf 101716973740197) (lf 101716973740197)) (node (lf 44535388905489) (lf 101164465455116) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104933028053) (lf 8560172056890246201400) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 99516071190661) (lf 138548129792016) (lf 99516071190661) (lf 99516071190661)) (node (lf 136901614297269) (lf 14966390792) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510288969) (lf 9002812830075578630164) (lf 6510288969) (lf 6510288969)) (lf 139105000128748)) (node (node (lf 15100797081) (lf 7527136356769936703512) (lf 15100797081) (lf 15100797081)) (node (lf 12953526449) (lf 1062965522885083192) (lf 12953526449) (lf 12953526449)) (node (lf 1876163) (lf 129753378816036) (lf 1876163) (lf 1876163)) (lf 3244349))) (node (node (node (lf 40133852274697) (lf 10939924496) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062946280693858444) (lf 113263388508236) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724082885) (lf 114358336749576) (lf 114912724082885) (lf 114912724082885)) (node (lf 1067481769849749676) (lf 936846590839750706) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 711647915559436422) (lf 918841537910636588) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 34638441930791) (lf 8265096202707324796972) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085556881) (lf 8707529813608332689422) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147447) (lf 129755123646526) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893319) (lf 9150395787665754980368) (lf 10268893319) (lf 10268893319)) (node (lf 417835) (lf 1004393985898496014) (lf 417835) (lf 417835)) (node (lf 104576584825608356753915930) (lf 6567788577942053109796) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1148555360443547838)) (node (node (lf 1400995) (lf 112160789856286) (lf 1400995) (lf 1400995)) (node (lf 125907571875973) (lf 1062977069569114216) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 11812519974) (lf 7315693605) (lf 7315693605)) (lf 3490121)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 31338833174565) (lf 100067101294636) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453641) (lf 792714907404632072) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 114360350015526) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403029131) (lf 327715) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 139654889193596) (lf 1466419) (lf 1466419)) (node (lf 1695823) (lf 7674584201973245181964) (lf 1695823) (lf 1695823)) (node (lf 7315726417) (lf 1062957276011003972) (lf 7315726417) (lf 7315726417))) (node (node (lf 14026940559) (lf 1008916280780783688) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651925142) (lf 9150449851752004452406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364932) (lf 9002866869972572291086) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13872496542763149099064) (lf 129757942218856) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12416393367) (lf 105563317338136) (lf 12416393367) (lf 12416393367)) (node (lf 69823350956087) (lf 14966620196) (lf 69823350956087) (lf 69823350956087)) (node (lf 8389369941) (lf 1044931881579905060) (lf 8389369941) (lf 8389369941)) (lf 3277077))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 1053936882281627786) (lf 123157382692916) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107132035269) (lf 8781397851398063046664) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355080093896) (lf 7010564482205951082538) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 95117487743115) (lf 14228414548) (lf 95117487743115) (lf 95117487743115)) (node (lf 29140480991253) (lf 9371810767442782191646) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523156041) (lf 936845488912203788) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727597867061) (lf 101167015591986) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013707411) (lf 86871082516496) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542169) (lf 9371954909019137376334) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728663) (lf 6789140490831622602772) (lf 1728663) (lf 1728663)) (lf 16980599019)) (node (node (lf 10551960982613777367054) (lf 1116976278524985368) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200686117023) (lf 116011631509572) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843297) (lf 8560172045895129923620) (lf 1843297) (lf 1843297)) (lf 3326245))) (node (node (node (lf 9597689991) (lf 3391869) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577771) (lf 116561118134336) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893197963) (lf 8707664918298619166728) (lf 13893197963) (lf 13893197963)) (node (lf 7315497005) (lf 8560226092389193351210) (lf 7315497005) (lf 7315497005))) (node (node (lf 5301739535) (lf 819744752982736926) (lf 5301739535) (lf 5301739535)) (node (lf 134702322573461) (lf 1116992771199516712) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223433) (lf 8707745985290935238668) (lf 6510223433) (lf 6510223433)) (node (lf 136905641074869) (lf 114361557975096) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 810731505810817156) (lf 7379409277394614468624) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288703129) (lf 950350790235832332) (lf 106115288703129) (lf 106115288703129)) (node (lf 5973286937) (lf 8560145015501272629268) (lf 5973286937) (lf 5973286937)) (lf 139104597410012)) (node (node (lf 12953264273) (lf 8265096191712208519192) (lf 12953264273) (lf 12953264273)) (node (lf 1614019) (lf 950373883335802942) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 6567806593440074252326) (lf 1892547) (lf 1892547)) (lf 3473729))) (node (node (node (lf 110510650499207) (lf 878301992559493136) (lf 110510650499207) (lf 110510650499207)) (node (lf 4228210703) (lf 138552156323916) (lf 4228210703) (lf 4228210703)) (node (lf 130305886871693) (lf 127552476479496) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 11946819634) (lf 1957999) (lf 1957999))) (node (node (lf 927828394321764486) (lf 1116991674574110772) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 93696104730989123407855638) (lf 7822284277342989189172) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1008921229322190992) (lf 8781397854696597929998) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130791) (lf 8707800059272789360708) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671546503) (lf 7379562399781945344016) (lf 10671546503) (lf 10671546503)) (node (lf 532525) (lf 1044957718626762766) (lf 532525) (lf 532525)) (node (lf 2056413) (lf 8707610890496253411364) (lf 2056413) (lf 2056413)) (lf 3260675)) (node (node (lf 88255274378863047984037892) (lf 136350046027806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167502018) (lf 1099008065611399276) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 8560090982201348735014) (lf 15906709733) (lf 15906709733)) (lf 3457357))))) (node (node (node (node (node (lf 90119) (lf 3490127) (lf 90119) (lf 90119)) (node (lf 1026919682631049378) (lf 12214255656) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630279) (lf 16376291444) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 8707691956389057855526) (lf 15906676933) (lf 15906676933))) (node (node (lf 684626317392527492) (lf 10939990040) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449403407) (lf 138552290541646) (lf 7449403407) (lf 7449403407)) (node (lf 130306155323533) (lf 134149546344456) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773485263) (lf 1071957878195994680) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 44531361898505) (lf 1008913531129298998) (lf 44531361898505) (lf 44531361898505)) (node (lf 135802102669491) (lf 7600977391653600460852) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728707) (lf 855780695753605134) (lf 1728707) (lf 1728707)) (node (lf 17114783927) (lf 8781713136357328388164) (lf 17114783927) (lf 17114783927))) (node (node (lf 31337759301641) (lf 9150485859658302554128) (lf 31337759301641) (lf 31337759301641)) (node (lf 8389140533) (lf 1062965520469164052) (lf 8389140533) (lf 8389140533)) (node (lf 2056403) (lf 6789167521225479897124) (lf 2056403) (lf 2056403)) (lf 3293449))) (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 116559775957036) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877828) (lf 792723703497785352) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8121032807) (lf 9003074048749571244070) (lf 8121032807) (lf 8121032807))) (node (node (lf 13624270987) (lf 12080930868) (lf 13624270987) (lf 13624270987)) (node (lf 1089971177462849698) (lf 1144001175226744862) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 100949364644899552838074382) (lf 8707610877302113878028) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 202317388120144) (lf 13960085584) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 11879456909) (lf 1117015865977405536) (lf 11879456909) (lf 11879456909)) (node (lf 35737953558581) (lf 9372062982216054931510) (lf 35737953558581) (lf 35737953558581)) (node (lf 729159) (lf 114358739402766) (lf 729159) (lf 729159)) (node (lf 136905708437736) (lf 134156257230956) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12416393353) (lf 123155503644696) (lf 12416393353) (lf 12416393353)) (node (lf 4228309023) (lf 1004403883382341674) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 7010564478907416199204) (lf 14832804045) (lf 14832804045)) (lf 3473689))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 109963377180726) (lf 24741897609229) (lf 24741897609229)) (node (lf 936859236700815496) (lf 801737499822407688) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726091) (lf 7010591503803715354666) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552868493) (lf 16644333688) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638464533) (lf 9371954882630858309662) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436465225) (lf 11812306956) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028083) (lf 8560226096787239862322) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 46732801155093) (lf 105562780467216) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953443865) (lf 1004392885984198664) (lf 35737953443865) (lf 35737953443865)) (node (lf 1630359) (lf 93468420816916) (lf 1630359) (lf 1630359)) (lf 8389615733)) (node (node (lf 10671546511) (lf 6715425574329711493144) (lf 10671546511) (lf 10671546511)) (node (lf 139650863194270) (lf 134154580000884) (lf 139650863194270) (lf 139650863194270)) (node (lf 1585320401457315920) (lf 114360215797796) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522863))) (node (node (node (lf 11208351879) (lf 3408255) (lf 11208351879) (lf 11208351879)) (node (lf 130304007577765) (lf 112163608428616) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 101164197019656) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 8781695107665167712298) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 87420906365067) (lf 1008913529518686238) (lf 87420906365067) (lf 87420906365067)) (node (lf 828761849185206420) (lf 1117015860944044072) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709085573325) (lf 8707908114877520871436) (lf 123709085573325) (lf 123709085573325)) (node (lf 9298276040563618513076) (lf 130854232637496) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1237015) (lf 900799095143464976) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780468) (lf 950367282910494732) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 761883) (lf 8781713109969049321492) (lf 761883) (lf 761883)) (lf 14093884494345342271550)) (node (node (lf 123155906756752) (lf 9372080980121890029592) (lf 123155906756752) (lf 123155906756752)) (node (lf 97926681079912863791333380) (lf 14161576004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 828759099599945766) (lf 1990851) (lf 1990851)) (lf 3260741)))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 13825065000) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 8559919828922833928200) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 8781505954281794551846) (lf 15369543845) (lf 15369543845))) (node (node (lf 900803498022609030) (lf 878301993096364056) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1360147564766478350) (lf 138552693194836) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 130306960629901) (lf 8559928838321111941132) (lf 130306960629901) (lf 130306960629901)) (node (lf 131407344877774) (lf 1044939578966605886) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1225023080250834952) (lf 918841539252813888) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 135802102669479) (lf 9298086853637220974644) (lf 135802102669479) (lf 135802102669479)) (node (lf 51132995510293) (lf 1071953477867782158) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440295481) (lf 8781695128555888640080) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10330573028832560988180) (lf 9150539902853831098384) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564735) (lf 1004396186398179364) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 8707628904894762926116) (lf 2056347) (lf 2056347)) (lf 3162383))) (node (node (node (lf 2483101701) (lf 3244397) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 139649520484396) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485861384) (lf 8781388844198808289288) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047028777) (lf 801737502104109098) (lf 7047028777) (lf 7047028777))) (node (node (lf 1155085) (lf 12886237248) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 8264952079822667284510) (lf 1482805) (lf 1482805)) (node (lf 131405532684431) (lf 7010528436916257636364) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880243) (lf 15570698344) (lf 16577880243) (lf 16577880243))) (node (node (lf 14026940553) (lf 5829855753602429288464) (lf 14026940553) (lf 14026940553)) (node (lf 35737953558569) (lf 9298113881832055013440) (lf 35737953558569) (lf 35737953558569)) (node (lf 778263) (lf 8781713106670514438158) (lf 778263) (lf 778263)) (lf 136905574121656)) (node (node (lf 10671579283) (lf 711652306692849688) (lf 10671579283) (lf 10671579283)) (node (lf 8523341855) (lf 14161362986) (lf 8523341855) (lf 8523341855)) (node (lf 778319) (lf 7010591500505180471332) (lf 778319) (lf 778319)) (lf 3408159))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 123157516910646) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 936845488643768328) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 8560145027595900534826) (lf 16040943787) (lf 16040943787))) (node (node (lf 7527046280383705464964) (lf 16913031292) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7852171301) (lf 864790088797028392) (lf 7852171301) (lf 7852171301)) (node (lf 5436465169) (lf 7010591487311040937996) (lf 5436465169) (lf 5436465169)) (node (lf 139104664576181) (lf 134152364916786) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516071190675) (lf 116557896908816) (lf 99516071190675) (lf 99516071190675)) (node (lf 94300641436780481776877592) (lf 1004403881100640264) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 5973385289) (lf 11812372500) (lf 5973385289) (lf 5973385289)) (lf 139105067245805)) (node (node (lf 8191210140077751713934) (lf 9371756720948718764056) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691389105) (lf 1062965522482430002) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892581) (lf 127554355527716) (lf 1892581) (lf 1892581)) (lf 3522871))) (node (node (node (lf 7305658333200028598407) (lf 3539327) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1062946280693907620) (lf 136352864600136) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827885064449117683724) (lf 8707745983091911983112) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127393965) (lf 130853293113386) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113810124972175) (lf 100066497314856) (lf 113810124972175) (lf 113810124972175)) (node (lf 1098979476296204436) (lf 9297969755648862617644) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709085573265) (lf 129751768203276) (lf 123709085573265) (lf 123709085573265)) (node (lf 9298276040562678857908) (lf 114361960628286) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 3691241495) (lf 7379472327789397770256) (lf 3691241495) (lf 3691241495)) (node (lf 1116998273120764056) (lf 14161117196) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1007691) (lf 134150351650836) (lf 1007691) (lf 1007691)) (lf 140204578824383)) (node (node (lf 303139) (lf 100066161770526) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 1062965524495695952) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 1062946280223637542) (lf 7047258181) (lf 7047258181)) (lf 3408201)))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 1138823) (lf 1138823)) (node (lf 126455045701766) (lf 16912449576) (lf 126455045701766) (lf 126455045701766)) (node (lf 15503777927) (lf 7010402333927667777544) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 107763280150566) (lf 15638257831) (lf 15638257831))) (node (node (lf 1812045835) (lf 1135014318682636312) (lf 1812045835) (lf 1812045835)) (node (lf 105564995944592) (lf 139653010145376) (lf 105564995944592) (lf 105564995944592)) (node (lf 8707854109071898132620) (lf 792723703766220812) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976937) (lf 12752126014) (lf 7449976937) (lf 7449976937))) (node (node (lf 9731956873) (lf 1144021520621748288) (lf 9731956873) (lf 9731956873)) (node (lf 100617327796375) (lf 9298167918430513791028) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632852) (lf 101164599672846) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13872496543863466033208) (lf 130855843250256) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 84122774184073) (lf 94568200896536) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523358271) (lf 1062972118612672548) (lf 8523358271) (lf 8523358271)) (node (lf 6510321741) (lf 855780697230000164) (lf 6510321741) (lf 6510321741)) (lf 3490065))) (node (node (node (lf 4630618117) (lf 3408241) (lf 4630618117) (lf 4630618117)) (node (lf 368683) (lf 112162266251316) (lf 368683) (lf 368683)) (node (lf 128107132035271) (lf 6789149491433807593480) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129425608) (lf 1062946280492073002) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9887797121270329483274) (lf 13691543628) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 3557187621) (lf 7084369466302363254814) (lf 3557187621) (lf 3557187621)) (node (lf 8781650092566125265038) (lf 93467883945996) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727597867123) (lf 15973351534) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422724115) (lf 7600743184681767469072) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136297) (lf 8265069196502723313736) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038938879508502) (lf 130851414065166) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1040507)) (node (node (lf 10551960965571011592206) (lf 819738698689347608) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341855) (lf 116010826203192) (lf 8523341855) (lf 8523341855)) (node (lf 1827023) (lf 101166076067876) (lf 1827023) (lf 1827023)) (lf 3522847))) (node (node (node (lf 1006706695) (lf 3187075) (lf 1006706695) (lf 1006706695)) (node (lf 7315234829) (lf 109964048269376) (lf 7315234829) (lf 7315234829)) (node (lf 15772262603) (lf 1098975075229401096) (lf 15772262603) (lf 15772262603)) (node (lf 8389501029) (lf 104465013653546) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 878296495940796446) (lf 1171471) (lf 1171471)) (node (lf 134702591025331) (lf 1116991671687872552) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510223437) (lf 7674701295563557027852) (lf 6510223437) (lf 6510223437)) (node (lf 139104933028021) (lf 8560226100085774745656) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117108257235077) (lf 139647641436176) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115288719513) (lf 1004380791624548364) (lf 106115288719513) (lf 106115288719513)) (node (lf 8120967257) (lf 97866467393556) (lf 8120967257) (lf 8120967257)) (lf 139105000128732)) (node (node (lf 12953313425) (lf 7600923333064909127704) (lf 12953313425) (lf 12953313425)) (node (lf 106115624272048) (lf 1098994319904112696) (lf 106115624272048) (lf 106115624272048)) (node (lf 1876131) (lf 130852890460196) (lf 1876131) (lf 1876131)) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 13087408144) (lf 40134926016521) (lf 40134926016521)) (node (lf 4228210727) (lf 116561923440716) (lf 4228210727) (lf 4228210727)) (node (lf 130306155323595) (lf 8707908112678497615880) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413930401964) (lf 1062947380406353970) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7600770206283894702214) (lf 819754099167117364) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34638307680295) (lf 7084369478396991160372) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085524113) (lf 8560027918612425900046) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523800631) (lf 130854635290686) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282175639) (lf 9297969740255699828752) (lf 12282175639) (lf 12282175639)) (node (lf 417819) (lf 1004396184921784334) (lf 417819) (lf 417819)) (node (lf 1827037) (lf 6789149506826970382372) (lf 1827037) (lf 1827037)) (lf 1148555359906676926)) (node (node (lf 1466531) (lf 113260301500446) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 15570108499) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 6789203551122010554406) (lf 7852564549) (lf 7852564549)) (lf 3539273)))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 105564659515436) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 8559955857719852957704) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 8707908129171172032550) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 1335336) (lf 11476770955) (lf 11476770955)) (node (lf 3691421747) (lf 810734797835272222) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465414) (lf 8560027917512914272268) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1657385143260479568) (lf 13154779204) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 114910844559503) (lf 1144024269602144328) (lf 114910844559503) (lf 114910844559503)) (node (lf 9076626847213796245654) (lf 9298077847537477845046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990909030104334484) (lf 104463134605326) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775554793) (lf 130857453863016) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 101715094462601) (lf 109961363914776) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592287) (lf 116010289250342) (lf 4362592287) (lf 4362592287)) (node (lf 8389369933) (lf 1062946280089419812) (lf 8389369933) (lf 8389369933)) (lf 3293461))) (node (node (node (lf 9463472261) (lf 3506545) (lf 9463472261) (lf 9463472261)) (node (lf 1053936882281627786) (lf 136351522422836) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912455598217) (lf 91268592222216) (lf 114912455598217) (lf 114912455598217)) (node (lf 136355080077512) (lf 7674647268860702900266) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 112709673787531) (lf 14228676692) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987412501) (lf 9371846796239801221150) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750412365) (lf 1044931879969292300) (lf 53331750412365) (lf 53331750412365)) (node (lf 66528305913909) (lf 7674701316454277955634) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013723795) (lf 9664004112) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023605) (lf 9150593983432754987092) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827015) (lf 9002749779680795328532) (lf 1827015) (lf 1827015)) (lf 17114816755)) (node (node (lf 86441664369572064459407374) (lf 1143997876691861528) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200551833759) (lf 122608701276228) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600517712) (lf 8707745998485074772004) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424553))) (node (node (node (lf 10134560903) (lf 3416479) (lf 10134560903) (lf 10134560903)) (node (lf 95119232770189) (lf 123158187999296) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634004080183119200394) (lf 7010591485112017682440) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68726792233005) (lf 8707800044979138199594) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2080497675) (lf 878301993499017246) (lf 2080497675) (lf 2080497675)) (node (lf 101716973625493) (lf 1144014369366392872) (lf 101716973625493) (lf 101716973625493)) (node (lf 53331750363153) (lf 107761535320076) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664461525) (lf 8707908139066776682552) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954846693886673028) (lf 9150296708473952649232) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136902151184565) (lf 1004393985764278284) (lf 136902151184565) (lf 136902151184565)) (node (lf 8120901657) (lf 104463537258516) (lf 8120901657) (lf 8120901657)) (lf 2089087)) (node (node (lf 15100747921) (lf 9150539907251877609496) (lf 15100747921) (lf 15100747921)) (node (lf 1630403) (lf 14161526846) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 7010528451209908797478) (lf 1892515) (lf 1892515)) (lf 3506497))) (node (node (node (lf 110511187370119) (lf 878307490117713936) (lf 110511187370119) (lf 110511187370119)) (node (lf 7449600043) (lf 139651667968076) (lf 7449600043) (lf 7449600043)) (node (lf 121510062301381) (lf 8781713103371979554824) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735119) (lf 855785096081817656) (lf 8523735119) (lf 8523735119))) (node (node (lf 927828394254614662) (lf 1116999922052169780) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 93696104730989123407757334) (lf 9150449850652492824628) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008921229322158224) (lf 7674611224670521081870) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130743) (lf 114362363281476) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282224791) (lf 8265006115321614434320) (lf 12282224791) (lf 12282224791)) (node (lf 1024065) (lf 1071979316391034894) (lf 1024065) (lf 1024065)) (node (lf 1810587) (lf 8781397866791225835556) (lf 1810587) (lf 1810587)) (lf 3318163)) (node (node (lf 88255274414894044026257412) (lf 138549069316126) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 15839420524) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 8707664934791293583398) (lf 16443580645) (lf 16443580645)) (lf 3359055))))) (node (node (node (node (node (lf 155659) (lf 3539279) (lf 155659) (lf 155659)) (node (lf 1026915284114751620) (lf 12885426216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5302198343) (lf 16376389748) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 101166210285606) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379382255801213173892) (lf 13087473688) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449600015) (lf 139651802185806) (lf 7449600015) (lf 7449600015)) (node (lf 130306960629957) (lf 6051171644292049518604) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773452495) (lf 1098979475960266808) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 44531361882121) (lf 1135014320695902262) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015777091751) (lf 9150503893848021368884) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990867) (lf 936845489046421518) (lf 1990867) (lf 1990867)) (node (lf 16577781943) (lf 129755526299716) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 7600977371862391160848) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389140525) (lf 1098994317488193556) (lf 8389140525) (lf 8389140525)) (node (lf 1728667) (lf 7010528450110397169700) (lf 1728667) (lf 1728667)) (lf 3178765))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 123156845821996) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135164195684672269221896) (lf 6789140484234552836104) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258153) (lf 129753513033766) (lf 7047258153) (lf 7047258153))) (node (node (lf 11476885643) (lf 13087703092) (lf 11476885643) (lf 11476885643)) (node (lf 8929043885775664726162) (lf 7379472335485979164702) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131405666967751) (lf 91268860657676) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852679219) (lf 1062977067220303976) (lf 7852679219) (lf 7852679219))) (node (node (lf 14026940557) (lf 1144037463741677664) (lf 14026940557) (lf 14026940557)) (node (lf 31339772813353) (lf 8265042170506912530496) (lf 31339772813353) (lf 31339772813353)) (node (lf 974937) (lf 8707908115977032499214) (lf 974937) (lf 974937)) (node (lf 136905708437688) (lf 134156391448686) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 828746454143238280) (lf 136349643374616) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523341879) (lf 1044957720505810986) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 8707664933691781955620) (lf 16980353237) (lf 16980353237)) (lf 3490073))) (node (node (node (lf 11074117765) (lf 3375481) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964965) (lf 112162400469046) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044945627757707400) (lf 828759097586679816) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726059) (lf 8707691958588081111082) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835717) (lf 16643981379) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864357) (lf 9372062969021915398174) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523123217) (lf 7010564465713276665868) (lf 44535523123217) (lf 44535523123217)) (node (lf 136905641320661) (lf 114361155321906) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10182836929063844724740) (lf 109960827043856) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524816023593) (lf 1004396184519131144) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023575) (lf 855780696156258324) (lf 2023575) (lf 2023575)) (lf 8389566573)) (node (node (lf 12819095703) (lf 7084360455804573614104) (lf 12819095703) (lf 12819095703)) (node (lf 139650796011678) (lf 1728688) (lf 139650796011678) (lf 139650796011678)) (node (lf 15101305041) (lf 8707908128071660404772) (lf 15101305041) (lf 15101305041)) (lf 3359031))) (node (node (node (lf 13355835527) (lf 3441023) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577741) (lf 113263120072776) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162573) (lf 7674701293364533772296) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 127554758180906) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 113809185431691) (lf 1135014319085289502) (lf 113809185431691) (lf 113809185431691)) (node (lf 1098979476296319140) (lf 1144037459110920232) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 114912858316945) (lf 8781695091172493295628) (lf 114912858316945) (lf 114912858316945)) (node (lf 9298276040563618382004) (lf 134152767569976) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 2080579607) (lf 927820693310341136) (lf 2080579607) (lf 2080579607)) (node (lf 9150449853405433594008) (lf 1062965519932293132) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 778315) (lf 9003074038853966594068) (lf 778315) (lf 778315)) (lf 115457101795695841518534718)) (node (node (lf 123158188507288) (lf 10603528222) (lf 123158188507288) (lf 123158188507288)) (node (lf 97926681115941660810297348) (lf 14966882372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 855780697364217894) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293509)))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 1204357) (lf 1204357)) (node (lf 3691323431) (lf 14227767336) (lf 3691323431) (lf 3691323431)) (node (lf 13490512007) (lf 8707493781512778776584) (lf 13490512007) (lf 13490512007)) (node (lf 16040927463) (lf 104464745218086) (lf 16040927463) (lf 16040927463))) (node (node (lf 900803498022609028) (lf 878307490654584856) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 106114751766673) (lf 139652204838996) (lf 106114751766673) (lf 106114751766673)) (node (lf 8707854109071898132676) (lf 8707502790911056789516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139654017663182) (lf 1062953977476120638) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 79724190736521) (lf 954870336271843392) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015642841255) (lf 8265096207105371308084) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 11812323342) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 127557308317776) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330573028832560988168) (lf 9298275985030361579536) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362592311) (lf 116010289233956) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956932425629850) (lf 93469494558756) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3375377))) (node (node (node (lf 4630585349) (lf 3342701) (lf 4630585349) (lf 4630585349)) (node (lf 10920940896786378440712) (lf 100067638165556) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 114912455614661) (lf 90169080578056) (lf 114912455614661) (lf 114912455614661)) (node (lf 66527500509225) (lf 855780697632653354) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 42334217707533) (lf 13087801408) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825639475) (lf 9150395795362336374814) (lf 3825639475) (lf 3825639475)) (node (lf 8781650092566125297862) (lf 7674611223571009454092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315699) (lf 1071986465498316908) (lf 16846315699) (lf 16846315699))) (node (node (lf 114910844559497) (lf 684626310882066448) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737953558553) (lf 9298276011418640646208) (lf 35737953558553) (lf 35737953558553)) (node (lf 974919) (lf 9003074035555431710734) (lf 974919) (lf 974919)) (lf 2056315)) (node (node (lf 10671579275) (lf 9150296712871999160344) (lf 10671579275) (lf 10671579275)) (node (lf 4228309023) (lf 14966669354) (lf 4228309023) (lf 4228309023)) (node (lf 1040479) (lf 8560118002699601379364) (lf 1040479) (lf 1040479)) (lf 3440927))) (node (node (node (lf 13221798021) (lf 3473785) (lf 13221798021) (lf 13221798021)) (node (lf 3020201997) (lf 136351656640566) (lf 3020201997) (lf 3020201997)) (node (lf 5302231115) (lf 1044931879700856840) (lf 5302231115) (lf 5302231115)) (node (lf 16846250155) (lf 8707718980185845383210) (lf 16846250155) (lf 16846250155))) (node (node (lf 918828891648401546) (lf 17046986878) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7852171285) (lf 900818886352863272) (lf 7852171285) (lf 7852171285)) (node (lf 53331750395977) (lf 8560117989505461846028) (lf 53331750395977) (lf 53331750395977)) (node (lf 134706483601589) (lf 8707718987882426777656) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117108257235091) (lf 123154966773776) (lf 117108257235091) (lf 117108257235091)) (node (lf 106115288719541) (lf 1044957718224109576) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120901717) (lf 6789203541226405904404) (lf 8120901717) (lf 8120901717)) (lf 139104664527069)) (node (node (lf 10671562897) (lf 7084369463003828371480) (lf 10671562897) (lf 10671562897)) (node (lf 12953575609) (lf 14966734898) (lf 12953575609) (lf 12953575609)) (node (lf 1925349) (lf 8781713118765142343716) (lf 1925349) (lf 1925349)) (lf 3211577))) (node (node (node (lf 1122313) (lf 734170311808974864) (lf 1122313) (lf 1122313)) (node (lf 1062946280693907596) (lf 138551887888456) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344827939109294114947084) (lf 107761266884616) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930598604) (lf 134151828045866) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 113810124955787) (lf 107215269134376) (lf 113810124955787) (lf 113810124955787)) (node (lf 1499191) (lf 9297978762848117375020) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 130851279847436) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 8707908142365311565886) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 7600833256674315042832) (lf 10268893331) (lf 10268893331)) (node (lf 516147) (lf 950349690858405902) (lf 516147) (lf 516147)) (node (lf 614427) (lf 6272640672762163413028) (lf 614427) (lf 614427)) (lf 140204310388927)) (node (node (lf 1351843) (lf 105563719991326) (lf 1351843) (lf 1351843)) (node (lf 125908377215173) (lf 14161674320) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 1071953479478394918) (lf 7047258149) (lf 7047258149)) (lf 3424585)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 17046683688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486430125394151096454) (lf 8707502788712033533960) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577847527) (lf 8560226090190170095654) (lf 16577847527) (lf 16577847527))) (node (node (lf 2885787659) (lf 1144021517937393688) (lf 2885787659) (lf 2885787659)) (node (lf 12886352016) (lf 138555109113976) (lf 12886352016) (lf 12886352016)) (node (lf 8707854107422429315212) (lf 6567779557548658819084) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976913) (lf 936856486444400708) (lf 7449976913) (lf 7449976913))) (node (node (lf 97316511015049) (lf 918844288233209928) (lf 97316511015049) (lf 97316511015049)) (node (lf 7010591510958326464662) (lf 9298276004821570879540) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206597) (lf 7674701296663068655630) (lf 134705007206597) (lf 134705007206597)) (node (lf 113643491687329514818043960) (lf 134154378182736) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 101715094462613) (lf 98966247473176) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362592311) (lf 1071979317867429924) (lf 4362592311) (lf 4362592311)) (node (lf 8389402717) (lf 882802294994272292) (lf 8389402717) (lf 8389402717)) (lf 3522833))) (node (node (node (lf 2483200005) (lf 3441009) (lf 2483200005) (lf 2483200005)) (node (lf 94569476931722) (lf 113261777895476) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912455614601) (lf 8560036922513145774088) (lf 114912455614601) (lf 114912455614601)) (node (lf 136355080093924) (lf 11812552746) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9887797121270128132100) (lf 13691805772) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3557187605) (lf 9150404802561591132190) (lf 3557187605) (lf 3557187605)) (node (lf 8781650092016033906830) (lf 828759097855115276) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867109) (lf 16376004724) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10134659219) (lf 9150269686876188377104) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 9298276015816687157320) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728711) (lf 134149948997646) (lf 1728711) (lf 1728711)) (lf 17114833147)) (node (node (lf 10551960982613777399830) (lf 864774695634141208) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115691372703) (lf 116011228856382) (lf 106115691372703) (lf 106115691372703)) (node (lf 2089183) (lf 8707718976887310499876) (lf 2089183) (lf 2089183)) (lf 3227941))) (node (node (node (lf 2617319431) (lf 3219847) (lf 2617319431) (lf 2617319431)) (node (lf 97318390292645) (lf 112163071557696) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 11812274184) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 7674728333653995716650) (lf 8389501005) (lf 8389501005))) (node (node (lf 2080514063) (lf 810737553727979550) (lf 2080514063) (lf 2080514063)) (node (lf 99517816152213) (lf 864791188308672552) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750395921) (lf 8707718963693170966540) (lf 53331750395921) (lf 53331750395921)) (node (lf 136905641205973) (lf 8707800052675719594040) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117110136316053) (lf 711647908646338576) (lf 117110136316053) (lf 117110136316053)) (node (lf 136902151184567) (lf 950340894631034892) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288921) (lf 9002839851673342902292) (lf 6510288921) (lf 6510288921)) (lf 139105000063196)) (node (node (lf 15100797073) (lf 9150449835259330035736) (lf 15100797073) (lf 15100797073)) (node (lf 565315) (lf 14161477688) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 134151425392676) (lf 1925351) (lf 1925351)) (lf 3375425))) (node (node (node (lf 40134926082057) (lf 878288798419763216) (lf 40134926082057) (lf 40134926082057)) (node (lf 2886000655) (lf 123158993305676) (lf 2886000655) (lf 2886000655)) (node (lf 114912724082829) (lf 8781695088973470040072) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298226494919463764140) (lf 1071954579661111346) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 927820697673220230) (lf 927840490224205876) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 93694038668630720082395158) (lf 8264961099116549947444) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1008921229322191048) (lf 8707601871202370748430) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130803) (lf 134153170223166) (lf 16712130803) (lf 16712130803))) (node (node (lf 10671546515) (lf 7084369458605781860368) (lf 10671546515) (lf 10671546515)) (node (lf 1007659) (lf 950357387439915022) (lf 1007659) (lf 1007659)) (node (lf 1810643) (lf 7674593222366639472676) (lf 1810643) (lf 1810643)) (lf 1148553160883421374)) (node (node (lf 1351717) (lf 116558836432926) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 15570985064) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 7010564480006927826982) (lf 7852564517) (lf 7852564517)) (lf 3375437)))) (node (node (node (node (lf 1335435) (lf 3408225) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 109962706092076) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 81372987424776) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 8781695105466144456742) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 1597480) (lf 13624254603) (lf 13624254603)) (node (lf 100617462112403) (lf 900806791724859422) (lf 100617462112403) (lf 100617462112403)) (node (lf 100948774286038799349235726) (lf 8707601870102859120652) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 202317522370664) (lf 1044949474571255888) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 9731940489) (lf 1144026468625399884) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 9150512902146787754038) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364884) (lf 8707745986390446866446) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775554745) (lf 134155988795496) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10268876937) (lf 112160387203096) (lf 10268876937) (lf 10268876937)) (node (lf 8523358271) (lf 1062965521677123622) (lf 8523358271) (lf 8523358271)) (node (lf 15101305045) (lf 1071953479344177188) (lf 15101305045) (lf 15101305045)) (lf 3375385))) (node (node (node (lf 10000343173) (lf 3539313) (lf 10000343173) (lf 10000343173)) (node (lf 128654337392778) (lf 138550545711156) (lf 128654337392778) (lf 128654337392778)) (node (lf 128106595131529) (lf 7231889363602151653384) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 8560090984400371990570) (lf 7315742763) (lf 7315742763))) (node (node (lf 112711552835723) (lf 15033720928) (lf 112711552835723) (lf 112711552835723)) (node (lf 3825639461) (lf 9150512888952648220702) (lf 3825639461) (lf 3825639461)) (node (lf 5436465229) (lf 1062946278478807052) (lf 5436465229) (lf 5436465229)) (node (lf 68727329169461) (lf 8560145031993947045938) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013756563) (lf 94567664025616) (lf 12013756563) (lf 12013756563)) (node (lf 31339638497305) (lf 9298167936022699835476) (lf 31339638497305) (lf 31339638497305)) (node (lf 2023647) (lf 90169885884436) (lf 2023647) (lf 2023647)) (lf 17114816747)) (node (node (lf 10671579287) (lf 7379472332187444281368) (lf 10671579287) (lf 10671579287)) (node (lf 105565935550622) (lf 116012436815952) (lf 105565935550622) (lf 105565935550622)) (node (lf 12986944728738600517712) (lf 8560226089090658467876) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522857))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 130303739125925) (lf 136352327729216) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 7674674271766769500168) (lf 1679437) (lf 1679437)) (node (lf 110016824868412175078228012) (lf 8781587021274110623786) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 2080497671) (lf 878307491057238046) (lf 2080497671) (lf 2080497671)) (node (lf 134702591025317) (lf 1116998268757737512) (lf 134702591025317) (lf 134702591025317)) (node (lf 5436416017) (lf 8560226075896518934540) (lf 5436416017) (lf 5436416017)) (node (lf 139104664461493) (lf 127555697705016) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 954862087250813074) (lf 9371657637358869921808) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 136901614280857) (lf 116010289037324) (lf 136901614280857) (lf 136901614280857)) (node (lf 761939) (lf 8707800032884510294036) (lf 761939) (lf 761939)) (lf 14093884496544902529118)) (node (node (lf 15101075609) (lf 9298113859841822457880) (lf 15101075609) (lf 15101075609)) (node (lf 1663171) (lf 14966833214) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 8560054953404329705510) (lf 1990891) (lf 1990891)) (lf 3522881))) (node (node (node (lf 110510650499205) (lf 918841536031588368) (lf 110510650499205) (lf 110510650499205)) (node (lf 7449436175) (lf 116562057658446) (lf 7449436175) (lf 7449436175)) (node (lf 130306155323589) (lf 9003074032256896827400) (lf 130306155323589) (lf 130306155323589)) (node (lf 1040495) (lf 936849889374634040) (lf 1040495) (lf 1040495))) (node (node (lf 1187857) (lf 1144013272338382900) (lf 1187857) (lf 1187857)) (node (lf 105015777091763) (lf 9298023803242437673012) (lf 105015777091763) (lf 105015777091763)) (node (lf 1008921229187940496) (lf 8560054940210190172174) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17114783987) (lf 8707908145663846449220) (lf 17114783987) (lf 17114783987))) (node (node (lf 12282159239) (lf 7527172381168909221904) (lf 12282159239) (lf 12282159239)) (node (lf 434221) (lf 14966439950) (lf 434221) (lf 434221)) (node (lf 2056415) (lf 91270471270436) (lf 2056415) (lf 2056415)) (lf 3350935)) (node (node (lf 99517413499013) (lf 139648580960286) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 15839518828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 97867675353126) (lf 15638241477) (lf 15638241477)) (lf 3408207))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 13422362664) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217785703672605851654) (lf 792710509358055432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 8560145025396877279270) (lf 16443547845) (lf 16443547845))) (node (node (lf 900799099506311300) (lf 878288798956634136) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1360147564766511142) (lf 123159530176596) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 121509793800333) (lf 792711609138135052) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144045712696983758) (lf 12349472824) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1225023080250851340) (lf 1144021519950659638) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 105015777091735) (lf 8265069185507607035956) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728659) (lf 1044931880103510030) (lf 1728659) (lf 1728659)) (node (lf 9372063017957968363702) (lf 130855037943876) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10330428896601853558792) (lf 8265060158517142978576) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8389042221) (lf 14161182740) (lf 8389042221) (lf 8389042221)) (node (lf 2056395) (lf 7674611236765148987428) (lf 2056395) (lf 2056395)) (lf 3244301))) (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 57728185999397) (lf 136350985551916) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527523827993837576) (lf 8560027915313891016712) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 8121032777) (lf 130853024677926) (lf 8121032777) (lf 8121032777))) (node (node (lf 13624500363) (lf 12215148598) (lf 13624500363) (lf 13624500363)) (node (lf 1089970077883973778) (lf 9371720695450234617886) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 131405666967695) (lf 792727002301153292) (lf 131405666967695) (lf 131405666967695)) (node (lf 16846332147) (lf 1071984266475061352) (lf 16846332147) (lf 16846332147))) (node (node (lf 114910844559501) (lf 1144052856904466556) (lf 114910844559501) (lf 114910844559501)) (node (lf 31339772813337) (lf 8265096213702441074752) (lf 31339772813337) (lf 31339772813337)) (node (lf 729111) (lf 9003056021156922195982) (lf 729111) (lf 729111)) (lf 1121531563521933496)) (node (node (lf 1269787) (lf 138548666662936) (lf 1269787) (lf 1269787)) (node (lf 516127) (lf 1062972119015325738) (lf 516127) (lf 516127)) (node (lf 16980353229) (lf 9002812838871671652388) (lf 16980353229) (lf 16980353229)) (lf 3522841))) (node (node (node (lf 13221601413) (lf 3408249) (lf 13221601413) (lf 13221601413)) (node (lf 3020251149) (lf 113261912113206) (lf 3020251149) (lf 3020251149)) (node (lf 1044949476249747592) (lf 855780695350951944) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16846282987) (lf 101166478721066) (lf 16846282987) (lf 16846282987))) (node (node (lf 774698310208405636) (lf 16644595832) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325255864341) (lf 1116987273641295912) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223439) (lf 8707664920497642422284) (lf 6510223439) (lf 6510223439)) (node (lf 136905641320629) (lf 127555295051826) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10182981059645083369476) (lf 112159850332176) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023577) (lf 116010289004552) (lf 66524816023577) (lf 66524816023577)) (node (lf 1108007568218308758) (lf 1062946279015677972) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 8389566557)) (node (node (lf 12819095695) (lf 9150395792063801491480) (lf 12819095695) (lf 12819095695)) (node (lf 1581121) (lf 1826992) (lf 1581121) (lf 1581121)) (node (lf 123709958095056) (lf 8781695104366632828964) (lf 123709958095056) (lf 123709958095056)) (lf 3424567))) (node (node (node (lf 11208417415) (lf 3473791) (lf 11208417415) (lf 11208417415)) (node (lf 130303739076749) (lf 116561655005256) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 104462731952136) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 9003074050948594499626) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 87420906365063) (lf 1144021518340046878) (lf 87420906365063) (lf 87420906365063)) (node (lf 1098979476296319124) (lf 1135043453861691432) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709085573321) (lf 127552744914956) (lf 123709085573321) (lf 123709085573321)) (node (lf 9150688575524852891828) (lf 107764890763326) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 3691192343) (lf 1116971880478474256) (lf 3691192343) (lf 3691192343)) (node (lf 1116994424628740248) (lf 1062972117002059788) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 680011) (lf 129752305074196) (lf 680011) (lf 680011)) (lf 140204578889967)) (node (node (lf 123158188507280) (lf 94568603549726) (lf 123158188507280) (lf 123158188507280)) (node (lf 117111747322053) (lf 1044949469739245648) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 936845490657034278) (lf 1876069) (lf 1876069)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 100066766635142) (lf 15033172008) (lf 100066766635142) (lf 100066766635142)) (node (lf 15503843527) (lf 76974940848136) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 8560172046994641551398) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 900827138058944536) (lf 1138699) (lf 1138699)) (node (lf 12886352044) (lf 136354475212896) (lf 12886352044) (lf 12886352044)) (node (lf 8117504253868195217548) (lf 792714907673067532) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654017630414) (lf 1071961176730878014) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 9731956877) (lf 1008913531800387648) (lf 9731956877) (lf 9731956877)) (node (lf 105015642841239) (lf 9150539922645040398388) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632900) (lf 97866064740366) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13872496543863466164312) (lf 9003074071839315427408) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10330573028832560971784) (lf 86871619387416) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 532543) (lf 1004403882979688484) (lf 532543) (lf 532543)) (node (lf 1810525) (lf 801737501701455908) (lf 1810525) (lf 1810525)) (lf 3440913))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 10920940896786378424328) (lf 105565196386356) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 128106595147973) (lf 6272640657369000624136) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 936845490925469738) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9887652990688889487364) (lf 13423108168) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 31339638579237) (lf 9297969747952281223198) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191291231262545068174) (lf 8560054939110678544396) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224480056519836713138) (lf 1099008063262589036) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14027202705) (lf 6641512492847125954576) (lf 14027202705) (lf 14027202705)) (node (lf 66524816023607) (lf 7600977402648716738632) (lf 66524816023607) (lf 66524816023607)) (node (lf 581655) (lf 129751902421006) (lf 581655) (lf 581655)) (lf 8523849851)) (node (node (lf 86871821664394) (lf 9371657641756916432920) (lf 86871821664394) (lf 86871821664394)) (node (lf 8523341879) (lf 116010423550002) (lf 8523341879) (lf 8523341879)) (node (lf 778271) (lf 8707691955289546227748) (lf 778271) (lf 778271)) (lf 3473695))) (node (node (node (lf 7231862348606289805445) (lf 3506553) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7315234853) (lf 138550679928886) (lf 7315234853) (lf 7315234853)) (node (lf 7181279307) (lf 1062946278210371592) (lf 7181279307) (lf 7181279307)) (node (lf 15772246187) (lf 8781505956480817807402) (lf 15772246187) (lf 15772246187))) (node (node (lf 918828891447050372) (lf 17047249022) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987297813) (lf 918833285130780712) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 8707691942095406694412) (lf 5436448841) (lf 5436448841)) (node (lf 139104933028069) (lf 104465953177656) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 117110136283283) (lf 136349106503696) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107974297) (lf 14161084424) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973385241) (lf 7010564470111323176980) (lf 5973385241) (lf 5973385241)) (lf 1139548161054703836)) (node (node (lf 12953313433) (lf 9150404799263056248856) (lf 12953313433) (lf 12953313433)) (node (lf 12953575601) (lf 1044957721445335096) (lf 12953575601) (lf 12953575601)) (node (lf 1990885) (lf 9003074047650059616292) (lf 1990885) (lf 1990885)) (lf 3195197))) (node (node (node (lf 22541666230281) (lf 878285499884830736) (lf 22541666230281) (lf 22541666230281)) (node (lf 1062944631225090188) (lf 139651399532616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114897932) (lf 8560226073697495678984) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1135037413930598572) (lf 855781797546934322) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 113810124955783) (lf 123158389325864) (lf 113810124955783) (lf 113810124955783)) (node (lf 31339772796967) (lf 9150485875051465343020) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912724066449) (lf 134149814779916) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523817079) (lf 127556100358206) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671562903) (lf 6715425569931664982032) (lf 10671562903) (lf 10671562903)) (node (lf 516139) (lf 1004392886386851854) (lf 516139) (lf 516139)) (node (lf 1007643) (lf 792724804888477732) (lf 1007643) (lf 1007643)) (lf 1148555360443678942)) (node (node (lf 1368227) (lf 109961766567966) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 14966980688) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 1098975077242667046) (lf 7315693637) (lf 7315693637)) (lf 3457353)))) (node (node (node (node (lf 1335431) (lf 3473755) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 98967589650476) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646665) (lf 78074452492296) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 8781587019075087368230) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 13087522846) (lf 9597722763) (lf 9597722763)) (node (lf 105564995944592) (lf 139654620758136) (lf 105564995944592) (lf 105564995944592)) (node (lf 8707854109071898083468) (lf 6789140486433576091660) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449944145) (lf 1044942877501489220) (lf 7449944145) (lf 7449944145))) (node (node (lf 11879456911) (lf 954873085252239432) (lf 11879456911) (lf 11879456911)) (node (lf 9076653869361651925158) (lf 9372062981116543303732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 8781505941087655018510) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872496543862660726840) (lf 9003074085033454960744) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10268893321) (lf 100065759117336) (lf 10268893321) (lf 10268893321)) (node (lf 35738356211743) (lf 14161313828) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241820749) (lf 936845490522816548) (lf 6241820749) (lf 6241820749)) (lf 3227925))) (node (node (node (lf 4630683653) (lf 3457393) (lf 4630683653) (lf 4630683653)) (node (lf 128654404575394) (lf 116560312827956) (lf 128654404575394) (lf 128654404575394)) (node (lf 128106595147913) (lf 8707610875103090622472) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108541542600) (lf 6789203553321033809962) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9887797121270329483268) (lf 13826023502) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 7852171315) (lf 9371765731446508404766) (lf 7852171315) (lf 7852171315)) (node (lf 1712209) (lf 882802293383659532) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 9002839868166017318962) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10403094675) (lf 9371630615761105649680) (lf 10403094675) (lf 10403094675)) (node (lf 35737953542185) (lf 8265069198701746569292) (lf 35737953542185) (lf 35737953542185)) (node (lf 2023635) (lf 6567779561946705330196) (lf 2023635) (lf 2023635)) (lf 16980599027)) (node (node (lf 10551960982613777399822) (lf 900803493189976088) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200686117047) (lf 122608298623038) (lf 140200686117047) (lf 140200686117047)) (node (lf 1826975) (lf 104464611000356) (lf 1826975) (lf 1826975)) (lf 3309861))) (node (node (node (lf 4764803079) (lf 3375485) (lf 4764803079) (lf 4764803079)) (node (lf 97318390292621) (lf 113262583201856) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772278987) (lf 8560090965708674318344) (lf 15772278987) (lf 15772278987)) (node (lf 8389500973) (lf 107763548586026) (lf 8389500973) (lf 8389500973))) (node (node (lf 43432789811215) (lf 878300893987373086) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702322573477) (lf 900819985864507432) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436448785) (lf 104463000387596) (lf 5436448785) (lf 5436448785)) (node (lf 136905641205941) (lf 8781587028970692018232) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 117110136283269) (lf 6641539514444890226704) (lf 117110136283269) (lf 117110136283269)) (node (lf 136901614297241) (lf 1004392886252634124) (lf 136901614297241) (lf 136901614297241)) (node (lf 8120901705) (lf 101165002326036) (lf 8120901705) (lf 8120901705)) (lf 1139548161054703836)) (node (node (lf 15101075615) (lf 9150485864056349065240) (lf 15101075615) (lf 15101075615)) (node (lf 614467) (lf 14966784056) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 792727004045983782) (lf 1990887) (lf 1990887)) (lf 3440961))) (node (node (node (lf 79791760605864921497911300) (lf 810737552788455440) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449436199) (lf 136353133035596) (lf 7449436199) (lf 7449436199)) (node (lf 130305886871749) (lf 9003056017858387312648) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413527748780) (lf 1098976177425383474) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 927828394321764490) (lf 1008905283517022260) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 93696104730989123407855654) (lf 9150404814656219037748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 941365585509941392) (lf 90169483231246) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114800375) (lf 8560226106682844512324) (lf 17114800375) (lf 17114800375))) (node (node (lf 12282159251) (lf 9371765723749927010320) (lf 12282159251) (lf 12282159251)) (node (lf 532533) (lf 1004403881503293454) (lf 532533) (lf 532533)) (node (lf 1810635) (lf 8560036937906308562980) (lf 1810635) (lf 1810635)) (lf 9408965512754617893054)) (node (node (lf 29140078370853) (lf 123155906297886) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377182341) (lf 15571083368) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778560549) (lf 7674647266661679644710) (lf 6778560549) (lf 6778560549)) (lf 3391821)))) (node (node (node (node (lf 1597579) (lf 3440993) (lf 1597579) (lf 1597579)) (node (lf 31338833174537) (lf 112161729380396) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 6125057697579801018376) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 9003056034351061729318) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403045515) (lf 11544059948) (lf 10403045515) (lf 10403045515)) (node (lf 133602945179827) (lf 927828389891735582) (lf 133602945179827) (lf 133602945179827)) (node (lf 100949364644900102929465358) (lf 90169349013516) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 202317522370640) (lf 1062963873080770640) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 97316510998665) (lf 1008919579315667022) (lf 97316510998665) (lf 97316510998665)) (node (lf 9076653868811560468630) (lf 9150593966940080570422) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098995421161226388) (lf 8560226076996030562318) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775456441) (lf 9003083094431732973676) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416393365) (lf 113259898847256) (lf 12416393365) (lf 12416393365)) (node (lf 69823350956063) (lf 1071979318001647654) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101305037) (lf 11812503588) (lf 15101305037) (lf 15101305037)) (lf 3408153))) (node (node (node (lf 11074084997) (lf 3277173) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 139650057355316) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 8560054936911655288840) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 8707664936990316838954) (lf 16040960235) (lf 16040960235))) (node (node (lf 95117487743109) (lf 15033983072) (lf 95117487743109) (lf 95117487743109)) (node (lf 3825639445) (lf 9371873817837565493278) (lf 3825639445) (lf 3825639445)) (node (lf 44535523155985) (lf 1071953477733564428) (lf 44535523155985) (lf 44535523155985)) (node (lf 112434676543674628493180980) (lf 8707718984583891894322) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 7748434236364146507923) (lf 98965710602256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279119913) (lf 9298276022413756923988) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826967) (lf 8560036929110215540756) (lf 1826967) (lf 1826967)) (lf 1144052860663513322)) (node (node (lf 10671579279) (lf 7822194189957278826520) (lf 10671579279) (lf 10671579279)) (node (lf 139650863194294) (lf 127557510234216) (lf 139650863194294) (lf 139650863194294)) (node (lf 1585320401457348696) (lf 8707800041680603316260) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359023))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125901) (lf 138551351017536) (lf 130303739125901) (lf 130303739125901)) (node (lf 42336231399437) (lf 8560117987306438590472) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639757) (lf 114360618450986) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5301854223) (lf 900827138461597726) (lf 5301854223) (lf 5301854223)) (node (lf 134702591025301) (lf 1117002666804314152) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510223377) (lf 8781587004781436207116) (lf 6510223377) (lf 6510223377)) (node (lf 139104664330421) (lf 9003074058645175894072) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087049461892) (lf 810727101253877776) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136902151184537) (lf 950357387305697292) (lf 136902151184537) (lf 136902151184537)) (node (lf 761931) (lf 114359142055956) (lf 761931) (lf 761931)) (lf 14093884496544902398014)) (node (node (lf 15101075601) (lf 9150593950447406153752) (lf 15101075601) (lf 15101075601)) (node (lf 1613893) (lf 1062965523690389572) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 93469628776486) (lf 1925315) (lf 1925315)) (lf 3547567))) (node (node (node (lf 110511187370117) (lf 1008913528579162128) (lf 110511187370117) (lf 110511187370117)) (node (lf 4228177935) (lf 123159127523406) (lf 4228177935) (lf 4228177935)) (node (lf 114912724033677) (lf 129751499767816) (lf 114912724033677) (lf 114912724033677)) (node (lf 909391) (lf 1044936280431722552) (lf 909391) (lf 909391))) (node (node (lf 9346855575561) (lf 878307492667850806) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957927) (lf 9150485879449511854132) (lf 101717107957927) (lf 101717107957927)) (node (lf 696403) (lf 8781415869095107444750) (lf 696403) (lf 696403)) (node (lf 16577880247) (lf 9003056050843736145988) (lf 16577880247) (lf 16577880247))) (node (node (lf 6715326495144419672198) (lf 7600959357463881646096) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1024053) (lf 116010289102868) (lf 1024053) (lf 1024053)) (node (lf 1826971) (lf 792727003911766052) (lf 1826971) (lf 1826971)) (lf 3514795)) (node (node (lf 125906229502117) (lf 11543085096) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 15973638254) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 7674674288259443916838) (lf 15638241445) (lf 15638241445)) (lf 3440975))))))
set_option maxRecDepth 524288 in
private def p39664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9284ac7370ea5424e2968428a1231cbc81b50898b5a1bcc844508f8bfe080a83bc72f20ee3cca846c55109b616f2828c5a50a39208e3ea87db10c220943d4882320a206d2845c67d0d413f8e2808fe2a06b40d40b28827036a1ece3ef87b2a1130ebc3af50878b161d4a842c2cb1b51420e3d682f92103212c3e3507f831641f640f87a190961e8283dc6551e4541e637c86f50bc941de7a49036a0eb1f543ed8861104a1ea441181b50ac616fa808d01110bd41162d481a90b7a206c4308165074e4112823d0470f5141ce2aa85a903523d3c0da50718e7a1cec2f2506f8a0a1cec357451f8a02147a836c0eb095d41ae28085a30a3941a6280851ca0cf0f9c28c506589ca1144247506382d640ba830c5f90cdd417e2808518a0bb20944114ff18c7e3fc282dc13905413d3e7a7818a811b0594817408b8116002404650598b421d4a82bc60d20ab17e431b50538b5e03540dc50518a4e16fa827c3510779413636386d70bc9412e2d783a70369412619382f8a04b16b4812504790c2206a822c7a9036940962df881b10c21ea442f902490130ce440450298a9e13fc81447cb8fbe1f2a821c823104a1f6a404c4ff0a9e05940a1818b0f3a1e7c430885b0f5220240da85630a25410640d903f90c2217a81ec5ad0de60e643af503b90363cd281cc18d057e062281bc5ad0de60ec43af50358aaa16fa819c67d0ec140c6204844690b3216c42c502f8b5e0e440d481b4a05b10ac3f5c80910b61faa815c4ff0a92144c7b58f34a053144c0c590279012216c3cf5025836a14c43af50238c1a1dba7b2cf6510b1408606b8108a03f140436a8f6d0bc9407636186cf0bc91ec641287b0a0371bec39250198a8a1c9280bc713202b208c412884ea0271ea4808c8610fa9403e0b98703063140362da86f70ee1402e37b90098db21c920fcc03903f1401e2d183e70a35401622c8f5aa007026c33b461d8c3a186c2a350018c961a227f0c7030ee108560f7861d04293f260f78fc90616151c30e8fe09f9307bc10883630df23f227ffc5dd0bc204f41534ffd8bc2175402e82129ff7213c7fcc8250f493fde04d80c69feb17e431a4ff38bf618d27f8c5f90ce13fbe08880c68477191404d825f04751f4630c868881a302942c640cd819a002c06847b58fa21ed27f6c645046d0b660f982d89fd7181c3714fe98c7e09ba7f3c6131f713f96306868885b304e416c8f9c9fc7167428e4fe180d2084a7efc0a104713f7600480f09fb707cc16986a905491f9640c87e4891711e4245858c9fb304e47ebc04302b1197612b809b046918f631e865c9fab0f2c14a4fd3881a00927e8c3d50a1a0f927e7c5fb0c6d3f36025851702bd3f2e7bd8636842b01a410a4fc98c3a151a7b7c04b1edd3f1e31f866e9f8b169c3a94fc38bba1a22421c6050cdd1f4642187d09f83072407848418c9a1632200c3d9091210023cbc79710861e1a3d3c48508ee16323c0c18d0ef71e043d347598b0e124a35fc6bf028e1dec42047518ea215e43ac4fbf87b210027dec60d0c6d3eee3068634907f1f8c417883e9f73018c1094f9b841e084400985d5047920b60f68f9a8efb1df44164fb783da01343058206882b0f6c03284ab0c2e10527dac66d1f671904321858c9f6318fc3444faf83da18243548209001a0a9224bc1ed1f5e08142e585cd092d3ebe004800b0426175411c4fad8c8a08e27d5c3d9009a182c1fe479b87b2013430583fe8ef71dec3cd4fa98c8a19c224bc213002608e2248c4970aee12427d3c45509253e963c387e190861f827d1c1ed009a182c1024fa190861ed27cfc64f014e08ea7cec6a9054d3e6e30486a9054e003410446778c9608e2339c6730b9a19da7ccc78d1f2f21843d440f98c061d3a07bc0f7002603e24c2c6a905ae1b9a4bfc97f09ba133c4c2497f9f2e261425e897e9f2f135c2658b2e93670d1419783471365263619983491399262e4b8898b0d7a26327c9cf931e393e5626786271e112bbe4b889c700e22bfa4c2c985098625f2563cac70c562bba7c9cf230d263c927c8c09f014616327c7c0a10c8a08f27c6c63f0d213e2e37787171f130f247c3c84910961f5a7c2c84d0c7720e43f746398c76172c31c4f838b623e0628085469eff16c42718451095d3d762d98f5c9efb026c12b80c69ef710bc2a34f798c961a2a5ddcbbb1772151a7bbc6ab03e60c441544f758c9a08e27b9cf6d0d0d3dc67a281cb035a00927b7c3d90a2e181c2004f6d8c92191c2c64f6b903a3da642d88089ecf06b40544f6590b62072401c5b50a8e1da42c6477f8efe200a7b1c1dd13d93d862d884e71eb615dc2e3452b8a6214ac3af4f5f8b66102422884e1095d3d7620484b29eb710242d884e7095d3d662d884ed0b3e171a7abc45109193d5635682a69ea730c4622822118991a3e325823c8d1b1a3c2ea868c9ea306347a7c7a910c21e727a6c5af03521ccc0db8f4b8ebe3d263d8882510d13d1e052823a9e8b05d40d581ca9e8717ec319465f8cbe3d0633285e49e7f0de45124f3d8cc2199c2f24f3b86460e3479cc29b05f13cde2ad83350e253cd62d485490b2216fa58ccf371e6a2c641938afa9e6f27544e78323138d3cd619c832d15ed3cce0b581b49e6316a426f85550b853cbe2aa85ba9e5b026404e858c9e5704e41524f2983d607e2793c0430191) (q (ReplayFast.packedGroup 6 0x128a250c5ab0941126e2d5849a893f16ac24f47bd8fbe1ef23bcc8250ef11e4e41287928fe320943f847cf90aa1f3a3fcc8390ff11e4641c87908a67212c29947bb90961eea3fbc84b10911fa642d87e88fcf216c3fb47bf90c21efa3e9c7d30fcd101e40c84068f0720643c14799905e1e623c5c8530f15172641485c88ae3205c2b847e9902a15c2299c8110a651de64098532880f1fa420340078ef2001a8d0c6ef233f1ccc86cc1a921b116ee2d485baa33b05ac0dac5af0369466e2aa85bd8b5216f28ccc01b054d465e16986a902760c0415250678b46419a3b1c5ad0ec53cde3788f36a04716d4811505b83e6416a7efc1f11fbd3ee60f78fb8a00707c48014f8f83e23e3a4c2c60913093e760f98f9c905b0b5c4164faf85ae3eba8cac6191ef13dd60f88f749eab07cc7aa468f83e21a3a104c1ed0411081e0f6820687f30f641fc43ff87b20ffa357c5050d5d3d1e0f88f46827f141c09f420383da080a102c1ed040908060f68200842f07bc10b423583e208d22e3c5b10b8d084e0f78212842307bc108420f83de083a290c5010a41146e280851a88b70f7422d43fb87b20fea1fec3d907f912be2d984ae847b07c411e423783e208da11cc1f1047112c62d984b0895b16cc25644b38b6612ca25ac5b309691dde2da87768edf16d43b747738b6a1dca153c1f3054d0aa60f982a8854b07cc15242a183e60a82151c1f305453cae0f98f2a8ee316d43b847758b6a1dd28c9c7352019432e1db90caa0df1bf4837423b83e208ea7f3c1ef1fcd3e7e0f88f9e892f095424b4f458b6e3d120e5c5b7039546462058546a31f0f84212518d89a6462e32a8f10a31306cc2b6849ca30f10242748446a30b059c797c5550b52063483e8f2ea30715548bf8f34a3031144249517f8f02209a839c16520e545f685f8712a2f700ec04151798256022a8bbc5fb0dc245d62eb863485f7059c17d50238e02408a8b9c7351fc1449e0a191268a3318b428c51718b6610242a3516f87be110a8b6c4370a8d45ae22580ab092545a62868bc2a2cf188439451118d421fb688887ec901b203442e51618bfe18da3f7c17303491e963f584228a33140403a855b06924584298852d031a1e8c3d28839104a1fbc42784270e320f7c3588518a247156c1a480750c5a448a8b2c449088617ec30886348f5321843d490a88b7f16a42df516386661bc438951618a02156c1a4862d22c21c5c297884d109e20e441287ef0f4a109c0c383df0282146a8b0c55b069201d4316818d1ff61c5a8afc4510b3e138c246515d8b5e05940da515b89b21a82847c1ed211d45663698724a24b18a48925157a0220f228aac14120d1454e2939124a2a31ce439b85e4a29f1394246514d8c521bbc38b514b90961fb28a4c8250f4a061a4b5c07512d5448e891818ca28f0e541e451458e2e211442fc8610b5a217c3af5143a02a1c5a8a0c86110be422289fc81b227b218442f913b8e6644da89cc6fb0da60d443925137875240ce2d69032a1131ccc8445025a04a44d629385251e9544ce37d83570e5144c61ae872aa1af16b439986ef0e2e435c422506d8b6e1024274906ca25f0ccc896c6f10e2d3f862db83bb1fc111b6055846ca1ab1ccc2d690d4a2570304012451189fe1442894c51920ce0fb433851278d7640a2864c5af219144962d783c90faa1f5c430884b0f5221240da91238a621c5a890c6791eb91f1e3d6884b0f8e438288fc63f217544763148eaaa23718ac755511987c23c0288bc405085144563fd878ca2271a8c4249111909620d2887c32b079144360f682e4a2171ca43088546a2131bdc392510787c2108a855c6d1215543fe17290ff05cd40d62d79034a1471b7c851467783e219da882c165031541462809050a20701bc0c64f338b5e0ec47995101845630b287fc049040942a62d790a8a1e3352c0cf8e8698731c5c33d90f110992036412880c8f2b1f7c3ca4c2b98ea30ac10e8c388ff721843fd50fd8da61d4a87cc03b018d3eb62d686ef21f1063e0f88fac830f063c2938186a1f70ebc87050f98cfa1a843b190f7a07e20c287ac7c50fa943ae28090eaa1e7149c29282faa0cf140483350078a02401a878c6a1106f20e441b50ef8b4e1d3a876c6290e2d147628085a50dbe1472875c6d120a143a63e2881aa1cf1f541e450a38a0216948514f539bd208ac7a950e58b4e1d523e1c7df0f85438e1a283c8a1c3083417d50df90ce1f0641c87c0a1bb140485150db8e6643661d58f4b8b5a3d2a18bc55b062d435e430885f21a9053e0ab814f004943561d4875ea1a7150c2a08318a1a316943ab50cf88a21632866c14d0049405e2a98f350d76405a852c5a90b2a1cbc852431783163fec3894315862a151418b5093a1261c3a7a5cf4b0369432e38190b18b6a42c2864c1b5218f404c1e450c5894e03da861cf69108d430627f83e10a1d1f1643087c4a17f40fc42250bd880a203e430880f0a6542ee37e87010bc942e682183c8a16f15bc81b50b58d621c4a3eec7df0fb942ce433880190722002858c7350ee142be038818ca15b1b7c855c5a50ea541de2d783b120ed42a61d68f329e731bc41948f38a14f16a43788733074a42963af90410b7d428e0aa851ca143155c84fc6270e2d42762d683b3206516ee2a884d90b75426e0758f5ea133184c31b50979e5a) (ReplayFast.packedGroup 6 0x4b8682292dd9e922bc296bc85925ad4b6e03792df0692213c7fc818ca59f40fc8224aeba5b64b3c07e8599143626fc5758f3509be206c40e881f104e208481f8f6910b21fdc3ca883725c2143c289803725ba289c9728a2b0b6a0edc38187750ee2160c39e81e302f60c748b8861d0d154b9639786ef0e921c3c349875ca5bb105c37d872924ee27fc32a865325ba4b8e7d283d4a5c326fc57586b10d6e406c51352df869218a438c52dd80de04240858091016949ee06b927b093d4b6e51292cf0b324b6626f92d5a5aa27fa96bc6550e621d2296ac06f1fda2862969c1b103c54b4606b81b2a59f264c50d89c1144a3cd4966c81b1f2e412e0d4904aa4cf0edc838877095e306a49334aed8caa287a4e0c93d03a6279a4dfc9c1137e155457849c18a9e15244e04aeb94464b245128f35103e1fdc57692cd0d6e1aec57552cd86421c64965c62913fd2bb6190834d13fe18a438c912f0d6e2bb2964c993144628a45128a271e6a0d6c40e8a171ed249628dbc06f236d4b1e0378fec8f7307ec3e987b8a58b3a6c2868d4aa5871a1434185e4a583180c1fe52bb8ede1dc433c838b2576128295fcf850e1d4af60b591d4a187143c861870ea57720143d981b68ef31de44275283a50606ca371c5d70dc54ae630383f8a56f1ecc42852b5a0ba16fa959c6a70dc54ac61948712a55f150422352ad8e6a1d5a955c40909594aa632f92a7a2a21d3a92dc65524b611a2952d05d0b814a8e02383faa5431624249529f808e4a7630383fea537035c0db5299880a46128f7c5910a9213341f091eea52f0ffc301849290a71014429509380e618b484952958dee1ca2949c10f095d4a4639a928f8dee1dba946c54303494a2e37991e6a407452c3fb9202a513114425a46eb880a1baa943c60b1f7d4a164008820a50714bc24e52818976461293fc65f0ead49f61d181a9233949ee2b681b2a4f3102427c52778c421a8a93ac63f0ce149ce1ef86b120bd49c61a08712a4df161c3ab526d9002219c3b1526b8c1a1a2a816c3e10b2e40b428852698cf21d72933c3ab22b9499602383fc901b20343a4522fa45e219a931c49b21661d72930c7a1243d497e20280d724be487a8dbd1b70a25497e8a58428a4bb050c8db9258a4b715ac3a452598b32050c35e8512a4371564358852107be10ac90d8424a4af161c24a525580820212929c70307761dda928c06d088942d685a9068a3ab06a48ea524f88fa1d4291ec6ef2479214e06b8852a49b00540ac524b81b23432902c50907c2481478252498ee21dbc1c586790372127c923c8010f5d49168a8858ca4871d543a9858d0c02190c33852418e5e1d7291fc341031614c4389523d8cf61d7291dc5a10b8d48e602180c6a46f114c2f252358dfe0a7c35752338ad61d72918c56f0ebd42de7cb903f1e6742dc799522f9002127a916c72f24571bbc3ae522981aa0ecc0dc8f490ebd3fee9058ffb2259489e00d81588ef71dec43552258076123a911c42b0fd71fac28751df82ee477a910c0a10ced487e3d687ff10a548769058ffb1e6d45be2a784ff02ca16bc3788f37108a211c4078f69080645bc2875037876247f481b521b8a5e1c340c652198ca21a7a90bc733242b1bbc3af52138d021d8a908c3df092145563589154a25b0cd4896520f881212ba906c455091d482e0b383350319482637790a4a40f101424e520580820fea901c6b72403189c84948618c0219ba0bec17d10c147fe3b191fd90d21ec40dc51fb8e5e1d228fcc5910d6e3cd47b5cf6b0a1d47de82085bea3eb14447b4881d0b7d47ce859849a8ff30f8428884690ff2202a8f8c4a121661d828f7c5111ed220742de47a58b2e0f843d28510a3db126c34d877f8efe20ea8f5c175004947a637791e78e5e1d7a8f2c6550d3d478e2aa83e2a3c3188439351df853a04fa8eec60707f9476e861850ea3b319e48ebc45109591bae33f84a08dcb1bac2e786e4a3ab1ccc1d18f4aa3a7113424e51d18ada12728e7c5910d6e47362de8f6b0a25472e0ba813ea393186410b51c79eda1a2a8e2cfab05d5470e3288750a3831cd43b951bfa2ba1ec443491bd8cfa1d8a8ddc7030ee146e62fe83fca36f409c0c451aba3561c3a8dac59d0b8d46ce32a869aa3471fdc8d191a907be1ac429051b18d6e3cda8d7c04d0c1608228d6d01507c546ae2968422a353189c38c51a79f2e469640d83e2a347452c3fb8627084614b438b51898e6a1dba8c2c44d0935055e82f906902ae0ff2894c04b07f943ee22884aea14f409c288504b82ca412a846c59f0b8d41d633d849aa08b1cbc84e502b8bfa0fe280fc6fb0e4d3fb619891849f371ac43a44f77807a010428d4f7182fa3d8e02f85469e9b0fcc82f498d8cfe1a7a430c1770049216e234849b0ff61fd242ac6c5203d214e2d591889097140489445a98b5241d2411c5a9104521262db8f7090731bcc87d482f8aaa4112414c591205520262d78808904b154c853481980363dda40bc3ab1e9920562d4908c83f317dc0fc481383e23e6a408c1f11fd91f7e1a2898c8b8707447b141b78b5e06da1f1c5a90b850f561ea83e287cb0f541f241fb83d607ea24ec5ab0939144e27f85128a1f13fc28745c18b5217023afc5ad0ebd06ee2d781ba836716bc0d941b98b5e06e23b0c5ad0ec11d762d6875c8ecb16b43b244a38b56))) (q (ReplayFast.packedGroup 6 0xa8c35686a90ea53d0631f8f40a703169c9bfc66b0ea9353e1d08d4ea6fb06ac2c6537b894e13e29bcc03b01914dde25d9375889a127a9b9c26b26e309c49b7c09b04790c5e3588316a6db3ce49b5c7c924f940a60a19028a6d31adc77a53678b42453685887350dfa1d4c8a68754a3d705e48f55075899e11342029074a6cb059c0b289eaa6c71bc43778a508ef31de438b536187721dc29afc6790edd42f62d590bc9e7305ac79c535d8bba19c29adc45b0b191f263d887c89e730e8c79c50298b3240a27a7c16b1e9e46729acc73d0eed3e8611a8c928f0f3e843c3535784d23e3c1384b0d8d721adc5864c93992609041268ca69927324c1238d7ea6ab175c3735353809208263048208a6a319f4779534f8c4e3eb2591c3a107522c8a412c591104927662a989d8a69b05947a7915ca697012c7df50bfa17e1c5a9a4d08110ca42229a3c5610b7d27662a6855b13b14cbe2cb8512a05b184430785469677133c81649db93b6155459d53078bf64c1a3dac7b50711421699782b721094cbe9978dd4a68b4c842de53438c0a099c10453418b6e16d41e2533f82ce062a288c3e10a214cf635d89729a33035468c533b8d7245f6397917d0ebd4ce63899337a02a16f299ac55b0fee1e8438b853103154cce0058238979b2e641598bcca663158c2b08f4aa65f0acc76547cb8f9621aa996c167062d277635d86b913b94cae79b9329a17e4222993c6f122fa4222992c4df0b814bc60b592f0a3ff03548ff532381aa346a990c85f10354c7e82389c082c3113406f924882bb0584006815c92d701bc4b550d5903640fc86a531d86623b3a8dfc6ef076646fa98dc6ef2633035440b531787523b3a98ac35520351fe62a587f8a1b71bcc86d4aeb8b422baa989c3a11d9d4c4689f8f34a61f0114063530d80de0422985c62121154c26369872aa60f17e43a847a98f52206a421c64510854c1692384a0a60715dc2e351038692440a980c09b04714bfe79a90b7a16e206a96bc7c50f394b260208fbea4e30f742c6525d8d7249c2921c6090dc147fe1d38d1aa3ab4bbc2df51b1a362405479a516f80e6042286cc8270f2a0422829c3b320a527062c885bc937f411c79a4853943626fc0ef81d7127a279c4c98a2302ca153c4e085a110a6289c8b78a1d00e2189c8ea8a19219628ac37790d90d621c3c4228f9715e143663a9872d21b1475690591b7a3521e728b7c853144e16840eb89e703be24f42d88f590b8e12dc2738a2101ae45bc8658a2b0dde205a8b7c16514321bc48b78a2b076219ec8ff516f943e11340b28735249214dc92181a703661ebc400867f093d214e2d0854f03ae279c0b288a1113e077c49e85c7096e2bac515916f14320d5437d91390e4a1ca450b86b10c42050c8db8a1d00e240b40c48a1f0f3a138c7cb87fb10a628828dbc54f1eb2287c4ff8597236d45be0b286f323a92bae39a86f723261dbc1e691090e521d5436786c30c1a49424e0ca1b137e264c511854f03ae279c0b281df127a28a44e08a1915d6289c35b92db13fd44de0b2872f0dde48a2575ca290b320d5437d87250e521ac4310913715d6287289bc54f02ca1374038922307c2287c2cf85c709c6497c5104aeb94523d644ff8673143e01bc26b86551e2210fc63f49c1945216644c9854f13ce24f450d89c1144e1adc9648f3700da01c44238a1d22de13b496b8a1e938328a42cc89930a9e279c0b2893d1382287426e807124ba285c1ad8aeb14561cbc379922895d71bdc88487290d62188493e92230f5a0f848a58a1f0852167c20285c709c628824e0ca2913ce24f47ac8673143e135c32a8f1109ce288406b80f71a5d26fe5128a1b226e2bac4e089bf144628742c884d90b7a206c81f90cb25ab44ec51549c19326288c50e85911e6a13644e0881aa26f44dc51252c98d6e487292cc0d50211473e2288494a3533e5c93e513795d626fc4c98a231452287479a84d9103e1fdc89b86b7239e480c0c291a8a26f28a451189bf13263cd440e8f6924b2285c40d903f15d62874450889f14364b2451392d525fe28ac3979136a5ff1bec88483b70e521dc43ba86d725fb183483852d593263cd440d84d90b22286c4e0d2d513814bee2a281ca938328647cb927d13814be603886271ff54bde1aa92f58ee21dd488487290e7a1cec979c60d0bf61792978c3ad20a54bbe1d192ed8352206c7cb919ca5d70d24314806f0459460e0d48f33874e06da575ca2514362bac8c18f33137e264c5118a2b0b223cd440d881d207e3da497592ed0a26050c50b90d50dde44e451352ed8d62435437686ef0e4a289a975cf35103640fc515908914314ba60d483ab0e66409296cc04504114b2e3778712a3073ccc4df8a251326432c8c18a231432164479a881d103e3da43fb85131e6e050c5138a170da644228c1d0cb0d6244245118a2714323cd440f87f7259644b2799c9bf23063ccc512514d8c021b9a799ca2313263cd440f87f706423ccc1aa89ff145645345134f339e6a206c2c892d9207e3e5c4e08a191e6628aa8c1c9bf23062892973c60124a318fc2f25183879a42c437e87010dda150439a87732326432c19091830d62288c1908f35103e1fdc3898a26a3071d4431f8993113e288c4508a190bca059c2fc860324a2460a575caeb14454b961d68ece95d728a44c98aeb1449) (q (ReplayFast.packedGroup 6 0x36ac5878ad71b6a09246c24ad78c423e8c16e8205008a00fc665844505de088456c862715ad36ae4ff8221044608746db82dd040a00fc62d4d419d2600d485887350ee618fc6a088e913fe088410e83d11b55350639a8773006a18fc7398d41216223a46db4ccb9c86091c6654e49a7421eba715c1af0b19381e0ce80829b27005c00c90ba9a833a4c01a8291161f09341208123195523a630293cb04090bce3028204806b094485887010dfa1cd48c990cb11d21d543a988f31fea2c3c0f882591e7a00d445482f31d16227410e8d92806b432c85886fd0e021cd447487551a82464c7fa803506da381a01ac73511d21d4c1288755161e09641e982df21621c0437e825f21963504479823f05561d041e38d7d0f6a17b40fd80350062323a6edc36d1bb535661b68e529a8307bc10b80191e7923ce13182dd07a523a612888e911e60b741e98255161f0db4574c3711ca523ce12888e921621c040ff85a70b4a07f47df82ab23261d043a8826304ba099c7fa83d305b62b24479836d0bd21a941b88cab1c92350401781330a1a1afa479c36d06e23942474c5a504a20a6439a8773216223cc31f874d0cce4f2c9e888e891e70a6412890b10e6a1dcc3a886dd11e64f2c325826b04de010c1e882e291e71cd43b988f304d609c448fc64b26dd23e647c84d909a6245247cc9190986247a479c2510ea21b7414c88f30e6a1dcc858828d11f209bc325868f156b007c85d48f9a19642c4380821123264f8412887510dba169c2d28fbf0b421bf42a087350ee63df4064801f012e4b0c27c844111f12aae2a491cc91f325fc27c8e5f1c3209d469148f38b4e169400e800f03da07c4479874d04d609bc14680c891e707b4010800f11d30b94174835902b5094685886fd0dda464c86593e70b1e16942d082510ba61b9c55588f911e623dc4af88e8955707b414c908484a3094485887012326432c9f08ac915562ad2564c36d06e2392a55ad19321621c049f0825127ce169c2d085a50b1e4f7c37e854121962ad41228b0f15a62ba458288fb0a9218ac2698f3d15fe1d4437386070c121114220826f04d601b409680ab12e216f40858795104d2ad63148a0084a34f9c2d385a10b4a163c85887010dda464c865933707a64f6c1908367039e067c9f0825115560ad46ac4aab956a18a414d8a0284a3464c55593eb159225c4582824504a22c3c26b927d15ef152498f4ac98c524f2454d4aaba3264f8455582511c562bda555caab15364f245644aab96222aac7158af4a66f08c439a877321621514739828d04aa1a3c009800b003e028442493d68e2b154c99b8714a7d72bdc3148ac89ab30db46ac53d7a32642c486593e70b42163c39a87730cf21bb41e893eb053627ac1d393d6a7d728b414382511556257c54d4287a4fa0e843d787c1050d257e1998b10850f0a2414380d5041a257a9f3d0b10e6a1dcc3aa863f2326453407c93d10a6e16d49f3911f1b4a007c1ee858d27d3073c0d753e79146432c14d88a6a7cb138c2e353e38c12080a9f0d3070c694f7e39a8773047e39cc8588701219608449ef829b074208cc6ed820d14014f7e1be8a2ca7bb011410053db87a607641b3511fa1621cd43b99193229a1d5407c911ea7b342c429b8735232616d406685a7059e45329e4c3a31d25369639a85a501f2369291ccf2d247103e62d286db01f2417a6d2cda5003e4f229ebcecf055e36da7a3cf470b194f4e99b87169ce7192c11b4e2b87463a2a6d2c5a50e6a42ec36d93d30e9d331e1118d6e9623154c31491430b7d2ad651d829b14990946556829b15690916588829b163d090e1288da5048a090c6634da59b4a092c64a42519c7e36041288ca89b1f38ac73982451b1d4f5600d815e9d971b9c31a8ecaa7934f2c9e890bb00324f22167cf2d23e6031a163d05f02bd0b1616782c51b4e0b1c69b42c5858a0b0c6a842cf9d6e35341678da09d973ae4765870d1d8d4f4e9c9905f0c064f46010802321754f3e3028202a79b010c0af53cb801e004485d53c982b200941ec851aa78f154c2df53c5a74a16fa9e1c49f0abe16f29e0c141200d4efe3b987750e0241c29dec5930b794eee2c984d30b794ee607780ed00494ede02393b5812e03229d9c09b01914ec62aa84db00e20f8c83e920aa75f0124026851aa75b17642ef868aa757173434553a9842e1c0430c8776a74f05ac378855307624e9499885bea74b450440d50b7a16e16fa9d1c4d3105d46b67518125198545563fb87a122a9427e2a984d9235a427a996d067200e1ac40a0932ca74320dc34f539f8b2a16f28d4d1a91089159e3d788010f5a16bc06b84050a66159c24e539d8ab6062a97cc55b25f145562ad91551e6d4e6e2b5849aa2ab45540c5532d8de24cb29c9d05f272641a29cccf3d0ea94e5e15186ad0d561dc29cad06920be04e49c9c04b02b142d6378855b24fa06a43d68f4f0fee050485a5391801203229c7c61d042d05e67a28179039621242c48411095d05e62a18179095e116401253438b12072a8f9c043008e146a407c681080a11348f987648b93189c78d444f808a4d0a203c09701e9015e2b3844d089e203c2e48057080d4e362aa85be8f531ea479a538b8e664d129c4c58709194e1e050868e937f26fc8ce5385882203a42574825904a28fa852c6f32149472e0d591caa707) (ReplayFast.packedGroup 6 0x1504865868b15ae0a3407884af09fa11140ce82c495af0f4c0ec81a3186123ee47585a704e608c42ef85d10ce223ac2d282730462008c008815b0e9a16842c78019006a42c438086fd0dda464c86582c507a60c8410b8ff5118e23cc48188ef0c5208346f448f396222272162c0230ba20f4413182eb05523b2c16288fa91d723ac2da827304620f7485885370e6a1634011801f27d123ae47587350ea616d4139823107ba42c429b858d0022177c011801f0ba21bf48c990cb05522b5c8a6867111e606bc0ad82e307a2074c0648c26986303c422284fd095d309e11e826895af09cc11890b10e6a177c8568da495372a6c6d68d77043e309a54dca9b0432089461a4a9b98be086c70048eb84e608c42ef801f0cd608e43358273046200442e882050cd61cd42da827304620f7485885370b1a0044011801f11d6031c0e981ae91d709cc11890b1004600d437e90cb11d60aa464a497f906e2082475c273114208c2474c5a50b4e3efa139d0b10e02464c9f082728f6b105c3194273806a07c40f981ed03de23a43da8d811b4609cc6b848e9a19623ac1d081f3006a3b023dac7b503e207bc0f9821d12fd1ed60f881f303de362a38ac6030c0e1d42178c629140d09463138acc8487331c114821d186108c639a88e90f6a17348c9877321621bf4380823107a60bc49f087150a8215141218ccb0ea61d442bb857b0b423cf4301868b15360d646558ad704a2400c69f4cc7998e308a69fcd9f049a330a56bc1e315ae072c076823895370f4c85885412326432c9ed83671536068c2224ccb8e6a1ed42e683d321621c042a087732326432c30086dd0c0e1d549b393db06ce15dc0e781a3088a1a2c27e84af153609ac138809b1fba032254dc7350ee6464c9ec8ac71ce6324a474d19321621cd43b9823107a60bc438a80350dfa42ec31f864b0ea209ac3738cab05a6363a38ac7010dfa1c543a8863f1e7a23a238ac60905ba1b9a121c2f1046242c438086fd0e6a1dcc12187151e7a247c13547158e6a1dcc8c990cb20060a1c65593db27b10a1e6cc82411c61090e178823107a6332c01a90b10e021bf41e3824306b20a1c3a88f3d10a617c665d824d1b310bc639a85a5215a447a143c7350ee61b7416990bb0c96362a121c03521621bf486582a31d8d08c6665803521621c0437e86ed0e6a464c86585f1260e03e417887b504863cf414687550ea2163c2d086b10dba181c304826f04622a6c38a828714012a6e6fc8ca11aee386c7078f2b08ce34fc1648a328e2b16842c78a9b041a28b45258a45067e134c38a4a9b841a2932143ca111406282450783291a8108c611887350eaa15ec01a87730cf242c42a2919321964e5c347800b003602840af81cb1b260a1c6d482c91aa50a1e54d828727d5364e1e88d931ae2089c6f94d93843a08846d0424384860a423dac5a70cca1d52121c5f104861cd407c87b49b1738f46fc82731d792b1e4ff8629158d343e01e8088998b06840ae497f9bea0dbc6ec42f18e6a42c42f893070b9a332c38086fd0a821dcc4bf87550ea215dc36e8609198a095c34582f1094e432c9cb80351c82432c9cb80351bfa09d468742f1806a432c9cb91931b260f446d482f11bee0dbc34c8ebc85e338dc71c8dd91c7a0bc415e93ea92ff17343338f410c0203343a98111024e15dc257868a848717c42e690b10e021bf42a087350ee608fc1218f410c021d4c2bb8d8b12fe033264acc95048209346544c959b02091c64a4d8b848618146c58e4b9c8636341268cb29c87091c1208c9e9933091c1208c989b0f32b41268d869c770bac6d5c1390551362e39a823f1ce61dca121c23f0b9a00d439a877321961d543a885770dba18246628e73272e090a662d0b10e02150439a877327b225fe55a868a8be3332c01a90b10e021bf42a087350ee6464c865874121764b0c31f864b0eaa1d442d285a10b4e1b9c31a897f0be20aa400d800d1b56048c3da8cc5196332c4123824d1b1532c66588241193933166628249049e32426d5c291019209ba3dac3c7051a1ed2662c3c70156094c13782910f6b076442945f18dce25fc15583c71b5633146fb8e3b0be200c43da81fa998b33146c98ec70d3237da71dcda306de36026fbcebf06de38fa662c4f9024e33141b78ca89b5708fc121812315ad25fe1e3898512fe0a340ec812310a6332412982471c7d25fe14884f903fa3efc220897f1b273aec6fb82731c75332e85887012196084256bc0cd15930a446494ab58222049c25742519926049494940358e6a1dcc56b863f159200d485890cb04a2364c55a93a91995094639a877315ae18fc5648251215a00d414c90b10e02432c36e860505d20b941ac8dab042e332c11c8ddb8016006c0ad4dab801200540ad4ad7806a1cd486590b10ee6094456487510dba2ad456b8cca9a83154c269933899970dc46ed4ad78e020842564c36d15ae332c39a8773006a39cc858870123263fd45644cd5803e00440674ab583e2192c55a8238999700d439a82510ea21b7456b90b10e021dcc8c98e7306e218d47254cab878e0f4c1ac885295af00d412887350ee6432c6a087550ea2169c7398ad7019a2c3c50c82ef06e2390c16e89ff043a3612587cb0f1c9a091c66a4b0f8492094c6554ad78e6a1dcc01a8e931a8239cc12887510dba42c42a091932196)))) (q (q (ReplayFast.packedGroup 6 0x26de3148627136d49b60f7926c92bf1bc44af50298d7a40a2881c55b22052cee2a58b3aa43b156c90e52df8ab64b7a7fdc55b1ff540de0b590368f4b152c3d24b738c8a2dca6bbc4c71aed381e01e8e069beb089c6fa4aab8b222aaa4edc9d913b547e62a491f8a25b156c896520b8ab6482a9fbc5b527ed2d4e3038b52a81b1cbc81e540b8c1a3fd29f2c59f27c909ce04d8272a81300fc10041f9814208d20f5c1eb03f119760f8865ca80f0964408535385c24d4aa02c73307264852a01c67b27361d82a00c5bb09b24ffe41088370d454ff626084050935216e226885aa7f70bac17186a90dc14fe60388108a7ef140c1ed93f58dee151a618c73318614f7e36987509dbf3b7c16082cb1b5d3b7e76f82bd1b9d4bd62ec85d10c6923c632a865711e14a6e43188590e9147962ce905e9c7b0f742ef83db0bb213ac71e4d8787b20f742cf84f1091935ee1ec83db0bb217442798635088130ae6c38c2b044608a46bd50b586be4a527fec73f0b19144e35b85129fbf0d7c8844efd87c23bf2795c6ef271538f634484ac9c3b1a2425a4d8798ea387410d8dc69a83164c6a04c999932361a71bc3ab0ebe353629881b497fb01bc7974bad83ea093c6584ba78b6a140c1ed8b958e062e525d2c3ab25352e8e1ec83db0102110a121c243189a366410d8de8973f140c1ed86fb172b05cc2a34b91828622ea57bcaf703692e2e0a18d4c96f705ec18e4b7384b219c248ec6d306ba442248dc91d12360f844904b71868e4e723f6c7ed0d452dbe0728459095d2036687866d0c821dba289c599101a144a5adc4d723c92d5e2ce851a96a7145c1ff46478c1a191c2f24b4b8dee4bd25a2c6570d3d25b606f80d512d92d0e1d1833521692d063d9886b24252ade2b0856f20692a9e40d903f1b2525de3d9886b0ec110062ad932922590a7e0238603080109e613c8bc6850309045d6427f874625da13ccb7d16ae09fc1c58b79156e0d345c88b4303de14f429f8319053e2a9c71e8281168209e45d18b8b044a2e9c1138b45174a3ff49ef428196ae09fc1c58b7d16f22adc1a68b9116860a045b94b439e5638f45a58fb91fce172c1028b42956f0e9c55b4b4b8b6616dc004800b01f50a062d985b50c32084c348800927e109fe5be881117fa0a045ab8aa716fa094c127827e85032d5c5538b7d0b6616dc0508fdf01f638dc2e68009040a2d2a13fc27f16de2d4c24b900316e20a045bd427f850a09fc5ca900316b52e565ca8497173d2d5e5ab8bdc954f2df42da85b7074e0ea45534ab78b6a16dc1d083a9156d2d9e11a823700164fc25abc5b50b6e0f3c1e14b4b96962d5c1278b669c6f16cc2db8e36974f09041278ba68b5316a41e4531f878e16d42db83c3263d4fce00780ce85e7011417953f18b9a08129f7c09b04694fb62ff93eb808a08129f4c11d03cd4f9e30982109d7700c475d53df8c2617e49364bcf835245725c9c5ff171f00fc1024b4b849a2e4a5a1cb43171e2d2c1148bcea7b701dc3c1c7830f6d4f662ea86709727094c5c953d794920e9454653b5887e3ef29d4c43f010d3f7649c8941129e254c9d3894c9d9700c40488ebba52607ea71cc6131c1f017410b4b798b6a16dc7ee4b778c3208425a0cb7716de089c1128b7927522d025c8c53d0a7e383a031c063041d2df65e38b911c720a5408b8b7c9c7316cc2db828d1c712e465a68bdd0b6616d41428eca969b4ed475d4b43968608ac1128b9096872d341138b42a7a3017410953cb80ba083a9dac3cf178d4ea602e93718c26084a9b7c1e3051a0f4a5d4c3a915452dce9b78b73050a2ea29b7c27b04f22dea9b3c35b22b14af637992bca66f1654974531f871e2f72949c787015d49b610980190bc949162c892e8a39b206c7cb914d81be06da88fc3910e6616548124fdd871e2ae61d383a915713df602e8f418c32084a795c5b30b6e045407b4ecb8d1a3002728c5b30b6e39426fcc0fd01ed2d6e6fc8b5a953f035406c8a9e9d7b03f40644ebb8b6a16dc1e14e51821a03da71ec3a90b6a0e9c2db8aa29c7303dc5be4e37822203da70dc6630bc937e62d985b50c9637e2707c34d063938062e083e30abe148c24e4dfd89be0f8a475c3510db223aa4e0c549138137e630c86909bef16cc2da868c85ef18647dc42f585ee14c417a4df5845231126ecc2e50a2e0b8a058c03307aa3e940584da58c8a09647ef4da388763eaa6c9c6810ec1363e33f84c7093d362e35482a49b0300ec08693b4965f134c5974d77897a130c5984b2f898e13645974d0f8c7e19b20c9c05b0326343a6b8c5a50da2417a665c5a72489331e21e85fd00820ffa475c15520d623ac28f4cab8bf218043914c958aa24e7a62fc55107c530d6291852f0b7a411c0da4c31898e19ec491875d0a4a14b42de8ad7a50a126a491c86710d2200482e849b0a4616f247dc67b20ea1bcc93648f38aa213649a248efa6e208da475c6fb02e61c9c0d28773808217f421e83fc858b1914302825d0ce109ce12d8045019d08c631388b0806b42c48c9803504e608c439a87550b42163c00c87010dda432c10b93e1058a0c8446388f3117d0b162c782c5118e22744af88a8858b248c48188ef0c520ccc1068e00806b464c39a877321621c047fa88eb0b4e09cc11885d10bbe19c447d81cf0e9a16842d283d907ba007c00c80350dfa) (q (ReplayFast.packedGroup 6 0x1adc405525b8b36496a8b1c54d0d6e458aa9cd2bd149d54de5458a6d07c229e2a9ad34724294a5e94b848eaa670dec509553186f6269a9f8c0450136096c9f88238aa5f0d14509552d9f320422a95c45109ca124aa94c1412669549e2a9832f072e05ac2d44ba583522e923bfc67f0efd54968f980c8a9b711a4a6d8748809f0fbc7bb91f3275e013a94cc4b9253150ce2a9839f0dde0594a198ab72a47206ca8d8f4aaa43154ca8c551f8c5a1c42a8ec3e71fa601e422143f387e64792a8dc5630b7d4ace37285870af24acc1f98601091954662ca85be95af15ac20284c115ad4ce62a99338aa2f1f5c3fb87108eff1a843bf84a0aa2b12942a3551386f628f27f5c51b1fd641a2a88c39b036d1c6631385570fee1c6429690a0aa1f12f4541550d86f60ddc51e480b899e202a4e1c32f06760d1c4e151d38976474a59ec33f1f11202e2cb83e10c4e202a589ccc318aa03fc6864b0d967a2c34589550b8e0a4642a84c5050dfe151aa3ac25b28e9541e7bb81a4a2a718a41a29152aa0b180c1fc480b8aae202aa81c735077a1dc2a80c40909d2508a59ec2ab161a1aec59e54ff8dba1b2c2f254fd8aae165c1f0850f0e1a108aa7dd0230c6553e622587e8a187153486154f78dde0eac39994bf242a21943fb82c10e1d53d62679106a18f06a41c890c7036d53ae27385c688db09ac134865108d946ae7d594eb07f9202e287880b1ed218ec42391aa9f1318a438847139f121c4a22dc64f08b550d6197816b286947a61cf91e8a9e71adca3f535fa6be0f22180c3010a8d53c62e5868aa9df10242738442a9db0d1c0b294349fa70f6c7e954eb8c0609aa579c341066a2bcaa74c78d0211539e26b9446a9cb47cca5354cf8766420a939d151299d1c663fb914b0e3249cc21154e38fae0f22918c3470ab61bbc1cf92308a5316bc29454e18cfe34caa1ec7030edd14a622680d7097e50f40d9852929bf1fa43d554dd89d64e12a6dc3df0d624792003c0070f320512a6cc6f1065e1c4aa6bc5f90c654fee175860127f553563808776a8630ecc8f450839f2e40fca184f4f82ca3d3c8ce82b521053d762748f5ca9a712f406f9442a9a312f406f81bb248e510aa67c7550ea61b2479e54cd808a51c2371c5cb0dc5532e1648db0a993160425a545783da515aa4bc5cb292d1c1e2ec85e30e0e50ba7fec5e30bbe0f747fe54c78ba217643194ed1a05a18ca70ec5d907b6177c1ee8e1c999b3b6c66684671da1531602c80f0a50f013494354c38c5a01cc63c54c18e2a0fe2a5fc6ef0e660eac8a254bda0464f82a5dc5cd0baa18d2a5cc2db296f012410354b58c022dcaa59c6590d4548c638988451f2e40fc918915c9c7738ec17254b182720a9aa57c7050dfe3cf2a56c6ef242a18a485f54ab82ca48a2a54c20f0422019c30e54a79fc647745ab54a5814e08f29aec5cf26b911be0f681f104d111ae235855f08dd46a68d48f36a9470ad475c54a18c4e3c32a4fc06f0c523fea128c62904a146e621c91b8a93b180c321866ca937181410354998c8a19b2a4bc5d50cd95256322823ca9271d1478c549181ae127213fc3ab04fd523e02c8082a8ff1cbca3f51bb876e46eaa46c5cd0bba1b82a45c60904c24faaa44c315063a05dc153548784d6173447754858c0e011c7df548382ca4b42a40c7030ee951fe94d91e8a8fb0994339547b8b9e17743365479889a12ec34089230ec545268a4884ea8ef12ec9de54758136032aa39c3b3267551c63048206a6771bbc99d546f9f2e4bc2a36c6010dc10a6619a86f10fee420479b82f90d620a64173546b8f5a51a63d09102a8cf104425a51b7a36e440aa32c7350ea9518e135873911dd51863779448a8bf16cc2048f80a8bb0f3c767545b846638d2a2cc3a92689515e0f8826a9ccf07f41384e619cce3982a2ac3ab242d514e72f82491e2148fe2a985bf103e1fdc3d0923ea4f3111493c844896df10245b752b18de24ac27b5c4cd07c23dac2de5451896212d420484fca6b3180468793590cd9513e0f682e2a89b164c9c6544b8ade06daa24c165233d511e33f94430efe1a7aa22c4d70cfe510c3bf8b5aa88719fc9ba54418012002c078543f89ce40c2a1ac0d50736431c0dc535f8fae1f643fb88370e261a7c376935e9f170e7ca1a85271f15454e0d4839122a650eaa1ec44d01ae06cc923849ca86f0594377943728673e5c81f9432a87706a4787c391219135767878d5d0a1a3be2a1cc2a7063d449e2cb9126a86f0d1c2ad88450f3a1c4c1668b70a86b1bbc1cf83c921921f542b7885ea8670e7ca18d2150ade457275fc39322ae5012595c55b068e1c5a57ecd9b048238ca57ccafd0d721adc57c4afd95fa1aec5954e3f9c7e39341b88ebe9c7f0dbc1b68e3e9ccf39143868e66a85f0f6c2818546a85b164c2dd542b817202fc01251db8a9a476a660cff50bf24f62647ccc10a1a323aa14c16d027d509e9e782030c121d3aa12c1f303de0c6aa11c447088650862fe8fbea83f397c1b88ec4a83b13fc2cb87e8a83722e445d8024a83322a4453802485e3189c1785417a6ea1dfc3504c398dde30e23f5c7eb08451c4638885250e31505681f9404a3b7476c38c45138a9a144a46dc2eb05c61aa415448d991b2236c012541389d2483aa08c6ef0e6619ec931540f8caa189c267844d080a47b2288c5970a21) (ReplayFast.packedGroup 6 0x42ce0dc81b70a5e14c42b6856f094642cc3b252a5a54a4222b33c0fd12f213745924d399aaa0b2c69c566586be1ca2b31d27d208e5482171c2e305cd59867ef90b50ee21dd435485fb0c8d54460d495108a570e7c295565f82e61bec1ab9424acbb18c43179070a26b06a4399913507c514ae81f8f970a5556fe0dc81b70a4e56faaeac7fb1f2e5752adcc7af2b72200429184a0ac9317041f1855f2c9152962ca85c0a93b13242b1d1d11036158aa21c017003a03c27a6c6d51e99469e8d38bce8c9f12f4a21447788ee5272288c54b0a21159632794a480af159402b5155866a4552167c501059d4b6e2ad92daa127155c84952038a96480a902c41724094cb619a932c8acf13142b3480f8972203a911c54b2445499e3819266acb721548335555aaaa123a40ac59510292ff619e8bfcacb318bc39156578a5a1d92b2ac6d120cd594e16b86a90dd1594640d944b8766512a934c62b021210a406984030a5a49a425a564f8da24c52b26c0f71a45592e36887509c6f06a481f8f970e6638dab1dc3b30cfa58eab19c39f0cf63532b08c1070156575aa48c16b2c214cc626f932526620f8aa25cf97289658ca2b1c0d70992590c1f185630abe148c0db9247292159262939556a8970354a2556478ac61702aabc0d72aae127a93dc0d70992590c2e0838b10361ddc7cb87fb0cf249ea998c5270a4a4cc2295c1b7037215bc295564589b6317ab21c4c90b82474440d56418c5e102c22055c181be5702b1fc07118e141fe83f83e2ac7b131c2e0485f90be1f52b1dc81b1a9b3e5c81f87610ec615bc6a656398c121ba2b1bc62b280158d6136949b04d158ce81f8f97076614ac829563180e618ac63c562f90361702b16d0470b8158ae00885e4ac5318bc39456278c021ba2b12cdb307a2367ab11c3dd07b2125256fc96700e22b7ab10c5070a0a0a92a01c7630a5a500ab0fc41f2801580e06f9602ac3b4174a8c50b78f3a1e847cb881f216d1276942849cac37103c25756199eda1a2241cc3311071519e2289466ac2f131c06f867f2b7206e2b06c06f2c19585626f92c6956f0ecc33e8ab70ec221a4b09d05d0f6242de9c6856322b93d2e2aa816507621bcc85b8ab70ac63d2ab08c6f31e954a969528868ac1f01d47f6560d86620632b05c3b31b25582600c801f07b603c425751d18ff63e5c06b81b9036e14bc8e851d582ca06e2579c5552a3127362c991d4938b2bcc4e28329139954d67cb8f32aa47154ca9a5083956e05942a986ef2106548ab03c3451765581606a810696df13a45b75475808a51d2ae3c5532b8d580e1cd81b8ac030e6c87155ff865e0e5c1e44f0f82ca3c3aafec455015149c62819270abf7137caf2d5e510d1490e1a28f8885c7490c171497989b2137c4bc55f98c2e1a2aafbc6270d3557d624a849108a213eaa27c1f3289d57ce03d81a4abe31394af7c451096157b63358756abd71244249851724dd2dc60b28b70abd30a4c5e255e781be24caaf2d05d07c5433e2d990ceabc70fd428d55e19dc2092472355df811618e41215529a00e0b648334317a00e419c0a08316a347154c313959309b2207ca9491a2abbb1d1478855d38cf21a7a93dd5d324f5576e2298238a4f7132493d55d581ae5752aecc349162148060389200abaf114427095c90926486633c9218abab49ecae9c52f094157460398c4cab9f18a468355cd874e40d2799c1a91e65572e0398428ab93114427092aaab8f0d0488255c58b2620baae1c1b705121f043d755c18ede1dc433c838b2b7206dc2b1856d0b7a4a1424f55bf8ac616f2adec703076e1dd2addc44d2507035c94155b98f5e3e5c400881b27853cce06a8f32a24f0d0489354b38c5252caadbcc6f1b7a086c70a55b58c4e5002ad9c53902e2425aad8c40f0a8d56be7a481baab5b40b431a54798b2651e2ad5c629225d56a6378833321c1569e33d8a56ab4b003c0108158a24313a489055a39e5a033aad0c6b120a1567e99a881ea47f16440a186bb247d56763018fbeab37164c9d14acb959626d419f89c495970d041a48acaab3301240af4f43a046535c7a1874e96a7012c5a955978fb6417462f558f89b2563aacaca4907c22912ac9c4d907c554d64229535109d5056a0a881aab234e9c4cb558f9036317a8adc62722b5563628d91dd20d1562e26694fcab13101462f881b2b0f1fec94052b5a56a1f6a8a2c6ef228956162d380c30cd654aaac1c049040149fe91a927e93630cec1a28347136155f62a9957cab0305ac1cb81b8aaff0cbc19d8a2c809f054c027557d8faa1f6ca9ad03f20ba54d2abdcf3514453e2e3148f8aaaf31f6c2b192b4aaef25fc35055758dbe3f8aab9c141269955c60b28347287555be38686a2aadb18a4350556b947e050c5465569903e5132868c6df21a1559e1bb8a30aacb0e6c1e45563876606daab0c40509721092870c16b075a4382aafc6030c02417a3e3c16b075a1f1c854555d86fe28baaadc4c3080a037c3bf55598086056aaabc8050f6606caaaac6030cdd1de62ad83350de21de2aa9d00705be419aaa8c7ab209543ee27290faaa9f0e8c81a554d8baa19baaa4d549109d552e43287f70e1d547e19f951eaa934174a9055478bc219baaa2c1651ea206caaa1c4ef07ce123a81ac5952069550641b869caa7f1654966d2cd271954f602c8024aa77))) (q (ReplayFast.packedGroup 6 0x35c436890eb07de1d44b358fb310953d3e1d886f31e9d5d16ba28a16aeaf1554b06c1672c191f260b388390f92414a870d0e12eab1f24978575384222ddc30d87748f8f06a43e3575184222ddc3809188a6d705ac9b582f8a4e3007c01181af24e15d3e1e68034ae9b135496352238b2e488aba5d3cf27c61d42a35d46b20a55d260eb89e6abab035caea94e8ae8f01bc0d49544a787155403784c901b204243c687910ff620849e14f4f83523d3aba2c14314455d0e7d9874e9fa300dc7e85741847e3e8ab9fc0852e7b004c0634fef812e3fbab9dc04125815ce62a08722ae6f1c8c37d86f505495cd64a780ad14ed1afe11f80cc8d4b105c04242bb82661a9415d86be9d6f01c41a384dd0c4e0f243eb914b0f423adc857515582ce45526a6c39f1a9948ce3d9886b0f5e200406b867b24655c0eb81909d9e924272981c4e726064aaab99c52503195c4eb898510ae6347ac2a3572f89ba496406a878d0f1e3e5c8a58eb703715cb637d91331f9e1c92b95c3530e060c72b94c405098a12828f8c68123e15c9e34097258e661d82b91c5530dde15ac2af93448f871f0c4025721a10243cab8fc32f2e3b55f41e4571b865e565eacb83c8a2fb153435b86ef22f95c663a28bc2a46b1cdc91a50d5a1aa4f1ab8bc73521595c5639a8fc4ae27201c3fd9298ae23167436c91e52a3a055ab87c6d92e1b0d6c884570b8b3a53aa90dc6d920d506262cf84e3091d060e90d8141030e06243868182ae1316942c652a78b42171c3688d7121d6054cb7a87250e561be48dc85fd08fa4a9ab83c35d034956ee25f95baae0b1be437a8f3cae070354ab157018aea151aa3cc39d28f15bfe0a1934cac0b512c3c69604a9c71e84a7155438dca3b9281ac1a9206954762fe872287d70ea499d413787d616242bd84ef200e550c15c81372cd602eca8e814e87d716242bd84ef07d6030424752138752484ab7ec4a70d192ea61d38ba8ab5b17fcad654b78c1252dab7dc1f303de0c5270bce5d04ea385aadbd6fb1aea088cadb56fb83ea08a4adb4d23868a18b437793d2850738641418d22a9ab08445bb94d4ad9319f4b649564adf317e433656f78b460f9c24656f5833e3f8ab79c67f0515244e9fb89129e8f3e7c3228f46ade31b7c2d291b523ca1d443a9860308fa1ce43384c39899630e2b77c0990191553628282a6a67b11a434984228eff03643bf40a3814603d205acfa501692e562da8b94965b05c47b14b298b965532430d48d10c1262e4c5933d12952be657c8b2d16521af457d55f98a8e3db4afc56ed82e605bc1de55b382da56ca99ec6b726795bae26e86271d395ba631a96e78df6151a7a8c06f0a9e3d445e7554b819a169c79654cb8dde552ca2a5493a9263c723dcc0390f720f52a5ec735297934e669c82cd299536861658da0adcb0adc6d856e3876e1c0c8078f550ee1488e26883e124455996b3285fb1fbd5b8626595d4adbf06642a34d519aa252a2917c68101b248bc3ae56dd8cf6132c3978b5b10625b6e3fd903f230a14b43ae56d986aa1bec18c56d782e60c62b6ac3af1d9d5b4e1d99082ada3134c2e04db79d9e0af415f8db7296e356ab5cc35b0b424f7c36996b92d795b3e30686890b9a18d2b66d02d0c6d5b2e5ed94a91c1940ce3979032a413154c90456c99a9a1f527c5c3451f155b1e3589670ad8b0cbc8a356c3868e3afab60c069042550163ee9146a3ef154c8fb9404ad7f154426c86a310764174ac956bd8ea61cac392860f22a1062e0b38335031544d6b1d9134ad7708cc14d8e40a5f74bec3bb56b98dae5ade2fc872aad6b02f40628024ad671bdc3ba46c18be61b02b58c43907f120fe11f86708d8314347e8883f0d813f2611f82349b4f0c2469b4d5186123f2269bc215042e019c2a34cb199620b2416582b31aa132c665882b5059a369a658cd37056e34ea648c0130016020a0f5ccb104a609246484077805a07ac03b53b7a76e3604221564982f65924b57c58b03954cfe196933ead5b13cc2e350af8ab242bab55c3b111f548361dc80349d731954a2342c380b2101a15cc0810b460f9c80384ef009e110c0a68fd301764832157c2af05860ae475c42af9aae0abc6a9414582660512b54c21b1be15a9eb538d3d056a36a2b53c2c90566354a22bc45709695a9600a801b01e95a660059698ad4721143e295a8ad435a74138569f826e06bab4ed4971fe95a6e2c8859314e55a660509634ad2f0dfc51d569586fe28da3e3c6f10f8d1e0e45483a3112d07ae3c181eaad2709ac3ab873904794f4e2a993d2ad23526c1368200ad1f00fcb46c5ff040d2bd657a820d15a15a2e283850102bd5a2675586971d455a1e35482a2a96f0b84a5b56858346020ab41c0a1047959ceb398d9e9d6f149c2978428830715642978183085136c66d88da7057a3ada6d8c2ad056636c2b15c1ed2c56081aa0ad4152cfd5a06298885eacff154c1f1567d8ff640fc91952f7876e1c0c97b567b841a0a2ab3cc51b0dd159de01780aeaceb0b74a385673849e093465e56718e6a41624e1c3c713862c62b37c64d046d58467af80d32c2159b62c984d50b81126e418883b0ff641742e083e30abe148c24d52ad8b4a4ab2b35c13702b159a628085050dd146f61ce91bca7f313749fc56498e061dda919c4a1093e14b491956478992575440d96472c91) (q (ReplayFast.packedGroup 6 0x4c846b89135112222542a486f70e6a5702480d78512025dcc4424aa7898e2702480c37b0b6e5e14480892711262e7c482908910d24174553942f8b225e5a553d63d116d2406bc288b707b235c4480889511221ccc1c99321154e2702990c4c7116d24062db816f285e1bb45cf83d91ae25e3c48389010e660e4c9908f34af1f0f646b880110046007c00c978f28352e8e5d188b0af1f3cd440d903f2112233abb9c16f27ed538e37b977329c55e16bc2978f116d24864928921137e241abccc0d70782346abc7d78f06ee0044011801f0032233c4529449257a1bb4a0c835106f60ddc452915911955e3e0088023003e00641bd88972f2e233c1c9972710d25e3c99481d5283221cc7a1c32d1e855e5e1ec80110046007c00c941b1ae2232abcac1a9137d5e4e1dd9192af1f417479a88beaf0b0dec465977fa75a4a42bb9c1c523255d6e1bd88caaeb30f64008802316ae479436c8158ae8b4e9479a56f18db25dea98fd31f173d594e0eb95ff8e6a49c286ac6ef21a9538e2d8942ea8df1ba480c42e78046178c154835b00221b4c17381cf02b54e462ec80190df605ec1da821306394ca637d85b702f650ba953c5830afa151a92fc5730aea40b2925c5a520bd479e0b2925ea3431824b29514584aa2e3a87fd6750e45101e04b9391080d4106399921520824f1a843d5190a4a479a7fdd10d21fd3e1e378833327a52e6e99495aa954b0ddc50b496d865a451a47dc3a511f525ae2bd908691f71bccbbf908887df0ddc50d4397872e07541f748a190ce200494c44198c4e45121f7ca29072e0fbc0d884192e92286a20cc4191279201e0b391a08833106451381d11326168497c8a1d0b8e139c51083c705260e5406c8e93038e343220cd23b03ae074450d841909ce264c196893d14423d0c5159193038e3e1a20cc1d11326075c50d81d124760cb40b389ff22f225ac49e8a1d18c646845cd839914550fbe4b68a18872f25b451489e7072e28640ee81df2de20fbc50b936d144d0fbe0ef81dd2de21684bc783c710a616c4bb98d710da2012c1f797590ea10e5e4f3896d1452286c20c80fd03c228642d085c7096e0e5c450889f11f6289c9538a23154a288427393e5143a287ca37859707c2152c44f88a10faa201c1e485110a1e0c8419181410d62285c17587510c0a5af2552c39729e2474451587d5123a0f241918a1691f712dc1cb8aa52bfe28743ea84e723a2288220cc4191326076c49e4419945225b44f38a1b0302078450c924b144613fc1cb85a12d5a287420c8a27247613c42758a1f144223ec515873525221bdc33c975b2e261b4cba244198b425ab450e81650b5e1c24bc2862714563fec3bc89bd080a106451084eb1e19492e0c081e1236a0464275812f1442037c68651a180e2156419690e7a9c606327c3c29324953d0e1cc940321cd2a96378832f21423e1caff496d94524684bc98a2b2196168439a8fe1287a279c4b686270e12105c4de828f1d5526f639a8f4292db286c4b681e12d5a26f24b6c1db0b8e0a4c8628bc51a1a2e54252896c937b2a94ab889bcaf275e445158a270e6a50f486585a1247659c43aa86cf0c7e49d427184f10d1607848119132af2345cc51557719ee23ddc041539b880a130c33d939b24555bc6b789770af1f46d4bb85783843239fa91ac6cb246946868d097832f1e076c4c9578f93261bbc0ee8a1b127a46f443481d10f625e2e79989e6af0728a48d0978b1326289c0ee81730b6248ec37d82930eb62f142a397832f1b19f4759578b945248ec275812f0eb65e2abc2d46113cd468651491a10eb65e1491d84eb025e5e2e33e97898d1a3acabc2d78503025dd2bc3c34918c546865148a1b0302214cba4964f02ca4684513578583ae286c33e96c3078e05ec3ad85b103aa0a4c513923b0df63acc5e285472f0712943465781873a4d3a5b8c14116e15dfe3e5904982ce0a6c824577daa6a3cd2bbdc1550a3d54d6a9a881aa077353481d577982aa486aa78c4cb29e15dde36c8fe2a80740fc3fd867b0996500abbac3c703c153c61cf92338cf648cc06b90b2901f53c43aa45698de60ebc40745678ace14cc2b492d0a20b0ce40a19104aee743acbb8c1e1078e214abb4c3bb2901498606b84c5080a059493090ae8377059406a9769037553c631f94f124e908269d78208a4bf1564038925eaedf071c07b52c98c0e4b223f5c54b07c212e420287eaaedb46d48f285fd087218da9bec50726f9488e0398621244520e60b388389e9f0c9c7a757438b4a14046b886d121d61cac39283d90bfa012cad2853d0df21bd4b3585e522a25d0a6d5cdab05520bac0068204aed71cdc7e2935caed33e649fc57458a125d1295dd4d1097a14bc95d57678032008c0bf942eaecb0edc18e57638662378a88ac071080a03642628109222a1282bb0c6f72cba1ca26f9c2ed041a0c9414d8de11be55d7e2778492a5fb1bdcb5992fd0ee1105620a81ca9bc316d45bb94a90b064a3a6ebcdd706e23782baec30516ed2e6e948873523261bdc2da89ff24760f34bae8f5909e65d6c14b87210d9e1b4c1018361060e0c1412184350a8e2efc5c6821d17355d762d092910e6a1bdcbae872120461d3cbad86650c6d5d7691d917923260f3437b87230d9e1b4c1018361060a0a3c121575b8b421d3c7f88722aeb311f496043ef8a02) (ReplayFast.packedGroup 6 0x468c458430d8b920c3445688e5116e239c33f80fb11f213d4a6388df0c4e4eb478548eda7764a1494c48df91f213d448c8917122a270440d87fb116e4dd42ef801f0bb2006411e868b071e534c70b8ee911be0eec10b48e791f213d445b83d90bbe17643438f131df619ec48d430d917622c42e4877911ca239c2c8830d0b4e0f641ee862711da1254092848c91db1944a00430d8b4e0f6400883dd003e13ec18648e78b9222fa472c0fb118d237626389c1103e452c40e87e70b221544202844d07c24cf4ac4477991960dec45645c981f622b445b85c911ba5d6c46385b1298e16ac0088023003e00642d0873524e23f844588231110a50642028bf302ce1de2471c3d90022008c5ab91e511c31b7c0ac48dd86f6158c46545c981f6231c2ef85d90d0e03eca6388b70b92233a469c08500e231e2383c16f0e0d172633d85c91161224e19690ae91230e448a6488d8ab60d24ba348878dde1ccc2a9945890fb2d5c9a991e490f716e40f2486f877659222b1c5b50b421cd40e89270861b123c246866b018d0b9e1dd8fe102f65aba07dc8870ac603ec186886f05ce24442ca888d116e13248cd88270f2a23b4037887581b20422173c87505cd0c36bbf82e791a621ec186835b116e03ec43784c90ac60f6417388931ae24f7c36988910ca21cac553862127fd0b9e469887b061a0d6c45b80fb10de1324467855507c6206c4108e37106e0b9c47293df0da6194493b872a85cf232c1ad83d91ae21b4c17385b710f9236633593de91a721bc467859525d2225c4378595116e03ec46784c90022008c00f8019254a4ca4a0c48d18b26113461848958a923daa447c6d920cd21be43788be8943035c39984cb094121ee43788bf119e158c44288b701f621bc44588a50992466c40d903f10f614c4909487b97fa227243cc1a9290503ee07d88cf061a21d62b1886f116e0044011801f003221d444288bf098e22ec43c941902ce21ec44088970f062bda43cc30d10f222941ad856310de221445b88bf098e222c9c8882f112d21f628183db0bb2174480c96e90e5521d6008802310ea5c3c0ac487b8bbe17641dc868b2d6521e62b18885061a0aac01185e3054e158c008815910ea21ec5c8887890f71bdc2f185d106aa0edc865946f063121e601185e305560a9c008801f0032506414d8d5290eb1bdc2da83d90a3615e43b89361076e5d9a186c887115903ee44388ad10e61d6c2ec85df0d22007c45b8681075200640e980fb10ea0c3468b83cf1a150c362ef801f047a037c735823304ea234c1468e8f1bda0c341b88e7490eb177c00f823d0bb2006410b83c51a2e382c13a8e4e8ac7158c0e7886f111621e443e88b7111e21d443c888f10f621bc43e888b116e21cc93e87b310d64224b21892490eb238c43a88e709924a92447c5d910fa1bdc437888b116e177c34587750716225c45f964310e507ae5d681ea90ff36c46d082c11b6121ee1d183a511cd158e44388b710de21e443e887b0ac623740b78913121e132444592a48ac7243c26483a30ac521e643e886f110e21e447f932903cd21e643e886f116e140c1ed887910fe240c2658b952652225449288e3071648ca43cc87d116e0044011801f0032223c44a8879099623440e788d891a3158cb2383ab0cf25acc483489586be177c2f185d90ba205cc37d926d0639223e1af88b70bc6008c2ec80190716073c4478173173e1bec109831b04f20a9a447c0110046007c00c8879293a2362445c8bf0b2a50ba444c21f1be122060d4889690fb221c0ec88ac90df221c45681dd10de221c45681d7112d21be44388b710fa222445685a107b235c43a081b10b62077c938872d0e6a21bcbcb844d035216ac2cb941d0a521eac578888090df11340d485ab112221bc44a941d0f562e92444c889110a077c22685b1111e05940d481b10b621bdc44597670af256f42e38679096e555c439488f803e008c0d881af0352140c4708ffd0b1e14a4439488b8b621bdc8dd9766911324442d581a9089a2234aa88731283a5d64486452982ca14a243ec1b1110e22dc008801f003221f444480fd01ae03cc45a888b111a3d64042888e9117167c2d885030046007c0d78ffd0dee5d9c9d695bc911322d42cf8889120221ea444c1df10e521f6443923b111221f4278887290fb242c0ef887c911322dc45a8889247612dc2d085b11115223e4848071182d222e0d4816525a2035c0d892710e5a1cd446784a18f6621ac3d788010cf60eacb2b84a091133d6406b923b096e16840d885b1111e10149388735112a19ec9828ba4910f5e141bd8921110e224c445913906ee2222443c92106f6221c2d888d1112e0e441e388b7003e00645cf89050b42076c93880f310f21cd4bcc492186f6221c4688897119605ac2d881a90b4249c486d8735119d240627885c6910f221c45f48e18e661cc449348d1af0a221444381d1117d221e480888706f60f6449088e51ae2238479a881b207e234246bc3932e4d23461e380110046007c00c91cd11ce422446c8b9f06ae44e44688bd7066e235a8e6c50307b61bdc5ca95029243221c1bd91cd12424fdc0b1902f1f2e206c79a9796a39b0e4445b84c7226924860d483910b720f644938d71263e2482443c9012f0a22dc44393210b2a58f40d4839123994c86bc28901110e0e4445b83d91126))))) (q (q (q (ReplayFast.packedGroup 6 0x1824b3c548185ee5202a73c6050c020af2a72d5550ce553662c185b502e60d5c8999761205a5cb2a63ca6d2c2229e215dc0290575520e283954ca8df0b0415f8828a8b30d3c0d25447838e04640f354458a0a141c17e82a8a85f17f4b58541d94362fe61bd8a2897bf50745f84b8397062fe42868bdea83b2fe43868bd0a82f16042808575250e1e6c21c8492a8070bfc5bb5401801608f29ffc23f1ce54eb630c82132737004c34752f38a0a140c9795391923627fa9afc5010a6a5674a828041088d4b9e282850325cd4cf60e381e4a66b36c439486e6a643044ca474185830a265298fc5010a0e5662982c0412b3949fe306927ea5eb17f422152c5825e171a95cc5050a0217ec39086e6a4ff141428185f924a149ee31f868aa4db00ec29a808901060484220403d8a02141c01e926ca4ef16042808575252e0fea938c03b0a06141c04b953ca4db06740ad4e3396fe06145a34ca79c66094c1248ca69c6732f41238e32a4bb0d0c569523d8b96173434452339f324962909c019003e03c2860c2771c51336e2a590c0967701c4313814316752cc6b288f3488cb119426b84d3130111964be84df166111862308cdb1df6119478244a98b6614d4254858ca40b1604256446188c23c442318cea88c311842338ce0a2471fdc3d09122a4030f248088760a39b48ec0f34fe9802a006c078487fadca21fa69dc68920023fa215ecd39057e0af41608d3aa2eb0f3c08b8294a29b43142e35135882e4b0288cc59f0b42343a647cc8f196d436e1cf96c8a0f70fe495c951ca067512c06a94e89ffb4b0c94846c1ac3a21a201bc0370d81369e2a28da69fa30d4cb714f6b805e051a7a9c0972d313d361c891348317156c0c5487b836221ea3f5c5970fd539d62c9974c9c9f05ccb954e3d8dee599270ec1292d0922562c98894908709744214e0b8dee1c8a2f9c5f31fa131161ee8c449bdb387407d4de99c7a03ea6d8c03f2ce9116e13093ec85e7099c17940a7814e116a1ebc5a31e99015e1eb80569b5b169c93f4da18aae480214cc1670531361e2d295ea9af712f4a234d7381b251126b7c4bd282d345e22e92049a17156c92e4c5f81b2539a3fcc5970ff13116b0480fa95971544ac949b193622b2a60bc59d29c92ff6350897f13812fce9a08d36816b025405a4bd79e3237441148c7e975b012416d820095ef011c244844725812a9e6d682231ae5249e2d195e2924b4b1475a49239bce365c10e8e9c924324847a98de31243248462282231cfd2486110821f1899246e490891b1b2208846cc49219ade378c1138de892370874bc1491998c6086c6d9478b840608042e693328f0b1e2c3c249179402083451649158b9e45d2489c39d20650c362ef85d1061924465ab82df23c91ffe3ff8865273523fe82f82e10a35238e0ee88e2861b361c47f830c921f15544b6904327752436b3e962e921712ec2c985250a5a16f494291849213317c6a6881a91db1544476475d8b26113449196db0eba206c29285bc9207411ca5248b781be558a2b1c62b222d142e2d1851a861b0f641ee84f10b3e123a07dc0fb118e0c3445b850b0aa6131c48188cb0b2a16f440d881f207e1fdc44088cf0ac62e9c46585530b2a16f440f87f70022008c00f8019110a2424a0d86b725be2272484c8851196154c2ca85bd103e1fdc484889d07b24b7c358851e921322142a988cb0b2a16f440f8141113a18a41a493348ac70044011801f0032158ca0c4903898e240c483c81b2cfd240e0088023003e00647cb903f1102233c90690cb112e49f4a0c48f987b20f6c97a844091a716d447c48818e6648f2285c8bf061a03ec45b80110046007c00c850b03ba2214a0d88e311961cc40eb8881112e234c0ef88b510e6166c294450b8a12178c07d85d10a161d0437086b7120622dc3a085df0ba2234c45a866d20f5142e481830d01f6142c45b49058b4216c4b29450b80221424011815b0a1616c444288cb0b42234c45a89051af6075c4398881112e49c43968528920b0f64a6388b104624462469c885002200647ac94c7116208c42618f0d09e2234c439450b87b2165c45a8f59298e08c46b0850b1e01240e0ee830c91ff030c33748f9a41a57fa2e4c5a507b2004401185c90a3523960b28f5091c3035c446430d91ca22b445b80110a06008c1ed801f00320c3426388f9283223844428b95282a233a470c011004622dc45688e5061a007c00c84c711f250642a983e3282a206c4678f97011a225c1bd88cb0e6a238247cc55307c6239e40f87f70ac756ac44e430d81f60c342b18d7b117d158e47288ad116e239c47c854d0022008c00f8019117e21cc265837b119616842b18885068e55c475f8897119e1cd4b388fe10eaa1ac4a0c8651071a4d7a2b1c4cb0ac6233c1c994030cf620c4ab6889c91f3239c45683d9117622fc8f2837706f6229436f88ca91cf239445688b711ce154c45d8873098e37f4a0a881f119e1fdcbad855307b20044281802307b6007c00c85a50a36417c35886df29b205645ca941891cf239445688b70022008c00f80190b2221cc26391f70b82233c41387dd06f6232c39a88e72d8a5062473c703116e164493d889711c34eb49294779871a5e522e4c8e120bd0c3607d88c7115a1de418685c911bf428c1bb88a48b9322b42e48779061a22fc44285a5068e) (q (ReplayFast.packedGroup 6 0x1a8aaffc61d27a157d606c864e95c3189c570428385063c4aaf9c72f02d648a2ae0c1a92b814dfe2c5857b26fd3f0e2eb8fc2abdb512c33e88310d3d57562d395ecab831cccb8155af81aa06a40db90472cfd41de83b8a12ab331b948dd4adb87520e8456d55938dee1b943b8557382e257caaaec5a320bd555e277866b0921553e33585a72be947c606c91f0a0ef27945078a0320ee598c50850779406553c50781a920ee35244c883a303523f7c1bf8a010db226fc5065077a0ee2852aa7c37b1409553625684af0cf2034cad787648d570a8cb4386ab0e49453e228914ea367134c8d95545a48243dc34d42998f420a640a0818aaa870ddc51d4ab3871e0e841d38ab2aa3b280c1a28a4c939f26d44d983430656273aa74c66509294f6629b8f6d20f145661ae9158a6d30b5ca384ad58bde00cc1ea49b595aa26d44d989b895ab4da456a833515b94da619689b315b14c8e1318fa2a62717b41148f28a5eb134c4d152b38cfe267a933c5cb27b1493636186aea44f169c24951498b4646027e0c0611f81277e2ff863493b7169c24749d993b627642a4854f13bd2aa61d083a71551434e15e94b110fd412697a8638a01f0cd47674feb866a4c4a7b2c0092499223606a888c9b53139425642b19b660ac46d44e6fa96e53a26aad55f0cd934e6005922691c334e443f46d5abd61b54391479dad4644ba372cd550dca07647b288e11146229449f879d216a597431083a71462558c500479d9aaa1b940ec88e1127e39bc51c8f650f3a28ec7e8d5352a413d966aa86e5039e1e741bf89e89eab0dfc4ca4e6f9aaa0774372c6e511c226526aad55711c228ba69cc19f1961346626c960e8dcb1e741bf8d1914721e746aa88a30dca555c51788a51a720c841dc976114621e7468c8a390b2a162c2dd88270f2a39bc0e9817b127e072c06993f89cdf28b41988a009a731b94aab8a2f1cde27a41dc96b31a723b3c1aa8b771ea3245c7064d398dca555c5178e6f13d20ee4b598d191472162c1d08a2d03a605ec1aa8d39127e072c26f84a71db139be68c8a392a7e1e7268cc6e52aae28bc0c0857903ae077c4f485c7127e059425b8d1906420d541e883cd140228b4b59806f074619e462395d51ea2022c51a970b146d3466aab8a2f03ae27a40d486e503be24fc45288a316965d841c581bb14611b963ce95570e6a34644708a2f147628e40eb89e91cde0edcade83a70dca27a40ef91b5127e431499146e58dca4da451b4e6f91c2555c5178d191472075c4f481a91476156c0c0879d0e6a0d9c5168335074639bc51b86b72a8539be39d87350af255cc7f54df38286296268cc79d2aae55743ce88e11a323556a9f89e89a33355468c873b0e6a162c2bc8df329623faa6f9c3b70e065704ade4d558f3a238451d8d190af228b4a909155103d35260d4954e9a730edc381858b03a605ecae081cb2d4a3d5268cc79d11c228ec51b86b72a42207c3fb92df140133367b2874891c30dfc3ced5570e6a564c52f8d19134e39bc54a83410f3a23845368d39152233342bc91a29a731cd4aab8a5f142639bc54a88e114da34644d380752b260d042ad81d713f606a40ef895101aa5512470c7352aae297c3ce95931a32269c7378a9511c233360ae86e51516050c35d83d11a91238639a955714be284cac98d19134e39bc54a83410e7615e47f5814111c22a446668a7920ce1ac495984ef12a201bc8a492de91c3075c0ef970b13f625444708a82999b156c314959f27751e763ce87031be61ceca4495930e6a34644d38e6f152a0d0446488cb2aae297c2c385792b7a18649338d390dca181c2fd8601199a3d5400a8212999b2a5418c90d302ee3fac0ac91f31eee12542228a7914da33343168a129a731cd47378a950f3a1c0c6f98d19134e564c2bc8d39063205dc9c9815d1aaa2a2a69cc73511921e74465955714be1c0c6f9873b291256f430c92672b2634644d38e6f152a0d042bc94b11aaa2a2c290860b1a7135561a081430d763552737c79d0e6a2324465955725ee297a6a7c3552a9a4c5242ad54d20311e766f987351a32269caab8a5f2b261cec1518a4f05361e7442a815d1516050c6a74855ad661bdc39a8a4f1192232c2da88551cde3f444fd4e6f85360e8c1e88e6e9fa31cd446488cb2d66284c39d81d703a62a444a8855509be01bcb068e750f4629e43c883d702124b0c5c5c0d915051e7639a873b0546293cac9829b1a32269c54a8b8b0de2059c2bc8feb028256643ce87c5074241225c5c9a7149e0c9c0ae836717162a2a6f9c7352b2634644d3838b2aae297c1db8a4f077227ec0d4829b064e45743d6908105ea08345094d198e6a555c52f95930e76073c4fd8d19076e0a8c527936d152a0d7c6f98a129a33555c39a8a5f119623247e881cf13f6564c68c8a9526da293a7e8c73b2d6642d471e86469a331cd4aab8a5f03b215e40e788c91196564c39d870306a63f44a8e900f2cc22a547f586e515161aec4a889fb1fd20e9c68c55eb8bfa17ec82f55e39f2e460aae0c17b063e567617b81ca90ab162c2bc87250e52183442a559986824e72ac9c735147956261d381baaac701ccb9755578e6a54325f9c61d17e555560e283bcaaa31bdc884954d8bf61ca2a6cc5b52cbe2e7ca6c553d93ca0744507551d82e652c40cf8318aa075ab40f054e99f6e) (ReplayFast.packedGroup 6 0x2bec974881b151a3e5cae15361950e26842aa959d223e29cc9b7936114924eecb07881b22822a329b0d36f13425674b4a8a870aaa4d845468a87223e29cc89f93baa6c30ed437d93612b7a162ca96536f950e268488f8a730b2656744fa92e91a922a34524936f2f9d5f4626a894aaf9715dcae9c5870ea54b5eb0692d710715676543959d13b2447c5398a8b2776206c7cb903f2b8644ec54655c3a41a432c4fa927d1491567654389d91512447c53986552776206c40f8821207e1fdc41b959d2fae2922aced11f14e6134c89d8a8d2ba656f29a4d349107155360d4873307565532a96c35b02f6567418e508ba11643dc91652c78c1a1ca288fd5c303ba2684ae1845d223e077c963894b0b3e3d649f285c714ce29f425b807110f2035ca964e739ce659bc94757c386b6564a3bfc627080a1dfabe0c9f51492299c0d483a303755e9e1ad83cd2b255c0e1a69598ad770e8c93e82990f594d3e26e934eab9b26844fa9461151124062cf8900ab87117488f8a86a80b06a4b8152c7950e075c4fa511f94e6447cae68a49258e570c52c96bb15121bc41978553280a5f0c38b57998aa65e62b5dc37b15162474be955c3a58e573452481cf13ea5aec5448553208e570ab5dd11f2b9a292496381cf13ea0d7cbd38a8b2f8a24749488a231ce628dc35596baaf4f1654b1695c383b2252a963c9a1258e5734524816713ea0e8c0d481b51f2e206c2aa911f1a922b2c1f18a8b14ce131cbe28a7d14463d7cae4823301a619e4ae152c7ab9a29249638a59071a5e9c41387dd221e2832bd3c5551e622b2c1f197a712954b1eae68a49223e483454597d50b2a137c9638a0cac1f48345458595077222e445d86f72b264d841ad976114ce1364b0755cdab9a2964be889f52f822a248a98a0caf83573452c97c1223e22ec1bd97cb15155f46be881cd2f815f46ae685b91296079cae68a5909be447cbe88a892cfe208441b8a0d2ada19e41bd92530e6a2a2abe8d11f07765734be88a58af83573452c89a12f825e144fa57c1af82573452c89a1223e5f645448347071e0f243ed905d2cfe2b2cbd3c4c72f4e299abecc3bb2fa3464cbe857c1ab9a16e40f455cdafb2252c0ec97c113ea06a488f90cb151657344d0536f876e0d549b757d9af8227d488f90cb2c5e2a2abe0c1d312965f740bd911f21962a2c3818f31103e1eecbe08a8906fe28dc1a6976504164bac50657c182f60edc38196b306aa3f84bb2858b2b39447ebec89a1223e2a3439997df14b20e4c89d8869207e4174be081cd12955f0626f97c11bfa29f429191f0afbf447cbec97dd839e2682becca8d2fb25e7c4a557d9951a5f6452c83930e6619f4900834314195f660e9911eafab074c4a5511f951a27d40d497d92fb6252c0ec8a59223e3d3454584c72fa95f6e71b881b1bfa149c292919eafb327d455b89a0afaf56ac50657d586f229f4ac28a22afa70ddc51b57d186f62a2abe7c3811445406e1ab901aad5f1dc47dc96aeaf9b169ca3257cb8b4e597c1ab9291252a442430686c30cbe5192be4c5790b0e123ab16c4df2c5a49f2be3d65f174e4bdaaecc6ef2bb143f639a90fcaf8b169c3359464af8718a450657c189be1e3440d88312c8a4c9453397bf8b1e5842823d2f1208e37f2bdec6e5251d5eee06f86ea9ccf031473357b9872a0834195910f0faa1f6c3e2905d21e616fabdbc5ff0c121c9abdacd3f0476516a965c2bf059a4b2abd9c4b501f55ec610683331c095ebe0458c62af5b440c29895d8af571bdc3bb512b817644aabd4c47f04e15016a028850af370e6419685552f355e9e84d8a7caf4b4e946fe57a389be4a92bd0c3b92b255e7e89f8f30af3b4c2c394579b95ce0f2495ac56125695e6685c8dfcaf1f02048c3578583020f1c43d56db8a4e1ec48294ae7a07a0cb48ab4ae195c22b9a619c21d1865536e9f796728feb19ec397859b0caa1134b6d87f510ae536a2b1c55900ea158a254c67f281d028e03285350b1a12a405141598042003c0cf8158af072d5c23f91b4aeff544c517574d992609a44ff568d808a5a32ba3caa51435227e0f681f115fa09ac44f4df39be62662b93d01d0ea12b4656889c6a4bb381476e822318c52beeb4d85be95a326c419c833713712b3eb5388a2938f26c44e3925d15f52b365688acd099a2b3ab52c23f26022bf26a9c2ad057e354a723d6a51c6909d67238d1304ea381271ccd9f2e4e38e4743972f843237c2b95cd9f2e4f31541128e869aff0f6c1ee84ad01f52bf657e8d9b049235fa57ec24f15f95c2e4fb80df14fd5c2604d823b1eea1d52067c09b019d583eb078a0ca6674ccc1024cdb8b2e336ab72c3a907422942b71c8112cde1d52b64c5a50e6e1b243a956b1801e00840ad944ea7e700749f94ac3874e0ea456156a5848e330a067c03b019d5a8e2809708a873175c382943882bf003c010815ead3341e43925685899e0f84235566b8aa616f2104c5a5235e082492545218b4a1482b32c20920bd598e37d87289fcb02b4519427b9c6a09ec75942b18c7e3f92157c2af056234f2b30c01b001a031a9eac00b27a9595e8cc8238a5b3182496c56538a7214dc18c5649874e27f23fcc44d0ff14d6e69c966b26b5590e16e93e29c9f0edc727563d89be0e9cad7562f9e66240e26f8902a1b3137c86c8f30ac3b3d24829560989be))) (q (ReplayFast.packedGroup 6 0x3de29cdc03b291d47269cd91c8ab4f569c530583581b2295ab41c38f074229026bbc38f30692cde33e983e96671934b4147859aee2ccc2678b3681c31e140704987899e261a59cc67d0cfe2ce2c22c0d501be25224dbc9b71349610e330901c92b32564313895aa65f050c2a7932eb08319ec540583f8cfe2a12c1ed2bd149960ee96e913ab07319142b2983781a208f27ffcfff0b1960d61d48a60b067250c06b8a56b063297435b8a58b05f0dec53c47e9889a1fa2c16c67d12a560ae33e89a895db2bb41cb865914f12bb632b8aeca9bf06a4a6f48418aca2102941c64d0e7d1fa62d787e90f561ff49415811847e1d5c7ba8afc852708fc149573f80765cfa7d4c23f301616748da8901024a04bc5a0c23f1f5127861d98b41116d277635e89dd13c13ea6b398c932abe3ea232dc65b19d558d67db9084a9236044b1a43b187625242a92c5012a494c5e1da9316b053156cc13c62921ad60961f39556adeb1bec36896f4adef1144b7b48a1875222823fac4bd0fe9476627191d8a2d70ccc8b5582382fa517ac10c6f1065e1c5ac0fc0fb01d637b2167c14b053a472a066c0cd0b460b3ac0ed2c104e1606e2d190dcb03357ac31a529780164a5a4f1c32f2f31272e4f1837f139544961a29124b02f1bc41978712a4071374901529788aa4a5a3bfc4cb0efd603ec0787aeb02b189c7555805a2a26012908d2110845604e22895b119951d7625d875c95a30f1c56854e98b4e53a2aabc0c32aad273e1e389ce9a9f1bec6a757658e065d926d3c5391b4d4c4e015931295ab119c56a524d8dea493242ac54510a929660d98a58ad97046c8624dab9b560a8a0c1c55703052f765ee96ca9b4313746d0571f873a5c7ab7fc54f2dfd56ce29f95b2aed75dac3a855b780da56da8f3c4c523cd54967969524b0234ebc134580f9002481aa2cc17328b160363138557084d602e8d7887c957b035406c8abca2af455c8de58098672061aad8c5b30e0a56c2486c4c90d022432903c44d240d5ece1ed83dd2f65601e1c783c8b00b3cf486856f59fc6479402596f4ad9b0c1cb6656f5a36a1c8c0f084f12371493e91d86d121d635c4b7a872b02a6493c8dc51198dee32ac88c52ad9ef65b3236acd7107b243ac36885a50a0216d437b92910e6a4ab488486d50e4618fc811905b249a1794ad281951ef6415a903c4b9240d40661ae86d92031596e0a98926a0334064b2d4ae787322b9abb8c5012ee15ffe03783430319596e36c81552de20d74bbc97070ee61caa821d04312d94dde25d97ff26ed538634680d929c1451e2d1965a82af1b640ab95eb3005404619690892022451a450c6811142364aa3cc681121651e2c01c6fb06a21c9ac00c5012abe3ed2bffd2850b8142ae39a90aa9607131c5814eb9897a3ae2bfec4af01f5567632a959caff71bec1a89008984f198c613564189de5902bfccfb30cdd5fde3588894a4471ac49115107899a441abfad6c106395fce2c281caafe311d40664de3976652a46f156d78df65b5abf7d6c106354aa62d392a8a0cb169c83252379c36124424983e9246d5fb627191d6ad83151c30e96c0a3c3478435157eb8cfa40ea7e7c7251f9e1ca2bf4c6e51fc14aee3b8838b25754e8633c93a0afcf18ac2154e1b8cd2386a967d2cf0d455f961ca910e8f4b101425c87a4af77130cbdd57e38b3e138c8c056afaed205ec1dd870316f61864b5757e181d64d0c8364b7b8e060eec5bd57df8c1a4eac7dd57dda312198485d57d988ea12042c657d784d65a3413657d584d6533413657d38b4251923a7ccab0b421b3c3a745dd8bae1772be8c20d1be15366a6c928eaf9f41c494757c7a046160c81650fd8b4243f26c7c0d91b1d17762ee868aaf8303acaf850fb81d643eab4ac62b0d41158e2618562aca319fc9fe52bb81be4aeab07c5a125221cd43698e0b20ae1d3aae6c4d30d415676269869eab130e6440352ef8cfe0364b94516b841a43ccad5406b81ce01aa24fc67f0996036434f849f020e19448b5511f8c52440c2988b2a882b0eec0bd870309da3f84bb4858b082a4a9a3f9c56300ea1e063c087f2836706cc88f81cf13e9447eac492ef149206cc0ec911f12954bbe0d981d92b3a252a88fd2ef0366447c53981dd2cda2a1aae1c6552bd956760d981dd2f8e2a1cbed8a8cab135624ace894aab5f154c823559dab3a2a229b0c867106e4d82aced11f14e6135c0d983a72b5e0774543558983b206caa96c0812a014ece3148faca59f1884bc75039a76609aa57dd6512cd922ee967885683672bec0eb952d12962bec0d985a1134227d40b2911f14e606a445d8a8d219600d41c597c129a253ac53e48bb93ea54b44a58afb036616844d08165117222ec57887ad09421e8453e94eb14ce15640389039146e5ae4ae645298e5e0ecc2ad8349295906ce545952d13ea252c0d48731223e29cc2cd89a10a5229f40b28afb09ae562453394eb09ce10242bb84af01a606cc3d78791288249640369422ab1327d44d081a92b1154b60ef8afa901b1bdc655880ca8a333ac1248cb2a7af514427c536f825e048c67053618cfa2d6a57dca871342155488f8a730b2656749b08a8b15f64834546873326de29249eb86f3268a074cbe8536fa41a2a341aa83b52272057451b83a91ab60afc7674afba6c22a2c54389a10aaa447c539859313ea) (q (ReplayFast.packedGroup 6 0xccc10697511c09635e02e81a4ae0b1c94b828750b1ab20a41608d56a9c355dc2df4abf81fa03dca708abea4d301cc934552d9ebe54b2ab0c6292ac136aebb58daab1a75e4c36a58d18d7e330ac67c5d90bbe1a246bf57e780e65f9a86fd0df2111243606c890cb19b05541ae944ea38b05541ae86d92de25de48e257d1a9525f42886c1f3221940e681c82709fa700947e9806ab19716ec26c862b2aed632622794cd0ea1631e2a99826b18b15249e254878d263a827fac243205a3fd4a438634858f52dc7db8049058d33466078cd10456339a8c8c6f92321630e10582fab15f3d14153589ba8b65c2469f50d980de4362c37c6fb315e0c72867c5a721f614d4867586389b2189c9e9581d9f566072956c5fd25595b5e1e88d3ead17339c668870d19dd576e905912d044637c2a7ac3d303a60a42a40c3b916f6520417347d180b21f4204cc09931354f6622a95da93bb0114c37454b8a9653d24e2c50913b905e693b817890b712e442d42fb866a0bea4e1c9c31389119607e8464815f009c057539bb0c63eaa1fbc6db07ed0436086939a9b4f0d5cb6b4209a146082229fc53f1b4d49962449264a49b1cdc926535bad164d6a3f9c5590fe52fce9a08bf2a21714f49ec424b8df2442a05ac24b01695cb61ab972ca6ef164c9bb40a38a76028aa31c66b28c64e0286fd0df2cf51c2e33e9724846b169c7cf8811046908de06f870a846b08dc11a93ef014a12542e6800b2d460ffa94ed29d092963062a4855513415d1654b8a892e8a29321fbc3f70a4162fe89d8a9680af015c234539d8cf25da215dd39d24163cd415d58bda8c227dac5dc54912956296c5289a6b173155489f9518a1db0d2487658b78c521002116c62b00ea08b2c5ac12f2542072a757d03513d5351e6a38e990a1a3abac59c6d725f962c65278a132c2a2542c57c5012d8162b610682331bbd62ae84d8a5697fb131c33f8bfcb15301d452958a78db2600a428c6570d391ef63de8850b037419c4cd561d83620792ab5c6b10d6e606c0d9556186663b72a8ec4dd00e21fdc8a587a1030636829aac5cb26a950a64f7927d1485216e1f0859710b549867518e9b08c6330a92ad51d06560cbc5085225869e05cc0a8807f0349487e14a8e9a837706a40dd51e78672265419189968f030d0c03a8780a20b0504875956a8f0315643c095609837156460d465b815a196a853c21d18750ce619683391459216e202885a9837165c0a183e1214e4412585c9f32dba27f2580d8a7134d035e58080d716151c2ebdd9247230516ae33f91148acf18ac4c844c58c56306a06bc405098a16ac2ad816501ae49848f3921f0e16159a7ccd25524492c6631494f680bf017c7bf487990f23e6458c4f8380b6017c7c15021870628da5a2c14b28512c66265902093af275c33d8b44938b271458c5111ac3a41122b1c62b2222158ac53ca99314b51844fd48a1952e0eac4fc417f8e662282030c06102fd52b61d294aca56f4adcad5582396de608ab70c77f14ad0bee37882faa02755948099602a7b719ec4cf47ef86ae1fba989c0df1d712d16b70883093af19ec2658b448e7f17542eb873e936b041464349838fbe26d249ac93500de01cc4eb4935930601d449a4adf94d601d44d249b995be26e2015c02b045210849ed9312a7a309747d147d182f605cca2080828c3718fc3e8405da7a2186c02e937127960d54394430b86120c2ac51c43725194cce322825d0c0a4ccac50d6b72f9d627e2a08caab13b141439d96990ee10b0e08682c2b13759840d757fda89e4132b4cc5b50ed6622a597d01d2d311e165978784840f00fc103527787b60f74bfe4193887a010431b9277032640b2ae9c5a72ba6276abb5c6c32ed55ade30096b6afbb199cbee58998c9623bac4bc43f22f16256b7493e6a75b4eb4ade8812add3184c9b880692dd1624e91e868d1ebe3ef2b9ec0092e79624611f823892df0bbc4b7588f823a4de2c46c09b04b64c3ac45c58d014a1a3ac44c01f0d1d621e20b84fcb10b1834c234f6380b63d8a8b6c03f28e12cb638d916d1659620e1e88294b103495c3aa587f9f6e1b7c94347598af21d6292bc57924ad61f6648823ca54315ec95053b5a76a483a3b3cf6d0c2a1d9c34356e980ce5ba2907c60d0d1a1a2491e8649241e3ef2232c4dd08c927564d88ad1067a2752107c211041e172c0048204b0f759bc3b7526b8c9649aac3cca13041a293aa00d47128025f52c3bc1970a8d61d63258f7916de08f2357c2d10d5d61ce009800b011160de0539836b0e360c452f586fa7da0804102835b0dae1caac36c23f046d43fe87f8728b0d717fc7dd57318b6e5cc2348d1eb039502de30a8690816705f418d40018166000405b58698e461bec1b058678a6e160c3b7586594aa294c52b87eb14b1618e94384392369618602d8082965b021c596808ab0bf01c459a4d378c2634dac2ec41707f9616e07e80f0b0b30ed41e94797887e45820a3c797028d615e0d181e8b0ab00ac9499312b0a710e47d5585192fe4eea185c30b0a8d4ea601d8121275125f626f897cb09f18141318b8e81630244058584d88c64b8e97180b681630404058584b825e0a428b0c60d22c125f6269897c8163106c23185eb016125f626c897ca4cb180c9325849927626440388a069a6f1c7c69b40af812203fc0575847894e) (ReplayFast.packedGroup 6 0x2c36549895314a226a473a961514f61644335964b03652ba62aa975720fa37f2151c3d1054525ae5748ec08ecb1bbc8a142a387d6065419082a312d616840eb8b0d152e22844a789f9134a1ccc0b28af100de1eb43d987a110d60634857852514d61d94a759840961b0a8c0ca896b07d6075c2d08321161a0f347a2901700de156ca308c550c52022c61c94eb13e5405e4c783ab1d253d164d489fd00de21e462a8a851cf353ac0454b0d927e24a44a989390ab62c624b5c2a306ce065480b83b5161a253c4d28a8f02f643640698e931e8a072c1b6896b1f3a39e2586c19507d60a8c80b836702f60c84586894d13462a4c2ad86291d562f1461c93e12b6229fa586c3b507d60c849d68b0d135201bc31484df18aa3aacc4b8ea2a75b631c4a951438aa618a48a18dfca02f0a8c0f14b119252518449c42a387d60654190835303ba0f340cf81cf1622405c2d296c90a360a8c7db96a7127e28e44f495af14594e5ec1e8a96962306cc58889f714964af45494b118b225d149b18b10a69b5f1439a85b50a021694a929465307252421f5d74f032b0f440ca424593fa27a447d89ea832b06541f5835506b616c46368df1041a09121f5c3d107d54bae1068a50a36f56a44cb517fab320d9a3bdd17f13d627f449c898f21124d943bd517fa1e2518495e8996a1e3254c52889a902d646da80bca4d279227e23c7c3a3035246a49a686b10d6e05047f181b287d70fac1a69017079a3a4c1d4878ea02f0fac80b83cd1d25405e0ca835906de0db471a8e79275a0b44b508f592bbd38b61d583a513d51e3e0318a5087d7065471683532b32075c190933b22fe1e3c4fd89e913f227f42ad83ea9feb0ea44a94e2d8b622f14be8824480c70e84031419587a20652681cf3120fa5eb2590ca99149e28f447d89a695ff15549e24917ac2a26a20cac195122e0d541a9834d06422a4451c89a3151e156cacc83eb1525245e1aa8353069a245c1da83b715fd245e1aa834d2e06245c54c8b0d87523a4a48bc59506fe28ec86a8a3e80c7083403142b7856e37c2031cde510262ddc0318e2d1d1e09f468142df92a2254c3e58928848b0914527427b8742292a122c37f145906560ca827b048a0f3416f97c3058d0b7e3588321129a292c54789a3041a3e243de92ea848b09ec0ca835906be5a1c3718ff31cf23aac314824484f7065413d82df079a0c84590835b2d0e39e41b68e9285bf0d641af86e3042237c4c3c837f122d09ee0ca832104f6078c1dc97c32ea60d9c56082df05ba577cb128df12d42087480398ea84f70d641af96870dc608440e783cd06b20c84c6f90f1056a39e20cac19504f62c34163ca931522292c3e589a284f70f340ca8b0d06422c841ad8e93058e204c5bb827a858f3ad46f898790e8a3ac47fa947b05460b1a7fac6631fea3edc24496a930fa09a27fad55d036605744924b2195824d8c2a994730b2a2c42586c35906be2c34b4b8a94961b3ad415b8df130f21ae448b42b790262ddc0318e351d6609f46864195879a5f0c0ca82b72ea60d9c74996a105a20b1e1b68e78856f0d640e786e529aa637c9cb8eb5056e39e20cad7c3032a0b1c8338639161a2a3c31498e0961b5f0c1639067161a0bc4560ca950b2a2b02586d7c320ce18e4c7042c7af8606cc1638eb51d262c3435b8a8e961b0e8459042c783665f0c1908591058e2b06c7789a4858f06cc2c898b10d6e639431098ea832b5f0c2da832106b21b94a6a81950ee206640d181cf0a6e1bb4b548ac1202e56b458698e8832b14042d1906b029a0b1c0d081951fe963de25784b1081e4002c0ec04b3039637e51698df13d15b6e16d9068a37f27945088991237e2852a35c93b14062854bd18a0ea863102c20784f6a26f1d44b3a8270a053285449d89e5142644dc508478f82ca1e3c54c946b15291e3e1909029036646d425b816500de0354084878d0f1e3e5c3d0905322062a5a814c165205245f41d98a3ea2ff24fc4a78953127245fc4a8533b932a24a44d289a7131e26a4a1883b310d25b6c99d4c6d84224f9ca5485cb0df259a43914c1d990631b42868c1cad533154b548d9ead4337c46cf96a9043a31547558c9126f25a82bd4c47d2f5163d613f8938a2fb28f451d917d147d63ce53d8655153163c664894c499df33ac3a28cee8ef71dec88158ef949a58544a74d0b8dde342a8b6d16d1b3d638e1bf8a3ea51721a482247cb90720ebc3e5928aa8e7293c4a88a9925ae269a57fcaff151e0c8454a894f13f2638c4d24aff86422bfc4d18a3913ee2a44549917f8ab651ca57fc32122fe27f44c789e913f61bbc57f517fa2fe2a64b6989a6a2ff1654a90881b207e50c44d4917f12a52c7e2698a7695c7253c4fc964715012b06c778ae31582637c58f58ef83661644526894f2c5a27e2c58d8b1134d63b652589a3293e2532c75c1b30a9a3cd440f87f7225e1c4435b8a4ea1c3292cad489f6a02f06cc80b8a2d13d2438449f58e98c523c72c73c4c709be2522c72c6291d51638e2ca917f80de45fac70c3d11d5557ce2ca895eaa93166c3a45213931e57cc4d34affaa92342a569d2131bd909461288ad30c562bfac6fc20d075a38328bfc55502ca45fc9c658dd891a08ec2474f7182aa51640b985010b6a1c0c7278f710c3a084ac6dc3b72b2548de1f390672c8213bc3629236b1b3)))) (q (q (ReplayFast.packedGroup 6 0x54844108837103e452c3fb881b1f2e154c2ca84df0c52257c35186a10caa19e41bf81a9148a28b4ab5870f212614c452192d12b92291a79cc941129a57cc4a74529927225444a989290a52253a797d13b13f93bd649c8951129a4cdc4a94ef186920cf451d4e078666083484483af17365c844324d4994a21cbc4a0936513d642748294d41875e19f486f4d0b89be165495244198692106267cc7a12f592b065608a8e9873284c2ca946a8f87193c3e196f2967b13748b748f38e5e24e44a0894d0de642442ca867d11e6219c4a287c1106e59ecace80d3308a3d7c4a34b218766035433e904510ce21a43e0905d0f6259ec52584df2b7d2c2e4a98a5115260d9c4fe4b01951e2a544fc9337152d24467e889fd09be221a481c9fb13fa18a433e908a91f727ec4fb8595127227ac4fb862909be3e1a472c9f113f62c2c49c48a18d1a611450a983f25d633e243cc6611e7a41e4b2c478f9de21d1477a477baeaa56a220ccf312286207c298946887d71ae496d4367920649f21afc7350ea61ac41af8a452b3627aa1afd36d0de235044f84159934a26744cb898f0aa64eec8748f3880c705640ef8062831b18e488e406382b20c841af806306a60d541d2818d1526268c1b38a8e874b285450881d3048b2644a3089e4831b05640e9824506be018c1a98355069a0e94190815907d635142008a3b13f222840d492e902ca42dc83996ff0b2606340a081b314ee401c56f44018dde18a438b94bf108a213c81f905d11024eec4f9958513e10fae4c78995134a154c58c43a5864228fc4fe8a97135248fc0d985a5234629bc1b9884f167a1ac49ca963524950dce2a9905d1ff24eecae393c114f50a8eb099073109e0b3459e406386be018c1ac835b0546283c5258a93134662dc54742a386be018c1ad835906420a8c5018a51132e29341b3cd45304d0a8e0ac824506be018c1ad8359054628544c88a1121123514200932b10d20bc4358905d2776282433580c309de1d64aea42a3848a0d7c031835b06b20c841518d45269205641ad828d152e56ac427905d277629ec33580c31cce44da0cac1951e9662dc4fc419593fa2a5c0d483a3256e4572031c35f02b2018c50a8a03140223ec0ec899080c70564122828d00c628b40ca8367132e05d409a814302ba352a031c159051a0d7c0e98062856f083415b4063878a018a1afd74f04890bee9d189e8858f0b1c50742a3987226a2122c15903a609141a6907706b60d640ac828d0546269c5488a4f152a27ec93e83a30f5a42dc3fb90813186576a151c35b069a0d6417d8a8f1346351452582a321c10bee1ad834d06b20d7c6a282fb2a7e27aa17dc35b1a9227e41d0820d05460bea1afc98f134a154c4cb91b705471f1442295aa848b0a8c122837306be0d5459083a51402265451687cb147d0e961aa835f06e60dfc590437387725f0a122c2a306be0d541b98b211eaa091451c8419149509167aa82450b2a4ba4c714373af4e0a8e0ac81d3032a0a8c54a8a8f13f216548bf92e9152d0a8e0ca82a306e62a4451c8a93134627dc6858e3710890dce580859506fe28fc97489e8854745fc0cac1d902b30fac0ac82a3032a280c1aa8a112e06285437781d728922792151c15912760fac151877b06b6284437885a103ba26440b383212e9e28541d2908908022194433886905e2420440087b11eb253ac17c81d71412282c1b995bb13c91dee151815907d607744c882ed11362274500836702ea2bac2a78a1503ae3d3c4f242a382b20fac0ee8a1305460d6c508832103ae26442ad878f13c906560ca8a02883323ec54943eb88320fac0ac877b1276283c50190cb2f3e28523bdc41907d6056449d8a0f0aaa3cc4823881b13ca40fc9069089142910661f58159127626441ac8195064228044c88a0f14060d7c26f8a110aa61bc482389e5241a28541d293270e664d1420c86b10d76164c50381b320ce28221f5c1590ef60c841f5834d06b624ec44c8a13141e280c5088d452a42165426f81670de246c440d881d26724f4c79792f903661f9c35a86b30c420bc4311806d2aa649e402bca0907be195402b43eb82b20faa3bdc3eb06b226421f5ca1305470dfc500419586a626420acc19507d605641ad834d06b25d3c70382a30ef63d1452683a510f2075c4fc487980de16841ad832111ca21e40d98a81236a55d448894eb09c61c548944f45864260a23bdc9a503ae1dea151c2a31251381e0ca815907d65d3c1ad834d06b22a5c87881d713f90fae0ac819506b60d341ac83212e9e2c3461c82a31a8a4b5c52683eb149535162aa855b151d30e639989a3134a265c2a994ac961b2a4c4a98a9707d74d8c8a142a3929e62dc4a04159832a0c841f582a306aa0d7c09a81b302ba05641e683d103ae2c347168c391a8a24fc47289e89a8b38b40a18d44987338b44ca8997131e1bcc14d936a961b29444d489fd220a0e8c6a241358a0216943688d7121d65b242e4813482b30f440ac41758e8206ccbcb85010b4a1b446b890eb2d9204d63a98751272656940258f3d0afa19ac9608135232105660ca83eb05460d541af8b0d0e82078c2db8c3903665e5c28085a50da235c487596c90ea24e4c7db81591eca381c79e8175271e40b41214c398a12057461c854f1e8a24fc96b8a2c9e8b050c6a54c39934624a44cb85912f45) (q (ReplayFast.packedGroup 6 0x24466a994a31aad240e6018be30a1a2e1a472c93f147e28ec9a78a30913325044a98aff12510b96175813905c91ace98d8a9284f71654488405784f6015c5094623925a25a44b3946112a9015e31181d703ba015c13d889b127622744c889e502ca1acc97b911114291ace31181d704f607744c880572052075c4f2893b076e46ec2bc95bd01aa0e9c8a68d1a8c4709ec03180570c46520450a8a0f039e2644bcf893a8c4709ec50789e52c5e24ea02bc27b1426015c0eb88e504f6280c4f2893b01aa4bc43d788010f224fe45038f591412135ca699259141601b4273943f1ec253bc8da94412841015e472818103c609ec5018a0f00ae284461c889d1136018c1dc900d2ec2022cc2483a118cd015e49d84df294a207c3d087f7103a1f9c40d85950aaa059c44c818123620cd4378920b03163cdc9d8912d036661240a086b10d6a1acc311831700ae147a472c27b11ca07744c848e584f6264449d8a03141e073c2ca962d13c92236a009372911326944cb877b131d1d9636c90090e561be4bb6452983ae07746318ee301163244a628f610d190fae37c9628862b018c1e942df93fa223454b42c792a62c444a7427b85be075c0ee85b1058e09ec0318ad307d614a437d93152ff61ca46a796b1062a0f3c5e28e872dd22224b978c551b3e32440fe82d701650c561f582c700c609ec16f8529262a353c37d872903ae07743b288e500de240c48b94411fce4c8418a8c3b18c60b5c4dfc2191859245e33e83a91de64ed4633490393fa03541d38c6731e2346a472c93912a24b844a947659252269c4d4898f0e5e5012294c1dd03ae14a43b288e5152e27e41d9816501aa06e43d8928b1529239603781d703ba0d2447298f118c51d964d4898f263626921f5c2df03ae0774163827b00c61d9448183eb1532269c4fd8a3d00de03541d9833d1a2263c462d490383ae07742d883cf178a3a1c48186fb262a1ca46a796e911125cbc8b68c5492073bc448143eb80c609ec16f85b1058e0fac37d93150e52353cb3496e9062a1aa4a4443eb8eca075c0ee83eb120601bc48b944126423bc4631491783ba075c481876511ca27e451d83b301aa0cf468848e580de075c0ee83491a26318c0458f591ec261144724903932a269419f933a87d7272c4fe8a3f152e05941f5476583ae077449c8953125224fc1d9833d0b0b51747434367a8aa27a216fc36705be018c163890303c60ed40bd85850eca1bec18e805d1345240e0f183b50b6e05ec2c2876530de4c440d9405d80de0ea402e8c668ecb240c4d38a91152a0d243b249039206268c33e8a8f1a8a0d24314922d0dde42fa481c59521aa5e7c4d2458592a22534c5c892886cf0b1c16f81e3076a09ec03189a912a62a6454985550b2a546440f87a1135205ec2db90d92f5a034c54b81cb0df61614bfa42df80c609ec16381cf05be3bd40b98367079e240c37d96d92266406c6a7831d21324dc416c95729207245c4fb89f909be240a48bc91710aa2a5433e8e3709be20c4ab649178cfa2a3c1d986291de623ceb678eee90ab512c40d87c989be52921b3c1cf1dea0d9c37d8173178e2f14899901b1a9e092cbf7854705b2628c31b47c7863a0eb65db8bb52d810d9e1e9838b06ce1ccc90a886920ba1ec479989f72a4227ea16fc27b12a6073c4fe8a932c5e2a62163c27b058e075c0ee82df149e35244cb42df85be0eb437992130f961f244fd43ad935227f49758331075a4bc43d687a1210243ccb0642c78f8e09ec16389170b2a23cc5288941132e19f49e18f3121b2632c523882101a6290c41b8f5f10a923ce4798d0b05bd245e4d3855528e523ce4a98a990b2a245a42acb5b14891f1e0e7827b0f8e215447989f713d6342c4fd48f39642293c06a8d4090ab1f1c4a898f511e51f1e5858a9884f7018c13d83b70e065bec3e381d723760774ade85790cf22ba42e390c5137e215439492f71f7a139c07d49bf937e2b048ff89f895d346ec2c187030b6a5b04bb24ac182c6171c56084b72ad92b06418883b1f2e3fe48818f33131d26fe49c8929129e0d244afc3a71d9d1f1e13d80630f8e23eea4081e28f8f09ec72795bd23763d042c180691729191e6e58edd044a31e21b3ca8f13f258bc54a427b80c609ec0ee81d70b6a0d9c37b91092ece1ca46f08647079e3a1c5e28e391112315401f98611659191eac998b32e1e5ac21b3c367079e3a1c3e383330692265a1b3c6472ea60d9c4f58a4d111a265a1b3d7b1134a27e419892e484f70d9c0f183b904f6254452789a715d22a4213dc06311f64034b5995930cf25c3c0d996b10b32257c525827b263a268a4afcf35103e1e844af89bf2eae22a4bb098cb148526fe44297613196266a4afc873128224a4bb08d19128923ee56098ed1e7254842ca95f3103e33e44cb4367839e0d9c4a88a4f13f62a4493e83a3035252747cb89bf1506206c0d996452cda29b453c8409200e0f9c270819d08851f1e15b8a4c8c8f24e44a087c7129d0d9e0e785b500c60d9c7ef90b51c7a4f9c4af83cf201a5acc47d873b117e22f4323495f9d0e38e45e2888918aa065c01f8b2c91f738f485a8fdf0dee073c80696b32b26160c39e860d1f7a5c3c34581b322e23cd40c8881b2ffa3e5c44b927d11510d9e1b38a4b13ee2a3c3e3c3330f8d0d9e79c88fb149a0d9c4fc48fb91f6) (ReplayFast.packedGroup 6 0x1d443aa86cf0b06092c8a848f390ee015c0c6806307a60f140e38ded039e19ac46c93810ea204d439c87370d9e4dcc0f685e507d61e6cc64954e91331e44085487780ae0634031920d219600d439a97c525221bdc0f183cf22b21aac39287291c7a4934811881710ee1d3444c84f91ffa6224bea4899a5221cd481186f722b231147fe8f792fa921de39a875511a63cf240bc01d001e032423746239352294451f83271d0d14a626f969b13d64a944fe42df83663cd440d8f9728964bc4528427f84fe075c02b82df03ba432c49489393076254a1d7c06329125ba4a41965285bf09fc0eb805703ba063403182df078a2b4cc7a83af0eca04d21d7c1dd08320ebc5ee441983ba5ac4b5c43af9d9e1aac0ae891112de3b0216fc5a103ba1bdcb3888d326ce1b44b438aeb02ba244443b427f80ae0634031827f0df60a142db9139076a0b1e0bd831d0632520cb604285ac9e252c865894d0b221aca13fc28504fe073c494894100ae483403183cf1fea4c7449d428584fe073c02b920d031a018c1e981c71bda0a143688d710b4a04d488687152d790a1602b827f241a073c4a5894d0b22226213fc93903c6015c0c68063050a2b4c13f86d110e25c12142c057006a27341c5894b12825e544a6427f9296254c4a092ff129906361d781d7031a27e41d7827f031a0b1c14282df02ca414c3d9886b22750b7e02b90cb152d0a160ee89a4831b015c031827f075e075c2d081dd219606341e7862308320b7c47982851d9e0d249a8934f0d1a53ac54e428583ae2ea40378817069214a464894c5050a344a479caa3102e39e455f42df80ae09fc86583af03ba075c031818d079e188c20c946100ae09fc86583af03ba075c031818d079e188c20c82df1429188e2d081dd0c4623cc2ad83491d9e0e9c49648f3925624dc1d393510c5223ca496c95d0cfa435c771895712b1205e0379786831b018c02b827f21960ebc0ee81d7031a205c4964957a9d61a32496d1bf0352279240bc3491d0d0b1e02b827f21960ebc0ee81d7058d06360c68419931e4c6c4d4418d8b4224ac49b892d0dde205caf394eb03190ebe1d781cf083226944a7827f00ae2a3c865979f152d24c633e83a91d1d229e80086890cc209aa20cc8a704fe106402b90cb0ab6283c1a48930926745449cc49319526609c50748a7875e10640e789a2883309fc1d78057039e432c49888a71e62206c81f913b2196106450a48a78aa6229c4d4493180ae432c4a990d52276164c2c88869128e06cc82e866b2cfe2b2c25b98e72dee2512497cff313be0baa436cfb7275e51c482f43678dde154c6fe881b207e21b461c836690db38dc4f246b392724ba44a943af80ae09fc865886d075e27dc359894c875f154c44483af114f57ec89d488992a658f44fe486d93f22a3c54b894f15f619f406a944b09be29dc571878d103620c42d381072c8a02acaeb8a6a8ef74ebc8f98270875f154c02b89391c6e206c79a967f27764f1c56581b3096e639c4a3858f128a0f9c3358f5684ff09fc1d7877b03ae27aa3bdc3af12ce1dec4a0899700ae4834528979f1495161684a8e3a875f21b413f896700c622240eb83af135a2b142c2833115410ebe02b81d70b42018c4978335114e24c41d783c51d9d16161d7858492632afc97c94eb1575229e4ae83af211221943fb88a6925f075c4d78e071355229e2ad87a10532062c96589569113222443688a7129e2a3c2aa97a5152d229e444886d114e24bc498833500c624cc1e796d49267018c7434931a93e2b92497c889114e24c4444886d125d24c62ad97a4925f0cd45868a14914f259c444886d129a015c4a983af2a463cdc35887510cd622642c989469113259c4d28967125221b44d185531bfa206c8a089a890db09fc4b3805700c6483401a83cf131e27e419a8e868ef7259c0f1427f84fe259c3bd8997149a05945289363233d1dee13f896700ae5f1496985a111a651944a086511e66229c52287af2fba135c9d0427f8362259c031827f0ef60f145918ecf134a0cc4508477b80ae00d4be283cf25a616844699465129e06c44618a7701aa135cbee8d0d218a3a8a13fc1b112ce018c43683c504fe3fac95e877b137509fe0d883c504fe403c494486d8362259c02b886d25a659c435891a911122642436c057006a0e2cbe2816b0362078c2d0967111a65194358866703524db48d4892f10da24c436594d12fba4b0c49949cd80ae00d41e78c3a92cf259c0ee8a8f03ba073c52589f7129a4bc43d6908121c2283a4b3c9cd12ce073c5cd49cd80ae259c0e7806313f227acc6c89e492cf073c0ee89cd12ce3f724e6c0572f8a273261dd0a3269927364e68f331f2e206cb368c3b14ed27364a0894f128e154c4e64c39867e450a5cdc9f913d62e6c4fe496792ce30e45264967ab5e259a67cce3b0bae178c5974ccd8ab643b262ec4e12ded2e6e2a98b9b13c9316ebed8a969877137cb3f496782d62a5c54786f312ce5e8a61cca4b14a2241e71b84df120d2cd63158b34976f03541d98d1a976b4d8489d4b2da4664bc2590c33100de5eba588ce05187608946be4b0b9bfe3b4c1118c5c95d3195466693ba958306cc4fd89cba48a2a624b4ca99152a1bbc4a8931913f5259e2b092289083210411e45af8b5e537c5e741bb927e27a44ca81bb1461245e43f905b0579))) (q (ReplayFast.packedGroup 6 0x26545e78f971036513451f97c514650abe01a8a3e82ef0abc0bb86ef0a52015c0e982fb131e485c43287f7199a091217dc2af02ee14a402b827f03a6154c84194551c6e219c40d880127762674ac28245133e18a4263867b29965c8c4e086b127fa606c0d942af875205da14cc59107d505de29481770532015c13f81d3219626a44fe8bcf1f2e206ca268acb1e6a29ec537982503650a6602b827f02ee074c8659648832b5614505417780ae018c17d85290532074c15781950756420c0bb4195855e154c38489eb131e065412242af935227f45288429055d0a6629482fb04fe018c39a90ad036600d41c5920d1e6a206c40f8f9705460a645e789ea85f704d417d8529147e28b44ca98b714010bee294827f05f6169409a920d0e6a1d4c3588a2d13d246a44ca42fb8a520bec09a81b3104a28b217dc13504fe4834be28a332d360bec4ca42ad945a27a47a5899482b32adc4ca4135855609fc294815902ea04d40ae805700c6074c2c885490b7e635440d81431f2e0ebc151d0cb055a265a0acc52900ae05640e982a3062f269455b89f88547154c0ac86ef00ae074c29482a3062e0d0484f946113dd0c5e4c789b729ed0a8e2a9815900ae09fc0e9852905460d04b69840113c90a8e2a98057051a074c4c78e3710364eec4ce80c30b4e19ac13685652ebd05deac8898e82b314a413f805700c6056486581d313522a5c4fe923f068206cc2d291a314de0dcc42783a5247e06cc1a082ab05464b7c666838b0d621bb49c9939502ee0c620acc05703a614a413f83172f8a05641948341247e06cc2d2835e865327e453b8b1f2b890c5e294827f00ae26a454b8a51065248fc9b2832726c606cc18b85a514f64554ab4452983b2015a194ca5113fa2a5c537816b26c6154c1949863214215742c9884514f642f4ac28a8488cb030c2d19236885338b452883a313f90cc62aa939e84ff015c0e9827e856f01d4214427f80ae077c0ec827f13462a444fb82b725c22a4a15bc9a316fa015c146806307a60edc5258a0f041a0cc46f1427f80ae07641878057051a018c1e983b7071607640ef82b704fe293a15bc2b720ed106671b958e861f0fac2ca830e87d70ebc2aa85bf103640fc9668f2e875f263c97489a887130f9cb20430f861e269a1a5cc2704e10c3e4fd8ab715310b7e0ef8056858f11446d442af8aa60a643d6881f2a364672156d27d131d09fe757899684ef11944be8987130106ee37c92c6831b169c33594571265057e06a80d913e501862d2927280af015c0c6806302be16c403086fb22724c546a787290d8606ec1e783ae8377015c0c6806307a60e2c0af8061262a1b0cb2781dd227205746a790cb03ae16842d88ad304ee2444451893307d606ea13bc1f3061e520c125893280c3057c0eb8057031a018c15683cf006a2b4c0308765083101860c6815f03ae0ab402b83cf006a2b4c2d081dd00c604d40ae86ab249a09fc3678911114624cc37c83eb0e520d2c7de8611055e01843aa8259147e0ea413b8bdc80c3161c95384b51fd20182157c8a701ee2284558427f83ae015c1e7803515a60634157827e855b015c2d0806307a60f14be292912ce251944699295102e1834c21415f80ae0634031815f0df60ab41e7913905be078c2db82c686974c1c84c42dfa2721bec0b9901b1b4e0c7436194b131ad0ab60af887700c661640f1818d00ae406c3618d4f2266597c0b991390302018cc2c82ed04fe1c243a0823f078e2b4c0c2938105be13f423282ad1db20d2c3e687cf07110b7e0b9965f2266353c0c2901b0d8644e403183eb1e7a0b7c3aa42ad89fa119476c82ad057e3b14a588d5e85bf15d437d81730ae6151c899925f2fde5cb4a588437034906162c1857d205a45420afc057031a018c311815f0da64f7c88686670cc2098c67c415f8c460f3c43b827f00ae0634031815f039e04d40ae82df0d9e5a1c0c283eb0422244451f83a91ea10b7e395875105624f9c12c8263122e28fc1d48e0d04ef3bcc13b8e5282bf057c31183cf10ee09fc02b818d00c6235436886cf05be2b0c6db8af517b90b7e16f852891ab2b4c1e7827f00ae0634157c0630ea25c141319443122e23545db88fc82bf188c1e7887704fe015c0c680630cd64e043a887390e6e1b44367968702be073c0ae818507d61a24b1582af147e229e1d49350830b5a1c04588a712220ea47678d5b030a319a453c9a914a228fc5908adb1b6d057e33587510da24e040f18ad3114e23cc0f6815f055e228a479c6cf0da21ce42c3857d0b0619ac2d3915120f20fac125872909f6150c0b8816d0c1a12d4b5a94412539229e56987510d9e1b4439c85870b4e12342498fb7253e0fac8a886892886057caf782af11ea2aa446a949d11ed188e43b8057031a018c1e983c5038e37b447988170c464f7c3338661113341e49b3462380ae21dc0c6806307a60f140e78623125622643a6872b05625e3244cc92b0aee15d40318057031a09fc43b83d3078a073c09a862302ba23cc0e381c526820e2c3a89687122224b475184fd09f24f5c12591710cf2400445386ed0e3609b4943876324f202ac433806d113124b626f8a389257018c02b818d04fe21dc1e983c511e6205c0e38ded038a4d0449586670cc224b427e83eb165d24b66f6892d203a0fac2328ea2925b37b4b5e492b9bda) (q (ReplayFast.packedGroup 6 0x1c142ed85d9009e05cc2d285010e962f1c796950b0a8e5634209814d28563c9a052c66b04d2029433581730b4a1404828905f303a054ea85857d0ea5029602785a50e962f1c28081732b62029c38285db0bb2542c2a3858d2b1a104c05290cc809f05cc85185a50a02054cb2d804f275e43ac0f18277048a56c491d87851b860b7c1648d5e848b003c0a983f720a21b2400882450b4a24ca13bc24502a6414436483f70b4a004400789330a0205cc2d2804f2cb656c427a81db09ed078e28090a302e6003c00885a5051a4ebc0a983f706a6414436481e3048a3544875804f1da23ddcb2d827704860a1409789332b6213da142d5b718e109deb2d85a5009e0a140e881cd04ed0a162d28173051a0d4c14284b723990a160b9800f0022596c2d2815307ee41443648245009e076c2d285010f0a56c449942458b4a05cc1468353275e47ccb2d8741048a0e5c0ed82971681091600780112cb6054c1fb9051050a43ac2d2804f02e60a341a993af001a428c7ce8244850b1b242d287350e061dbc961880e848b5a9c5008a39147e28cc5178a3b1462164c2668d2283c71694027965b0b6616c40f141f78afa16943aa41e389ea1e145f741758da2406a0acc159190a094c67a4159849e0934646405d82ea015c02e834d055e01741a990cb02b20d5402b8a2b1326289ca3089e703a6015c0ac90cb145601741aa8a270dde27fc19091431279056602e834d02b20df45004159a19601741aa834d06420df451f98c71475042e02e834d06a6432c085837d02b1042e1be89e880bb01741da805729e9017602e90cb021607640fb81e3062e154c12286ef0c520ea41f592172a46164c2c88869199a1c3c4ce81b320ba1ac4565981a83c7017408581d903ee432c0f18a9683ef432c17d41e380ba432c08581d913520e9414c81b3142a0d2431485a5234629bc0f1906720d229ec0a0959f2899078e50a80570dbe4f8c51f81f72c49042e1d2805d2196078c085828511120ebc2a9873306ce428c0d985911e6a4ba440d881f104e208426f89e5207e452c3ca88372ada52cc440867913e227ccae4845124d227ba1d7c5530d66254c49c893b0b2218a40d994f7214624fa142c3af129d042e0f18173074a01742dc964f2266406c0d982850c421ac479a8829104e20840a08795106e069403684df2c12094c08541e38b72078a1d7cc5b13f10e9602b89e700ba432c51589ff25d21644511964f144e154ca30899321462c6450b4373849a091c6c6405d80ba52040ba837303660e944d38591259a27ea02ec17506e606cc2c88a9900ba435454a405d874a0dcc0ba8ac102f60ed454c86fb063a074c50989a700ba25421d2c1d902ea073c4fd837303665df44a843738802074c0ba8373074a0ebc2008429076e284c4d38a950692257c4fd442982ea2a5454c81d3314910060ba8373074a16e447d817506e60e944d38a13075e2a541a48a99262e25a21d7c1752ff60dca1d2c17503b23dc447581cf12d10dce02b82af94520df451e42ad84a63ac20bac38102ea015c0e989e703b20aba0bac17500ae0f1c156838106bf073c42942ad82ea06cc02b8381127a5df44f3427bace63fdc57e417582ea09ec1c0859500ae27fc02b81d3039e0ab21a0c2531e210ca6a6d8afc862b3e8c47f430fa35e599216fc63904a22b34786427b84f6015c1c089e7055f54fc4c942ad944e24f4681899284f7076413d8f712b3109ee0ba87410b722c0413d8ef48547195cada41778aaa15444cd417580ae05d40bb827f86fe285a0bbc657262a1cc413f81cf03a61654358874910ba41742ca817684ff05d4c6d827e851b054ca83427f82ea015c14682a302ea165402b82ad055e1ac41c38a3f117609fa157c2a3055a05d437d83550e4e18841c38a3f208a19f4433883710a10ab602b8a2b10aa076449e42a382ea015c14682a3070e05660ac8a3e8547264c55b8a2a851b279c1c389e884ff28fc50b865723f505de3e4938d125105d61aa81750b6e0ed40bd986e82eb1d04475970f061d04d6399856880c70ea4b24405784fe0b7c09a806302ea015c36993df221a199c33088bf1131015e13f82df026a2a3c02b81771496432c0e98a9313ee1bbc2949449134505de16f8135151e14a44d18177152662dc5074177826a09fc16f817500c64834b5d89f682eb09fc16f813500ae0a34031817703b20f4c0ba974303a628e44d1838b028605744fb8d57179e0c9c3d98a4b10d6432c89d8a9282ef14a416f813500ae28e454789a302ee2a4c0e998bc82ef09fc16f8135241a432c4fb936d149504d602b81d302ee04d415189f8826b04d402b827f055a074c865964f11b20764b4d83ea854714a41518177156e269209ac05703a604d44f482af05450beeb27829903650abe09a852902b10ab615182ad0a5209fc02b82af05f623640e989f1131e27ac2c98afe85f70a8c2948177134a29348448865210220e450842af85460ab43ad817704fe4e5c46c92e9257a164c52242ad80ae074c29482a3026a0ab2151c13504fe015c15182af05f6074c4fe42fb82ee09fc90689f90da65c32157ca3f241a27a2151c17704fe0abc29482a313520bec1c58bcf1f2e206ca268a9711b229ea17dc057051a0c52151c1b104fe00d439a838b215a06cc79a881b1f2e2f3c15142af826a09fc29482af0716) (ReplayFast.packedGroup 6 0x28747af80d306f654445148f972caa206cabd435f898e2882157c20b143609fc4f3915313fd09fe0c584c709a613645108a1f21362872105ca1b04fe15541f188270fba082c14b8a268417286c13f855507c6209c3ee881b1f2e082c51582af143202341af89e6855f286cbf289fe84ff082c5158a1b154a264c13f82ae86ab1ac43a291e0855f264c1d68a2684ff2fe413f89e72cfe206c7cb818b2a4e2864817852f2a22034c4108837104e1f7440f914b103a3da48518a230792037c510828b143a53f48ad8a1f0cf257c2145d2252a5909fe0e6818a8417062c10589e704fe07344c9427f8aaa0f8c40d903f0e15082e7a68a1a831709fc50c818b06aa28aa0c5c93d04fe28641578a250416287426d85510316289c1d0904713ce0a2c50b83672f42286a1b3c3232b2d0a2e1578a25041628742a8893d04fe286482389e70742062c513828b100e0eb44c9428b855e0a2a13fc20b143a24f41578a252c8a206c81f92d504fe279c1578a2500ba286c0c58a2706bf5e4c5fc427f8416287449e82af144a54d4b22420b927a09fc40d8f972f160d9c105840906be16cc1cb816f2bd2151a1cbc2af03d20d9e1578a25127a017450c827f1036207c7cb87a125e2279c0e789932eae27fa1afc18b144e1bdc51586fb14320d569d2827f855e289449e84df04fd062e1578a250316286402e8a1b17f20abc512818b143201740f383552f21062e49e818b13ce4bc43d690812b5227fa0c5c2af03160d9c1e3835e86cf0abc512836714565c7c50d4367855e28940c58a231e6a209c3ee96c505150d561578a25127a0d5450c805d1436137ca0a4355855e28942a9908910ca1fdc16fd5ab13fd0abe1cb874104164f943398aed05223ac2145ca1b039e0a2a13fc9c1294a5914b3f966d144628a450e8a272caa287a105ca21055e28ac105827f05be0bee1e381e885bf24f451284c9132615541f1881b1f2e286c02e8a1925e2279c145ca1b0772214c0c58a272e1e564a13fc20b055e28ac49e839705165dd450d885305f6289cb87827e8517075c18b420b84160b7c0ee8a1a8417288449e8a250416279c1d3949c84172894510893d099203641578a2b075e289c1b3967f06aa206c190832f0f7e28645bd820b071e4e7414542af944224f406c8681055e264c1f28a250992591cb3e89e710360ebcb3f8a2687cb24f415789930d0203641cb872f03a207744f38a1b073e0ed6b058f4921650abe06c8681076a289415784b7097e423450f42af81b21a04b3e878d055d0ed626485552cfa46921d7c367154a24f40e88a25074a28ac1d6c91d17f10e96264839d121a15842af91f10a5a48ba1b3c1cf14350d5649e84c9051a601a0c5ca25031624f41aa81e9214650721aac1cf00ba0d544c98a19143e39d44ff418b944a154c49e8a1706ce287cb36881f0fee1e84ba381cf00ba264c50c818b06fe4ac40a095a114510d9e50b893d144a0fbc1aac1cf00ba264c50c93b1265a28721a9d1e92462219435887a116e23f8a17dc2fb2e920c5e16f8a1a860b1674a8e42fb85be286c0d8859d05f60c141db97030b8e56f41e996cb23fd0c1616f8a1b072e28ac39786ef03ba52ac4c942fb85be286c0ee859d14322d0c4c942df86f60e5a157d30d13fd0a5e1a383c8851b1f543ed87fb20ba380207cc0f91ba209246c640f98482093c73440a58e0605cc07c80a5284907de1468a0081f31cd43819189174e00e407c85a50eaa5b2492840a5833e16940f990a310da2b3a01cc0a500720764027c057052100e62808173009e542c2be85a50ea607dc2808173009e542c20b80a50bb6175c85185a50a120abca58851717ca21b45cc8bcd007217dc1f287e50f6e07ec11f926705720a5a157c50102e6542c2da85b10b6e401c5c4886d17320b2451989e9147e28e451784d31e9907de2808173009e07dca85429993fa454c54b414d98f2086c710404f829a013c14a80a4829b015c02782910149013e0ec80a5029a048c02785a52b1a0b7c3aa812f0eb1053685185a502e614040a682fb055e0a6217dc705172a185c8c442af814a0abc16fc66b051d0abe0ed850102e656c485184f50f0a2fbc0b985010c3a0534a1c81cd07850a663aa857d039a18741e1943884ef2e645fb822916a10826b448eb2814b1c142eb85d5009e05cc8518501014a082413b829906362f1ca85902d0a8e4e4420996570bb617642d2850119262bf4932905f0a361d2c0a6909685332f1c30e42778e0a05cc280835304ee18741828b79075909de5e38357014a0824382804f02e6428c2d285012a1640b42a38403082609dc3588299055e59cc4ff824300da068428d83df142e289c50e951f1f0a6032157c299014a0d5c28081732a1640b410485a52e122bf45638eaa8533013c052850102e6542c81687050a8e104c13b85db0bb216943a5829924ca3cb4866851a8533013c05283570a0205cca85902d0e0a151c20982770e9608242d285011e8e324cba6911d144d09de10485cb0b4a414482f814d034244a412189ff04ee1224408974c84ef176c2ec9673225609ea052c0a50baa09dc9b9428d86ee281213bd0a30b4a21b2122d1990479078e0a98e9d1d4a1a54753415382a61a6434b8eac82a7521c74f40a5a1461694436866b009e05cc2d28501014a097c0f1905f02a646aa0f1c0a50cd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xee60088b290cde178431f97ce861b0c3464f82531ba10c36127824d19d50aee32c86571635061e15d818685b30084007801d002e220ca0c965f11850aee1bb88a285474dfc0c540c9819207aa0c3c187115509ae0f881ed08de324c0c5423184d62bf40c5420183e2516a0c3c05703160df4451410b8b964eaa07dc579271103c69e78201008a0eba065c0571021031e16c94b10d5a1d5a011c1db1471007e00887512d6e1684b5e401982ce0cd415d401181f616cc07880190022169400f80cb11a622fc467805d1152008c44b981f10e64224434905d1e621c1c4424023803e004406588bf00ba22a400c85a511a6233c9d38022803f007c00c85c90021007e00c801111be22b2008c8cb06f622b4008818700ae177c2e8867519aa22fc00c83d910fa0ee2008c18700ae004400f810b018e077c45f418780ba008c2a980571152061c08588b511ce4eea085c0190bbe17440854187803203ec1ec80110bbe007c2e88cd5018e168c337914e8217168c1f240cb91c600662f180f10ba2042c37085d90032231c065863304623c72065c0f1019603ec27388f88197032c0c388ac84736144ace418782165d6a011c0f1118d006608580f10022008c00f80191196231c35b941a819722fc02b818b030e195c06580570bbe1744085866f00ae062c07d83dd0bbe0f6c00f830d156a08e41d640cb80ae177c2e8810b0cde061c0c58011003e032c063859501e203ec1ec849109c2231c15188b08197015c2ef85d1021619bc00f80110196061c478830d80ae062c2ef801f19d6091c11c8e68830f232c085c401061a061c07880110046007c00c88cf118e506c44b88bf0826015c0c5810b274e22a2209cb3110e622b481d86791afe0464bd94401830e37a41868ad2874308f40f5430d830e0c340d983a1119e607c02b8011003e031c45f805d115221cc20093a5138110061ec83dd096e13544ed88b48743075c186c187061a22fc0ea88730742233c45688b1072610040e88884880303c475b88c6874303ec27398ce861b061c0088023003e0064467941b0b2203c446391f71159061e0088023003e00641868187283622fc79a88270fba22b407888c70a060f6c1c796c5079222a41a38b95110906261c587710e062aca0c3c5d10bb203ec07881870c6659c435887350022008c1ed801f0032231ca0d88b10462202c45a81891efe4e047f78eaa861b241401a838b241a432c0088023003e0064a0d88a9112e5e5445f41878b4253aa078c18700ae03c466a85df0ba219c40088205074103c60c3805701e203ec1ec85df0bb2174427292771afe1a24186866f021e1242186c5a711a5061e07880fb030e1394200923b0619100607880fb030e139493b83db21f6045c45f8ea309b22e8c0f2418781e203ec1ec8187117e10043a08413116a5e5c2698e9b1d460f8427488b0882710040c388bf07ba03c41ed80fb156a1d041ec88b52f2e134c4e08821106e104c37b91890cf2573434f865108c213a444e862b1161104ec6780f1023637b2200c187117e222c07880fb07b2177c2e8866d080222d44658655231a3c14274812d1162587c63f44018ba2177c33688b511960fde32a8eb0830f03c407d85df0ba213ac91d92771afe19b40878117270e0eba078c0f1030e22121f7c72f12ed0fae0a19808830f0fac439818702820fdc01180190022007ca0d854f115a10041f7881f104e1e843ee8413112e0594bff889c88274ca44b688a8880310041f588ad01e2078499488a92eb61684a718753119e1cb4573440187d621cc0c388ad02820fdc5c888a50da65d6a1fbc3eb115a0f64284851f2f2e1b641c188a4830f0fac07880fb07b2004401185d90ba2006404188ad113a0d0c03781870f42207c1f7975929de056c458863709890fbe45f888b0aaa137c2de43eb80ae00442e882050022177c02b801f0472031c564818a8743015c1dc41cf80ae0e040c540f181f616cc5cf80110046007c00c80f12ee607440e7888b117e506445688cf07426314bcb43a18022007c00c80fb0b662e7c01194192ee6233c1cc83d9214a0e0c2a488a52de2506a078c3a10022177c2e880f100ae0fac56990b520c208141dc43eb81e2077445f83d91ae206cc07d85b3173e0044011801f0032506444b87832f2903c607881e687cb19bcb1143b98bbe007c11c81ea81e303ec1ee85df07b6007c2ec801901e212d47ad868927ee1bdc0cc8fce875f329c136c26d0315062607d83d907ba06221d6ce3504923ac21d3d69b0b810e861d380fb0b662e7c00885df07b6007c2ec80c90d125fb41d088be874f03ec2d98b9f0022008c1ed801f00325dcc07880c91efe222c45f8873283258b444b43a18022008c00f80191116233c43997a3283109be241908c83d709bc0f5818a872f1b5cbdb82ea86cf154c795435f8a9216442df88270fba51bc1e443178a92164457442df8e661bcc0b581a929f25532105cf5f2b92034c33c897723a9076669a87451a5d062e0c589e7074e07620c5c1d903160e3c0e98a1a83b3082c0c581df03b2074c512899300ba279c2aa96131432213c18b82df144d0c5e0c5820b03b2264c0ef8a2500ba28640e989e71e9628ac1e388532e1e1b5481a8a28855f0594809427f8686436a105c20b062e2892105ca1b04160abc513835f04fe279c26984d9143e) (q (ReplayFast.packedGroup 6 0x495c39c975f16a608f43cd801b0a121b7c1538b3719da3b246b48001026600bc15a81469363169c4d845678ace266a532ca6514fe130c5344a6589b2131c532497f8d4625fc1f14acd94b2296c5308a570b2230c2564d1df077d1c1e2ea84530e0d2b1e05d81ad2bf92b163a2987895870de41c08a5e9583113c72345d994ba297c2ec8a60907316dc9be81ed004a20e4026848e90f30b6c16891ca8f1b557c33a406580ca009237ac6f50df214ce35986330ead0b7e299840305bd0f5e1eb86d90a0205ecc538011205a1e320c5c879031508fe11f9642957f08fc9804561847e1582264c23f09912aee11f8fc6877308fc1dc45c9847e1722078c23f01e12ad611f93dc865308fc1944ab3847e3e8218ac23f06291dee3bd818a911b22340c5406180c2062a0cac195031506360c6818a88cb11940c5434b8696062a187c23f061d09ee11f827a95634d5c0c5489d913a062a552ce6703152a8e81c818a95435ea40c5405780ae062a54ec23f1ce528ae11f989a9453518c0c54235847e08d2513c23f2e7d289611f8b28944708fc87c40cf847e033a510c23f2e79287e11f987a943b08fcbb54a1b847e4faa04cc23f0131083e11f820e94335f140c54a17847e4f624ffc23f2fe1279e11f8ff093bf08fcac149dd847e2772066c23f0199276e11f980a90ab21540c5485190a2062a4e6c23f2ff1236646c818a909321240c549bfafae062a4ddd381031526e611f95a2936f08fc9f949b1847e5b8a4d7c23f24cd26b611f954a935708fc91c487d847e21f24c9c23f25b1261e11f930e930b56140c54981aaae062a4bec23f2cc125ee11f906092f308fc9f749779a76062a4b7c23f29c9063e11f818e8f1708fc3c54969847e2eb24b3c23f24e9257e11f8b8e92bb08fc8d7446d88da062a4acc23f211d255e11f93e290c308fc430493d847e59ba49bcf53031524d6b49818a902308fc4084933847e4d723c2c78503151e0e3c1818a925b08fc660492b847e2e4a48cc23f27d9245e11f9220922308fca04490d847e4f3a0fcc23f03f1241611f935291fb08fc7fd48fb847e400a47cc23f1f3d20b611f882c91ef08fc7d748f5847e3dd2319c6330315198e331818a8cc319840c5426784ce062a131c263031507f60fe818a84b7096c0c5426184c2062a132c2650315097e12f818a818b03140c5425d84ba062a12ac2550315096612c818a84af095c0c548f3847e3cfa05ec0bd0315080e11f8202840b08fc102428f847e0a3a148c23f052119ce11f86728ceb08fc33a427184e2062a334c6690315199e333818a83ff07fc0c5426984d2062a337c23f0cdd02e605c818a817f02fc0c548f1abaa062a473c56503d519ae335818a91ab5c042e348798e6e1d2c46a484ba36a167487586d11ae25b2446f90590ea2012c39c847d258221e442548e382f6542a450c8a10315237e38a86db23c9030e061818a91ab199c43c48d3868a3afa467c0570316147c45d48cb902e1c9a463cbab04822e3245fc5a10ead22d616d82dd0a3d148614d8a4a87cb1704290805707ca18249f193eb0dbe1b4c4c2818b116a091c72083cf1ab122d66598371199122c66208247181d148602b83e50c12081400593eb031614840c78e468a43015c1f2860927d622d21f2c3e500ae3e8c3a88605040a01242908925036522b649a89b887cb015c3a8860507ca07b43598fa305e6499cc2595d287cb22b445887510c0a015c7fd8fa305e60814024800b031e22fc1e7803520b21d4c2d383e5118e0174b728cd6918f015c3028b8f05e6283c6608cd0917f015c89c8daa87cb14840d980570316091c1f248a391463a9245dc8a9036522d65b383ae9163015cba548ad80ae2eb47d196430a4206cc1e889249153351c1298c8e914f2c2c10f822b1c292296124825306da32a2451c2491c6115867d193cf27ba15820c2c64b0bc90046008818480c3004403048a1802224ca0c6c01103191196008846490f3004443c489d80225ad244cc0112771225e0088fd2911700448a348898022608a442c0113141220600893be81670044059487780225cc2348c0110d2121ce00897ce90ab0044c0248538022604a428c0111c35212600897dc90730044895482580225c9a40bc01120f1203e008910a8fdb00447fe47e580224aa23e7c01125f904de00881368f9b0044a7f47c9802247aa3dfc0112b651ede008965c8f1b00446d64785802252ba3c1c011285505f6008817c8e930044575470b80222d2a383c01119951b5600892c28d6700448a846ab8022413233bc0112039053e008814e8ce3004485d465f802241c232cc0111091191e008865e8c67004479e45e580221792012c0110049188e3f6842a8bc7543c53c45df8c522cd22ecc59929e5174650382b9141117262e99546844b30846b6821f1b050866127822518c2086461b4225844a086c70145c180ae2d9a2b4c6470ad2089c1148c628ad344046d94561a4ae509a2aecd99049e3a92294c2f10c5629aa28bcea504a632ea281c0571a7e062a26dc0570652062a26ace8505963642266c24f04a6325a264c67703d5131620b863688df280ca9389e4885326c45688adc864b10a45028325148110a619b83231405104e4bc966712f510065dc916916fd0f967368d430a1a395a1eed4831ffd0f6e1308fa287b32c4448c821f137d) (ReplayFast.packedGroup 6 0x139c5b8c3c724765dfa5b3c3bb147e1ccc1c5841716ce075449f88e5227619f426e86fb10ce480441b83212f392d9e51c8acb077644fc51f4b51898257946c94b4b82ca0e7c1e490c90faa1f5c2b7903f0f425ccc3af4acd8e7a2b325a1c551220d229e03688a68e0f173438348cb9646232a5a0c2ab21a52cd626e97e690eb132c43a4b19a49e2c62570c5df15c123beb488abc8ff323bc11844b989721fe218ac315061d1bae26186ea96635c5cc694a17942e015a4eec9dd00ad1ab63569282830b07c40c24b2fb0da015a594d89100ad2c96c668186964744340c34b21a89e061a429c1f30d5217923f4c5b310a512fe25f87e8926b604449a45638986158a58dc6fd31392c66b2796f48fe7130c3f94b11aa0a4a1c9518270961b0e748f84abd9c8e09a24eac3e113a90ed606f86810769262653c89a7150629b406f980f23a909c6b39827092b72af44c480df12b52c2ea978a94960316745ab8c17294e3eacb39877a93070f1c561477d93061df2174cbab04922f020adc15b05d12bfe4cc834914b92bf61d7898704610216228859f01092bd631090c295e70dec4a84aef86f629b2576caed1b06093c7224aed848209246d74aeb8d6e2bba574cb8d049e2f02572cc830e8a31fa571ccb51a02040473e49cf8d7e0c3213ac275139e31c256ec34506862692287c7450a1d2b6e1bd8a94939f273c6084353868e50dc51e917d06a640824e3c99503b624fa4dac6b1146e28c466d8a3284eb09d44da44298852271a569cc4f049e308a2ecc5d914b12b463358490830b18340c249d589723bea237ca0f08de2842214c2ab13aa10a20c9c5fd0325021602f8f990109017e02c805e959f3e5c40d87af100251dc29191d2959b16d47b6928e958f396c65684671ca9022620b808891c716dc4714ac59d36106c75149cf8202301a13ac10304e926d64da8d0491e74a4c79448b1899e2c9244bc5b505fa0c1c83797c710a121962d99514863f1c0c18f486389a6131c538482d8c5638823efd05d06610b7e379816b10c60b7c43246c18aaa469a31ecf35146d0a9e2919587106109d668280ff197105de302866e80d705dc09982750c0a18fc0a385a70e6a0a9c34593ff0c2e18643a98897120a20b48e5895f03da01ac022828f1c8d01ae3e4806b004915961be8379145d09d609997cd158605de0998a1902ee098c12a813304ea18f4173427582ee098c360817716ee07b4061825504c615940fe81290266225c3e485b7316a1db413a82d705a2073409789b109221f7c7708e05158a3b9244bc0e3158d09d6099876d02ee2ddc2b281fd04c6030c0f685b704ea039c071811b03920094248850710f2472c0a7814b0f3626c47bd87df24b909d60bb8b77026609542b281ff03fa098c06181ed0b6e2b1c3e481cd025e26c424887df04ea21e41b494b9112e23ca3efc3210fbe1df4805879b21fe505c7bd477d939e29722b2c5650d3b5dfca86837f14bd159650c8132864f565c518426da3ce26645178327148105de0998a1901861df433c85b70d3a09b49c38565039a26c40bb8a5f13321654c658a5309de61d4baf8f5f026215d452b806d098e238c7f68a4082ef07b43be80c30d3a09b40e68177136215941bd89a7071e0d0c1e487db20ba2b2c2df8a6d0b1e5d7a34ec1cd136219443be867903da05dc5668a5f134e0e3c1a183c90fb21f6c41b905d0d3a2b2c79a862914da2a2c2328a9482ef15542a988b102ed2b362ca951910420dec41b869f3196131cc558a52936354cc50248f3a4361e6a41cc6991d151df6099877d03aa28644798a5a8efb07542de46c181c61a3c31ec10f022e0eba2dec6c115210a9e22884e5270a04cc2d38735219e06b441c4133826619e4be08b36828f181455d4133854e07540998a930b2a051c228906d14de632c50a41478d1a2a1475984c7025e3c4a099c2a703aa074c09981ed0c7a26c452d81470d1a295c26385bd1e2615442778a52828f075452d84e501d657bc22898f720da48f40a38a530186136455d94528b7b165439784c70efa16f24d8c37b054d26062ca85bb15e6266ca8c93c7070a22c6c608465134918f631e81d50d830dec52d463d8b461cbc0e6863d13321b043bec81b207e35dc3b046c18b1e15dc2dd833114a6131c8368a568c7b630436089128ac3131c78942a783aa074c0998a911532297c15385a3151619f41ce840f9e6a206c81f9724854f04cc0e98a5f054e0de406142a783aa04cc0e98a990cfa2a440f6814719da0a9c12982471e42210c73542a79532297c1ce867d1de633b475980fd08ba098c12a80012a563c84735878914262a0c3be84c7056a3c4c9d98f0709de2a541df950d2ff61e6a0a3c68d247a3f0c87d952b081e2aec428413383aa04cc0a382a6856b17bc31e413386f204ca153c66b01860a9c4dd413383a6296c09985a70ac204cc0e98a610b4e19ac061898514ae131c7db8981092a294c2258405159a50446b88a5c854f3edc92b413383a629843998133028f19ac06189bb028e1d42099c1d3026629742d39741140a0a9c83282f3229d0a9e53095a714ae48ac2638867106e55b2099c13303a607b436981cd143a1d444cc86470c0a5d0450282f312be5904c5488b0828f161c2d3874b0dbe1254baf879a8267169c07e845d136219ac06189850ea21a344dd85650e6e))) (q (ReplayFast.packedGroup 6 0x216e6398249187d1eae3d598e7100f132c53f47c19d9a3bb41108e088f57639c4a6475d87ca210a31ecf63010508965e882211739086657682190c7a089410f82491af118f66108249185113363028049040903de02b863d0eba03dc02b87ab07a213323d5c0570196392a3aec0571a7e19d631e805681ef015c07b863d83be1afa07bc0f70a0517a62d885010b3a034207bc1df01ed0dce186897901f103de38480570bd219cc4d781d7079e00d41b9862129ae279c98180f7166e18f44a38939129261146b7463d82be34ca1b9c0570bd21afc25d94b506e512ee25d805686e7015c2f483210d7e5a2c02b881106e517a64e7805686eb16841ba4597a8a2094c1238e608ac301d4572452b8c8a181433a431580ae167418a423f847e015a293c8111c8d13362668ccf049a36ba25fc24919d512ee1b98e4319650dce1b9805681a323e449e80d11f910f1e0ef829087230e4412482411b690e466c2824f1c990e261568cc286eb24f43aa40f181e22af21a9c023145d0be61148b968033059c1e498170faa1f5c3ed87c50fee1e8482e82f90e2e54642f4801885130e641e487d50fb640fc82e93472079035e4e48973155e035c58a427f865a42e2136c0fd0d7d04de22684bb0736037c56781b92b7e14bc24e4023804624fc13689e901aa0e3c10586e51e660dec1bc90c70f5e3e5c51e8321106e206c09b827f147653b44ca80a5146e3cd451c85a124761d54a1e84b7243109fe7998f9710361ebc3e087ab1ed206a406a92912156286433c8a3714660a2427f8f350b2e0dd451c84bf0ac228d209bc20b04da0f1c1de957f232628ea011c20b0dca09b44f4818704fe19e409b8a3906f628f42d0967100465ab43aa86b1132a28c4328863f06a628ec33b884b12021a1451b8a3310b628d21a9c3470c4e545cab24137878e5dfc105826d13d204dc51d9527145a0f1c2dc961d04fe19e40528a371e6a208441b837906a628cc269956d14010d4e50c820a826f04dc51983c704160de450c977e826f0d4c51b8591041616d413f826d026e206c3fd8f970cf227a40c384d3072206a493e808d06f630d45168995147a4a041ab8b6714690d4e10590ab2a2504de0c38f3515962dec51b8a31146604dc1c4888a84ff09b407e820b0dca27a413f8a39251e28ecab889c684ff09b410586e513d209fc51d9527287a28b213fd7bd041709b44f48a3f041609fc51884d90cfa242213fc26d041628fc4f4827f127e58ec1cf933084ff082c1a9881b0c7a082c1a9881b16f628cc13f81872caa0ae44c08a3c86a709b451f89e90a5658cc6a680d3224228d213fc26d13d228fc51d8f8b1401082e13689e9147e0e7c51c8527147a082c51d91e906a6219c43589c7106e1f74a7883c9146a4f9451986550b36135cab7947e841728e451f826d13d21d744038a2d0df609fca788a3509ce082c4ca817322e215d42e3420b8eba28fc13689e904fe53c451a8527147a1cbc1cf820b1466195426b95ec84ff28e44e38a3f04da27a413f8a00900f28fc2938a3d281a21ac3ee826d13d20e7c8878a008ebb1d741368a39147e27a449f94f1146a201c51884dd11ca1944bf180ab2c09239651f826d2bda27a2403c26d13d21d7449f8a3f0a4e28f451884dd2b8628ca3aeca3f0cfa28e43ae81db13291d7651f8527147a1cbc13689e9073e4b743b04527947228fc13689e9030e16842938a3529e219ec49f8023132a1d7451d923b10962404b56812f146e2c445198a3107c21a34783452784da27a451f85272b8224fa2b0c5a1030e212c00f94eb27ca26d2293ca39064f13ac91d4319aa32421c29391fc84db0c645168327132a09b451c8555093e410c1f1449f89a6137c26c84c71466239449f426d84da07542b0893e84db127c51a81d5127e0c9c18c8995145a09b42738a312b12201c97c8a3f0716564c51d426d878e09b41b08ed8893f07541938995063228b449f8b791466167c4b685ab0faa1f6451887fb0f2220dc276849e96f30c9c4ca8319145a075449f8f43147e2de46b98a3c96f31b942d08b718eaa194462f4327864e073449f48e59462426c51a4327863228b40e88a3909be0c9c51f97a32f4a42241d2858f0b2615444338a35146628c43c888372c210c9e18c8a2d072a074451c88e51476137c1e3950d25220c9c33c8a3501b24ddc2b28a1914650c9e8c986f701fa05bc0c3832722e22d9c7ea8bc4864f28e418c8a2d072a061c51883272e360c8451d950d16cf4a4488481bb0d0619da472d57f2f311d76b618a3e8ac3135c26e8a331eb228c218cd7e9078e0c6449f875d1472137c51f9415147605ec37d856103d2369ca41913b074a21a451a905d22e22b2c518475d947e0e4c18c893f0ac205ec2db81d1132a2de433e8b711462239488a86fb1de62f6ca8a8a3486335fa451f856102f607540e68a39132a15543998393227619f4b618869240228ec82e83210df62b2c9dd8f35063228c45199529146d15861c583bb16ce28c45bc8a39147e1ccc89d867d10d241743ae8b7d146a1a342b04b7d87160eec5b38a3116f228e451f913b10d2417443388370f2210245bd8a3321f624fc26f97bf26492dee2c996d08ebb1d7451a84e909c224fcb368a328ebb1d7451984ef074a24fa5bcca3f0e662de451a8d9310ce20045b884f309da24fcafa8a3296f3) (q (ReplayFast.packedGroup 6 0x158450642c18c9618fc11840c98582032470583db05820324705873d05de15e439e858b0b060b0406491091c1659c400e85b50ed60f341fe833d06b10ff61e685b5101a17e44e69055112e555481643dba51e3ef482b91610b9a1fe21acc7f9077a17fcb66433d8b6a07143fc902d0bfe21ca177d6b320ae45843fc42c1b106442215fc35d0dc903268848e0b003a18c43e78fd51c1618c4317801d10e60aecb388f59101a03241d742bb9ef21a3c05090048193382c00e87b7221218c43e783cd052a18bc439975d2ce23d6440685b5123e08c40a48045000a0d44168906f0bca1924b77858d0b8a03246eb837b30f103266eb80c914aa135c71783711ce103264ba820d12c100760f681f1030e03247ac90fd101a07ac1188123003903260c381f103da583c15d826b046209bc406401d83e207b4007801d101a032215dc1872c1e23240f881ed001e174c37b88af0576240440683fd2e2222cc0f588b90caa133c1f081271df10aee14a81870bb61bdc1ad8fce856b2dd41598b6c844b295c52a8a5913aa294a0a4d4cd2d1a382a05ac059004900de02b83d104e208fcba08969119d00be19e87f280330d1c2a983950031009e2c185750c120d62002cbc5000a5d0402b8501250e16042ba932307b6009a016c005005a141c7e6800512ba015c280928709da13bc21d8539034a07a2016c005009a59d2013d75f052900165e282bf004e001416a841704c2095413180b51755009e15f800505aa0b8416d8535005e0894222984f005a094c15f800505b60b8416a802f044a009c0a48037092e2eaa112c5ff11f9052615f800505b62f4416a8bcb173a0bbc29b853906360b843938bdf17e2089456c402d857e001417085830aea1d5c017802705aa0b6c01685370a722d7c5b08b65006e2eac24b831b16b20bbc15d402f804e00142668b5d04a62f02013c02d0a6a00bc0a482e928ea009c090891908890526016853508b6111422081210d7d00be2668005978a14d40178443000a05160978290806f09241238b64800b0afc00282d7028a00dca4582b51755051615f800505ba14e401781a5005a051412a825d17662ee45e08b5d1c66119c4ce4145857e001416b841717560ad413180b4805f0afc00282d7005e613c5d7814504ba0dc45d54145800a18244af402f800a18244af82bf000a0b7416b82ab005a105c02b81491756095401b8bb316fe2ee45d78bc116ba00bc2338ad5141229543f183430f3205120a4c2bf000a0b5c0a4948b056b0dc45d74149882e02d60a480b506e22f2205ac0b506e22f2a05ac03308ce02d456a414986e22d7a002c00502922f0a002c005005a14d422d8261088a047c35f4149800a00dc200814905e60ba20a4c5830a0215d41338757056a2f02013c1ed0a0e14d422184411256009a01bc02d04e5009e03c8782800b0afc20b8037058214345a38b5d17860aac280802716fe2ee42f987e30fa629643cc87891ed605241bc80052cee01bc506450d858214040d98535006e1d7422142c18a6a00dc22285ff005a105c3f082c1005a14d401b84450bfe110c200882b0a1a015c3ae47e188022da4415850d0fc22e0a415cb7304c6091c5d54037857e105c415984f0802613c155850114b20de41bd825d141a2eac1b88baf17862dfc5dc82d12c0e00da415c02d0b0615d43ab8501120629cc5458bfb1056119c3a28be090571d145b447e197c22da40198ad508ce02d42008255175514362c185750eae1f845c1850d04a62da23f0c50115160e1452c450d9706094c160cb550a1a2d8a15fc2bf12220afcb4785050a0214dc160860926690f566d8872885830afc01f949b0b0615d43ab8057057e5a3c28085370e4654341ea42bf8582015c15f42c18a6a256422242bf8a6a11142ff81ed0a0a14042ba82bf2cd21b9c31788a0857f4c7c3f0835305822e1415f8bd285830b041668b808fc314d4222931f0b0615d495c875325725434280890314b11d76097829487ab2be460143598eaa59a2016c02d06b22ad41ac802d0b0215d4486849486b300b451b84ef0b0215d41ac8495178a0a4c3ae8bab048e2daa1acc02d123228dc24183d5005a13bc29a844506b24fc41744359808a160c29b857529161d5c14990ff0fc20d64510926c8fc314045fd8bd517ea300c481870d0e8a2cfa1eac02d146e13bc1ea87e109060a4417447e185aa0b6c01689050b0215d424a860511f90f560168a3709de16042ba988d099a1252016c5810aea00b424a8263178900b622e841703da160c28085070a7215d40228267113a28ec03d802d034a59d43ab890318062fec15ac745151500b612d8bab04c2099c28085070a6a14dc29c93cd05c20b545e08bbb0bde0ad441587e107aa00b41b88b48856b5c6415a4a3b80ae28dc27684ef03d128de2c085350aea12342478443088224ac1334a33847625ca518c4d309be251a4c0c0cb1302015c33983e51c9524fe7f2893e93cf19f451f49c787a22af2281c50307a2271a4e4cb97173216324e3d68b049a36cc6ea870d1b9526d6b6b96b6935f09346cb4995a7b626a24c0c23b00ae516c02b81230d7d25ce5d58241172d25be2ea85cb119524f60aa851a8917026424542bd8d7e015a128c2bd2ab245ec175844904a10af6155887f1fb20af2472ccff19fa1a5c67d488b944a18fc93d845112dd) (ReplayFast.packedGroup 6 0x172c02b83cf0eea1a2c271888a8193032485883cf01921684a32898103be015c408873503ae16d409f8163130e391a0b1cab3118e122a09fc05707ca231c4d68abc8193015c2da80c9007a077c1e983b703ba136c09f93ff0ed60ebc1748afd0d7e167c796413f803a1dbc50f85790e761b941d78afd0d7e25f4154813f0293376c171413fa36a11fc47f4127abc23c8c3868f18819319bc55d873d0edd00f61e38056805b286c02b4027824e1afa00ec13f003a013c00e813f0529007609f80c9003a1bdc0a4802d2fa6009c2bc859f251e00f436386d70daa089416e80f10e5249ac1d784071a1a2e2c1bd983481e32bcc4a140a7ad1e0f5201ec02d2fa6052434e4027805a009c112802d004e08c4138809b251e1cf411e402781921bdc01e872905ba5ef406486f7007a1ca416e80270b8e052409f80f110ca066405341618b6a1b94a9240f181921bdc01e872905ba00b4be985dd1cdd029eac981c503c100f601e80c90c12007439085c7005a5f4c37b8e6f12ae26fc2eb88731f9e49acc428f60807b0324390801d0c121b1c09f8149005a171c01382e1007a17943e7860d067a16d415a902c807b1f3c2ea873d159a21cc0e08797030a0ebc02281e10f7e0692013c0c9003a619c01392f3058200148b04027805a032437b8729007a0b74013403db0ce0894016c0a7005a07f42e3813f04de13dc406873501e2007406486c30dee32ac45090232862212ca4284450b6a4a440b0803d0a0e06ec0d186d304ce05240f091730542058a0b0cf2d26f1029e37b8cab019200749f2880d0d861fb2016c02d03fa171c07885b502c209a405382bb08e60bbc15f82ae85df03240fe802d01e2058413482bb1eb2029c39085c7029204fc2da808b05de35441b08243082a3e3c589896312aa08dc4b242ef81161c841a88de104862644503893b0b56282a15dc6450b6a203439a9836814f03c40b08269005a07f42e386f7029204fc00e85b50e521c2c05384f708e65a649478885205a071437281e129b205b40c888da814f007437b87290b6a3d643db80a7055f622c9474161805a07f437b8cab029204fc00e85b502c21ca438582af0cbe40b40e282b5adda0782157c1fd02c21bdc394928f204649ea0fec57922324a3a0b0c0c905ba058485586c51cdd05862e380c905ba03c437b8cab027e00740b0880d2c4e198c2eb868b10e505866d8872114324a443618633250e13dc30b8444805b03c437b8cab027e032400e85750a021414c3392e70b8e1b540dd816105ba58e40168a1909ed0586c3380c9003a4b9c0dd813f0a0a1bdc65586d50c3249fc0788161101a03243698583201a511409f976f029207f40e881a30486280415a9845153e24e20fec3612f2607820b0c5750b8e19ac7ac966906ba45e45a38243309103c637b8cab01920ee494886d312ce09bc40880f08293007437b80570e92052465583b88293015c54e84db13ba0eba09fc14903be04fa0a4c90103fa20340a480c90b6a16748da86d92d5a076c0b084eb0dca3ea458083af251e1dec325935a827f075409f422585821fe20b0c1250b8d04fe48081fd101a0524064801d055e05840ed84eb0b8e15dc2bc857b29ba4a3c34286830d5605741de87f9234208941d78045132602e4012817d027d08969ff888c82c3076c157838b03fa24040b08224855f24040fe880d0292032400e900d0e16564c39e82dd0ff108964ce898f134e4c4c4cf4161920207f440681490dee08942e3857907fa05844f883f713f5058640686f702ca60bc1fb8a830bc60582112c4f3120207f4406814901921ac437b85c5024a09c41d780a7044a0b74394862130ca0abc4f989f113de1fac4fa42af86f62622112c1fd019258e43728b1b251d07f60a4890101921ac400e86f70e6a16843a4874f10964a4491d86d30d8607540ed950328ca259c27588a1204606ec30b92910cf2464c1c587350dee16d41b083070a8e0ff41a981fd055e08942b38bbe855f29f411b89f4844b20240a189f32e2627c20fec9ef14ce20244cd414992020524406812f24750526be980c9003a1bdc2da812f236a171c0ef8117024607542ba85770af215ec806928f0292504c2ee810b0dd2413c3949895030a0a3c05481eb234207f405983bc829304bc2e38579201a4a3c09181df019200740a4822505760b7434e422586421bdc8da890120f6171c2bc928f03aa077c0ed8685055e089215dc12303d6192c0ef81db236a1aac1b082fd02ba058eb53835282931bdc09785c70af24a3caa88fbd0e5103260b18579251e44240a4900d0796382c811859d0aee0324b388901101a0c8437b812903b604bc08b812303aa0bbc15d941303d64a1c15783fd93da29544cc8a5702ca0f6e22680df097a4922157c2af07b50d6640084a2855f11844f882af14e10bbe815835905de0f6e230899c86b3118453142ef85de284c53c953700ea133c63442ef95ca01d42308a0882c7052496280c8829300747059109019259c4480880d06421bdc2da8149251e619c2bc87b7057e1b942e381df2e2204ac09284eb285e09c42ff94b90c6e40b40b182ef14a6266450287f314ad0bbea98892505dd052600e8e0b22120324b388901101a0d6411883af0bfe27740a481d5209e1f3a1acce0b0c1a0d6415d916086b359c40648901101a6262177ca8b14ce)))) (q (q (ReplayFast.packedGroup 6 0x3060ee80c1057a3d64c2440c180ae1afc137859f00ae03041f280d081833d6402b806d144225f409380c10cae18e42948f18824f015c4be8a211eb201b406085df080e18e4755824f31c2522cc4681268183423423f8f59005a16c44ee835b082a556417586d704321ca4b3180c10a8a14dc9c7421980ae18dc2ea8613157e0862203c2bd03ba3d64456438786ba1c9a1bac3751cd2094c6594375848e12fa18acc9114450c3e63b84071b9103060608a9b061e30cc612430f84522a9a05ad2852859025e01d809701690a1e1438eaa860f00c4479413383ca04cc0f442879d621a4c759427b8bae173c35988f084070a3c13141fb8ba61784336889e83f3439cb4083c8831f45d469041498f0e07ea07bd8690e55035e3008036807b2044725402d83ba00f42ce802d247605244c0847d0a3634e407b805713b6063c725402d80ae00f44ed802d01ee035c0a4c03d00ae276c18680f7807a07740ef805712fa0dd435f403d805a015c101803c81af07e433740d18eaa1ce4143403d807a077c02b80d104e21afc2cf85c700ae077c13886bf0b3e09ec006800b04622ba40eb85b113fe035c3268e2a81af052413840d180ae260406889811eb2167c02b945b1302015c11d9297031d00de322866e805b015c07b89df005a00dc07b86090c0a1d442ff805712ba276c2e685cb03be075c0ee81b3060e1afc8af8f590d0e289c06b430780ae03dc4ed81b303ba075c01680370c1218143a885ff12ba17342e581df115224441e8830722be3d6434380d79f26262c60e80d7138a1af435d985e81af2bac06b43078ea20c1c1878b1512e2196c582430f927e5a2a183c751060e1aec2cb90011f250c1e1c38a94806f03dc30486050bfe1cac4ee803681ef00b42d8830f0c0226042fc859f0cca0c1c07b93152d6e5cdc2e3962104de04f42398315138d03de187860113020fcc2e5866503ba057407b94e70366075c7ac802d0b9a077c02b868927ca035c2b086b713ce3c9207bc30f1302180c2cf805707a203dca2d88f931b90c1e18789810c0217e41f9866503ba3d6401681df00ae075c0ae8cb10aba0c1c2718503136a15862b080d68a07140c02b4561962e25c458489d715591576187908d13010c3e2e68057050e0c3a127cf19049e372a187c30d00ad03362d085b10e6a42b47d4830f019a0a4c55e450d86f229720b1c1631409142e4538c7089b704a414244a3895e627c36a4467843a37aa230c6c90db6179222dc253180d1056285955d0db23f5a203c21b1c3d10062aa907e81832a6c11380c087fb15542a989a487ef0d5c80f43d589a622c21e9c3d30d321a5c6e643d39b7e1a4c6e043cd8d1a3c4a1e5c4e3010a31c21e3c7dd2d890ee61d08a04876f06a44f643b58bfa3f2a18fc3bb063d0ece4fb84d313e10c7e0bd831e874308345204065a3961a44032887680731b6c36480390bc90e467588eb30d2a3a8a0c5c75103161d4a1c0c9bb0cd6495a1bacfd72f050abe31b9055055d0cf62fa85f71dfd019e03480672dce52a218ac6ad0b190c1e241867285df16648ed42e994aa12f452b42e193a612f44e842bf935e32e215dc63f0ce10ad61d983b4855f17341d042a19b8609346704287957e03e2128c2231ad908fe338876e845708ac6ee821b187d08ae114821d185d0896114821d186d07f661b821d18e507e63228e4a82c70ccc5204159849a2daa064cdcb1afa088c61640c1844208ac60f40999af237141118c28805b02641e8809900ae030418a8969005a4a1c11f80c9117600b433a40c18192058c26d402d819200740fc8159005a058c06081df03f2056401680c904f6015a060cf5903ba015c060803b15a618e445682f10ab907e67ac859f0192058c13883af062a1e6c50b849482c70f4404c415981320f4484680c902b2015c278988d075905662e680c902935a9402b40c9813226041e880c90c0a423407bc057130203462418d3e8193015cba783cd0b922aec440409980ae007406486fd0e021c0c04c898104de423423e881101a212ec300859f03da23dc482887d0c8e0b8cb3c40d18132015c064898127ca1c0493d859f211a11f400e8f5903ba077c38186fd0a6e075c2da8b232ce247940d980d10c0a273444083cf124a376cb4f40d180ae38ec5a0838101ad02660ef80c90a8214dc2a281d700ae034435f80990b3e423423a880303f9034600e805701921bf406880f70e060ebc0f588f7079e2c3c4528e3e81ef0dd44bc85e902c503460a481df01921c0c37e85410a6e075c02b801d0b6a38ec5a084db1552089447c81f901a219749ff84b50b3e056407b895a844b015c1e78390829303240a4859f03be14dc02b85b501a208941e78769075e3cb457e422580ae077c0fec29107a50526064805703be1afcb3886fd003a077401e83d3075e3f243c585e9103205220b1d48d0dc261b430481ea8193077c02b8291019104fe5728ae110b5049e09382491cc9032609f80c90b9a2cbc2e78057003a16d41e98231075e0ba41db81dd0c12261c305897d05521afcb3891e50292167c3728f2c827f015c40880c90c0226041f981dd0bf218143018057003a04fc55e8287144225f42418250827f0324302860113020fcc2cf866503ba075c00e813f1302015c2da897d08f228cc04c95590b1a4fec372413f9302167c06486650b9a) (q (ReplayFast.packedGroup 6 0xa5c1478a0f064e280c1ca81b713ca0d3c4c8816b0dee226c82396170b5224ec5058321064a2d9c0118a132a32206c4108f97106e42a4ac0856f01a60f0c1478a0f1eba281c8e284d9141a0d5418b95f114110f0e37b86830d0a1aac392434f82d6155419685a8836f0dcc0168195036e0c9c5018195052e0a3c507896d06f61f6c509905d16623cd45064327832a0c9cbc98372864f00b44f2828f032a0a5c507837906f6284c8558a1914125a6c269882f036f07dc48e8990832b00b414b828f141e284419389e507360d3c1e1893b2c3a06a41bc837b1426029450685911e6a208c40d881d103e07dcab28f971ed2452c81781b7112214bc0698a0b032a0a2c504958b140d0f0e19389e5051e2844b1e8a0e869f0a5c147846e864f0a5c508828f141e0c9c4c8834f140649541ca9799039a24ea1a7c327132200b414b838f07761c0c0b781f7069e07341dec2950f8d0c9e1478a0f052e28441a3838f06f60f24bcc8a130fb624ec82e91e316f6131c1bc819514110a5e0168a04851f00b41b9829714120ef45088327142a2864a5e8f5905e20a3c7554327805a0c9c4c88297141228140ed893b0b7254f4a7893e514150c9e01683bd064e28421dec02d052e282450285b9003a4f9450a89011eb2282c49d8a070cf653c4a9e911513210c9eb618a04852f00b41b985a1140a0c9c50a9671003a1ac450894bd052e24ec0ed96ad1322281c178834710163b7450686df06d50a5e0168327142a007450883732fa61944b388601140a226c26b83bd1092198433c86710d3e42c4418883d07161f741e1829713210f0e016801d14220dccbe996710c0228142dc889b2a7a47441e48a0b0676495436a923500450c9e01683730b420f0ca758a07064e134407e845d11360f3c508884b141a53041f0921e879f00b4503978114090c9e1b983c3064e24ea1e1c02d06e616845028a0b078624ecb56867b140e4a64400886711ad0f0e0168a0506e6117407e8a0b0b72226c1de81f70e660e4c1e183cf0ebe284443487b1005a281475f8ba5068e54f44c843cf8b4248ec369818b09ed0f0e1b986ef0de6284489c8a02877b00b407e845d052602b4c68437582ce224a051c75901450dce01689b0807f00ec01f827086b700b452f431d805a4fa218ac31d06290d367ce96a681ef00b407b431d85960b246b543159baa0b3469e42eb805a1a72137c02d051d083e0168a54841703447d895ee840b05b40a581a483bf134c26c8a6283bb00b410c41d7805a0f0a0d9c02d10f606cc7c5839f241255f450983c90676082c85197eb141906ce2a9839b142a5804abc9124835f391c408838882b70d7439440218b6a619c3b78fb30ce1003e39a81f3001e00840f681871186247436990ad02b505de34186850f9904fe359875281af00b41de40cb89b6248a060d175095d01762268d8e80af3de40f5402d80ba077c0164049af6a0ca2016c02d07a2012402b8d3f005a0f440248057065208ec016805707a2516a016c02d0092015c07c805712f20304016c04900ae260409f805d005a07740bb80cb0c8a035c01b989105d60fcc6ed41779302012418e8056827f017413789808197012425d40c180ae0124186409d8e561ca437c86aa809f24641c440498b820174027804907ca015c3028205001a002c512817713020d341ad85b103ae167c7ac8fcf0a6e06bc7d9404f80922774065404980ae5d041f2805d03ba01241798a1b123262344c386bf062a182404e859f091a13b4060813e8093017402b974110fa06cc1f28049009e5d041d784cd10c22492024c05d03ba015cba0887d07ca210c14881b300ae5d041b988a90092376c10285cd041d0dce1f280570c125234102800b041d0d36016805c841f2ca41d741cf88b6313a065c37500ad017602b823301960d340e7805707ca2a4402e820f30f2377a1a6c5c10197032c1b9805681970d3406581cf152201741e742479cbe091c67043cf949e015c5098a25042262b21bec2f31c8d0d361f2805713020c7640881d285cb169c35982e50d961d4a172c6b30c8e43920e9c53f1c9614fc01a837d0afe09e42d381d305ca25f42cb83d111b616143a5897313550b96172853e83a714fc0e982e58246516a0e9c53f06fa15fc01a834d03a60b9413c89730915074e0e9829130b10b9601a923506fa0d3429f857f0912199413c85a70b061d2c1728b2305d61f9418e905f2ab10c7638281910c3a516c1e7831c80331bc400c437d8a7e516c16f85670a7d0b7e29f82818526516a068c4512c3500d62b2857f0b5a1d2c1be8035005a14fc2d38e4b090611e4068828105be1404b518f2d1472127cb4f85c88b5b14fc725837d0afe00d429f848301a21224241924b05bf00b40d984ff147e28e42d6805d093e16442638549145a27a451a82df21110df61be853e8b93122428d457f81f214fa140c57f0502272201ac565006a0f3c2cbd45b0a7d159e0918e4a8acb159429f4363a14600e41b1456195ba2bfa2aec94f152e29ac5269589134915165558a588a7f19ac0f580c30462015c14a4503887a331c3b9921b0c7112fe309853f0e3e5b02239ce65048e339a20acea31d36107462a4407a4aa058c52e42bda48e580a127c41716a509062fd8852819b519440880cc84330ddc1a941278a0a231c0f886450bc903466e182411cbd) (ReplayFast.packedGroup 6 0x137411a89990042297c013801d14ba189c32a953b0d4629641828834846b0744013423386f60dd40138021064e07444d3823303aa2542119c38f1d6d08661bf835a817300b44d980b8819b18b40ca406b871e438c0ca4027805a0084193806b06ea0dec2de84d90c4e009c52797690cf255dc56540b994820cd44cc406b805a01ac010835b064e16f401684d90aa24e7c4108837103e452c2ca81952c6e5a541de86550cf2127c10797c12512250c20181f680d700b4010835b064e034c03580eb128606542de8815104e1e5459e406b805a034c010835b064e299424f86eb0ff6206c64a85bc804f1bc425d4021805a1cd41938fe100422cc42d290ad00d60d4c9c18377005a290452e829b0c4e3b1a010c02d00421cd43a085b5019a0ce401380b9041e286411a8280817300b4209832708ba530427e80b91df5033639a8fe100420334178870900d60c9c2ab83791432530478095953042213c82e821914ea5a6c2dd421987c250b454340cd8e1201ac39a85b5064e189c06690e50cd608d41198e64819b0c9ca60820f1e0202e61f08a5880d71cd498394fa804f00b439a80210e820ce452e800f251e19e403580cd01d61a0c3428825004e02e4131802d0e6a3f84ba883b91be102e601687350e820ce40108a5d251e19e403580cd0d06003c342882501d6009c10783d51fc202e43479407239207340ca98732d5102e605c82190156048c8d64219805a1cd47f08327032a5d441dc82af1059009e39a928f0d061a1433b97cb104a2a7450e883f0466128c3028e35004e392a035c02d0e6a16d40358a18819b00b424f83272982083c27a88ed13aa2c9a010c02d003a086452e81d5005a086406697d30e6a16d4193834f0042134450c823505be0a4c1be44d189ee48ea1a7c02d1155008601689432ce25f4c30081d10b421cd41a782931022134436a91c103820082268c02d0d9624cc56082de869f2964b3897d30c02286442486d50d9600b44cc8a55167628ba066c02d2ce25f4c30085a10e6a42b48da96c9030e0754066834e843300b410c96712fa61cd400e83750b4226f40e891730b6a0c9c4d9862717ea3b74c1c82d31cca0dc476344cdafee1d4225dc32f213d127e0168a56830701c426e86270d4220ec41a8ff90fe21fdc9018da114b216740c1448b89ba528223cc6050cd902e607580b908b23d9a1bac37b06730c9c19c8479152a2a3c8b981d1149a26941ba81d5129d0dd6b3886b106ea1e7c1bc95431ed2286436f8a7719b62a2223cc01d15220074bc98a4b16622a1c39a832703ba1b4c3a981952ea2169c1068a7529820f8470943bd8cfe1304b4a98cb1062157c3fd965086730ce454a832722e60e3c26c92552b2d0ce61938479077a0ce44d3838f09b20a3cacb4339805a0c9c2a88b312f264a4452489972d0619e42c884d929c2565c310832126120ce21dec3bd123a07721dec16f0dee293c1c781cd07760d5c01683bc88f30e3419384d92b2e0cac0ca446f878621ca1f9c91d07ca0c8c01143e5805a1cd41c6837706a61b4c3a9858f217216fa13fc27f23c50e1635888be864f0fcc4a283e514d20c9c1c28a43072a278c535846f15dd0f461c79798870b0f9423c89ef070a29bc1e8873524a619e41dd919314d60fcc4a28a6909be59fc14bc821106e0a5a23cc02d07e60f940d881e687cb11e4193838514de007453583f3128a50d406a8a4307ca29b439a85a128ca48eca1e8651096e19e4724951088f327bc193838514de0074535838f07ca29b4b3891730d62074452198170ab6266a1f9c3d107e629ac237c327070a29bc23789ef2f26290c00e8a692156299c79a88272ace1f7448e896d133511be1c2832714de007453490ab14ce06c479a881b1f2e50a489c956687e70c9c1f989ef08b7454c0ca43f387a20c9c0ea8a690aa607344cd834708b60f8c41387dd07e5116e0168a69070a29bc39a85b514ca077c4c297c100d708d403581d287e7601c19343efa2d606521f2c37b064d0efe01683be87a32bbc19343cf87924ad490043ab8da6007e591801e870b0c9c1d5837b070a29b21d5c3272ace266c1d58a6b064e1ccc5738a4322722bba1d5d6c3064d0e16399838503a2076c4f7940512890e16534838521464c445334385aace0c9a060c5350b022f640608bbc86e72bc41d583ee869f212433586d509ed0c9e0168a52864b0e741af4319873a5c7214bd56d032907a601681e8851f0d0c0ca41f78c561374ae541b7805a253ca198929214608620cac28f141e0a5c0ca8a15073a06dc4f281f71276512c57d890701aa206c5048a1106323cd4b228325142507de0db89e5051e0a5c0ca8a15141e226c55b8e370cfa264440d903b16f62b2c2e88a0c836f07dc5018297032a285484481b710d626443ee896c83ef00b42db8195142a0a3c507889b064e28441b9913b10d207dc82e8f3516f628341eb8a08864f0a5c1938991032a5b0c50a432786e60d3c5088297032a28541478a0f21aa0ddc2c88326869f00b41b9913903ed0c9e50690a300450c965039655141906de14b828f141e065450a908910d241741bb8f35004628348519532832b0a3c14b8a0f113606541938a03072a06dc4f2834f13220c942a48551141a281c8558a130b2a0e14b16893b08ca28242698b7b0caa04dc4108a0b106e4b3a192c02d032a))) (q (ReplayFast.packedGroup 6 0x101a101c02d04050ede01683b6874300b41d04163805a058a174c02d05d10b8601682e089fb00b4c1a4353805a0d4a27bc02d0ef910a6016842889eb00b456444db805a61c2268c02d0b79132e0168ab8831300b40c444c1805a569a25dc02d138512e60169856894700b499e449d805a60c224dc02d2d05122e0168df288e700b4a234425805a5bb2209c02d1aa1079e01681e6852b00b414a41e5805a07921b0c02d06c1078601681e086cb00b41b243fd805a296a1eac02d14810f36016894286d700b41b543cb805a27b21b4c02d06d10f0601683c0877300b42ec437d805a35da1bac24303290d660168998866b1bbc35b859906371cbc94d9240856b577478a40f1805a03c2153c02d1585056618684850f4e05644e442358a0200143cd41b986ba001a0c7c67f04720a9cace417f805a29820b4c081064d037625c97130d261e9206dc2dd26d20c6a06cc21f1bcd03562248326814715dc2c38754810b19dc3a9407d8e0605ec8b8400780fa253c06a89a5000e028c540818f01b23d6419384dd010903660518a81000e035403e894f14ee135c06c89f901b6139c7b081c71dd5036e19a80a31502001c06a89a500fa253c53b84d701b227e42d98327004201c454b855d0cfa05ec06d8c7118ce2d3c64085c5038256c4b0c40db80fa035404540d9805a06c40f0407d805a0cd406a89a5000e028c54081d509d627e41cd80d901b601f4a8140db9ebe572408780d3022619e4bf191d5287e19443d786212a81036600381d513f2065419a80d5134a0c9c2ac816507360d0c56f90e681ab001c0ed800701462a049f2802d052a065419a894f000e028c54085b314ee135c0e889f9073603642738bbd01aa40c474e81a3032e57fc73e82211bcd03560168007066a028c540894f052a29dc26b81d113f203540ca839b01b2139c68294411d122ef420485b301b601b4a1190490b3a60647dd902d255611647e040db805a028c5408007066a253c0ca829514ee135c0e889f907360364273840901aa34149db8cb92e6a2ef45968c4b149a53140d1819d0fa256c4497893681b30c9c2949562805314441668cda800f2a3c0518a81066a2314460838f02fe03644fc83792a860ddc0dc8a890a923cd43bc881b103e29347cb914b1e66460c5e7902f129e034c06d80dd134a14bc0b48985051629dc19381df07c247bc2128029000d06e619a81b925d22a5c39a8379071e428c36f89a511e22c7c36041b9866a0de41c780a3150216442c98a8914ee428c4c289a5129e137c36040d9805a2a3c0518a810a1a036454b913b10d241745bd8acb1e6a29dc1938a890cd6317206cc02d066a2a3caa1850d071e028c54088c300421cd406c882710421f7441b83c902ee06e4bb4925483732a3c53b84d301462a0446186790d0a1a0c34f87cd238505de39a95c902ee23c206ccb7b137629da051c3350146036454781618736037c263867f2b7206e444895bf0a5e15b424e40d981b2028c0b08a7709da0df20b0c235129e028c0b094d2846b036405184f306f9041e15a856f06b1036619a80a30736037c06c81db134a05948ea82350f5e0c9c4008f590c9e29da06cc0d90146037c0d884992c99036626584bd0986253c53b83270b3e5ab2051c67f13f2028c06c8107151e0dd427783cb14ed0dd619a817f096e2a3c24c894f09f2169c1d2849b06ea2a5a06cc0a3151e0cd44fc8499098e0f3456d8a8f077229dc1e5894f01b24dda1e5c02d066a0e3c0e683fd2776209c3ee83c90ac206521dcc5a7098e126c1bac98d0ca251920c7c38f066905fe54a837b0669041e5478335064e08cc2608551152e0e745a88ad707c5028e4fc817f03aa16dc24c8335129e03642658375100a1fec1dc87951062028c119818e8147167c26580d9093226343508875020e1944310806d0156111c95792a10146150c29a95f886eb253c26580d92e524dd41ba418f866a1a3454b8ea1073a063c774417f896e0f2c0bf894f01b25ca49ba832709da29da1e5c80110ce1fec41884b7066a27e40bf894f077213b41938233080a2a5c586898d12261cb432890e515290ee64a78a7701b23ae454a880110ce1fec418898d0ca25f4cc5f417f866a27e427984f1064e08cc53b817f152d0d6606f82b5116e27842b587af0a5a0d621bfc0df159e460a03ecf61236a01f4089950080fb102403e844307e2461c2bb8fbb2555028e2cf84ed088e348495080a286fb08dc193408589c603f419380852c7d0dd653b83399eb20c9a19ac02d14b90c1622684bd080a18ac8f642f1a6de46b216fc451057b4aac19342af92360652149d11b032908d615e97ba82c320143d98f32815b00b400e8a5d064e189c01089ed046a250c1498a5f0b425f4c4de848b015a138c50c8483306611cc6948da51d5502b601683270526297c2d0801d137a08d44a18a5d091659c4be986010d621cd431388ab14aa13dc4058a59215a5b240b086d519ce02b44244293805a008400e823513da2974193829327ca295432a802d12861374313829b81aa1a8caf18830852700b4b708942850329642ce8519032908d6016802113da007452e81db13320c9c82587ad22460652010c02d064e009c00e823314ba008452b877f03aa250a010c02d046608d44cc8027064e07544a184dd00e200841e58a54804300b411983271286) (q (ReplayFast.packedGroup 6 0x133c53a412d846605140da82ad046606d40558247025a18144af412d9a7e04b41484247836a093411980ab048e34fc7258c2d1b4a33dc07f812f825e008a123c1b50156169c12382c51c8d091e0a28233836a02ac2d382330542091c7518605092e36944b3828284670d040da41db8b4e012413982f3075906d62d382f10d7e330c1788290835306c40314137a57e445a060c4e7064d009e1ad802701822a6409b8a4f035227ec0e681d100462a441d28a8321125e94bd184df10ce15442c785930f2220dca6341a9826e0304a9c8a9882c3076c0114137804e058401181db152204dc19384d9004e058401181db1522030454c835b039a3d344fd4161832a04dc193816109ba030454c802703a227ec039903282c304dc19380c115320d6c54885512c8a206c40f903f2296065439983930ebe14b40fb413786b6030409b800702c227ec54c8f8b032904de1ad80c1153205844fd802702e61bec09b802303ce53c4541840909ce0d8a09bc6fb02c227ec013817306b623240ed8a9103522a2c15c945f14f204dc54141a9804e076c548816113f603044e5416183521bec0b08679004e074454881cd004605cc0608a9906b60e741d28a8328be103c54541a9804e07440d48a9082c3009c0e88a9102c206a600380c115320d6c585831882c3009c0e88a91039a008c0b980c115320d6c37d8161035245c41d28a8283530d4c01381d11522030454c835b0a020c945454161804e074454881cd004605cc0608a9906b623241679225074a2a0c204917111325322060c02702c227ec0608a4f06b606a4119406b904e1f7403541a98e0605cc2da976905ce3f840df85790b0601f4afc416182c2001c22d835a82c306540d8801d03ce2a441ad80c1149e54340d4835b02c22a0c1cd802711d62a2c2a48f351036207c4108f97229620dc0da91830a5e034c145832709b25a5431584230cf257c4a9b40c1804e0d6c0608a9103b6074400e802313f60a36a1a800681830d6c06084df05da2a0c5c5828d2fca0652176c35b072a278c00386f7004e16e407e81e7046605bca2f8a8b0b225ee40ca40c186b616d40138023039a27eca9380070dee058454183cd01820c9c565881b1f2e418a060c35b072a0bb4013978f09d210249f3819530f2030419596df1bfd0f361ad88c909b2134c1938a7905721de4545402786b6269c0138a4f072a15b454881e503d20f34119890f04fe29e4263909b15050f364d3835b149e5e6c54c40278ada009c1ad8a990726269c5488555079a0652013c56d03ca05ec0f48a91134e0d6c01383bb2fc22a0c1c784c7051e05da2b6c35b0ade007400389a7068e0e3c2b689fb079207543eb80230fee1e8488f81948adf269c1ad8a990e660e4c33e828f240115b64d3835b051e06a4787456b849a36522b3c4d3160507f60fe80988acb184430684b28493108420d8c6b049230f206bc0d70ee915362a9854d150d15862c891f48abf3a5420f8e9c888b1114193452990c629d425e8a7e847708ec0e9450f8d6643ba27bc04904e60eb223cc5790c821acc3c64465a9d60c9a212c2dd2db50fae997902707d50b1e1388601078d037e40b84790f0a13da056c29504de065406180df064e02b4212862b07fa19e433f84d90aa2127c4c282c706b6100c2ca8c952c6e207c328914b2421037e06f86790cfe572424f40df852a09bc0ca84651432076c0ea801d06b6143408b81290796001c7af8629093e037c287906709b6349cbef8d308a1f065400386290d6245941ef83e705de2962232c26f143209bc14a80c307fa14a40ca834f06b6157c24f84c70a1e296415c906708ca0d64358800725be4054198455f852a045c7af450f8a92131c4e0881d10423da441b869f0ca212441ef850e8a53165450c835a884b0c9c05683fd077a632c24f8595130a0d6a1f9c27d19150f5e2128546879b0d0c29443c784e2526455e4385a87e0c9a17dc263092106de283887682ef42e48f140f188120c9a011c3cd06ee008c1bd895101e244e40038177068a06520bbc37700460dec4a880f12272001c0db89530dde05da078c1b712a6250407892bd127103c607881b703a224a44a98941065a1bcc0bbc39302ed06de43880f1003a001c1bd837906ee254450c8023057659c4be98735128e42b436e86cb07161ac4328884912961b542a689491af6611449c981722e625020abc70f0ca20e12078c15701e105de1e6915712a5055e1e681dd02ee0f344a681571296254c39983931e6a206c81f876102ee60b20abc1b704f205dc1e689530726253485185a51252155417d89470b264f148208941000e05ec37d98a702ae35c42178f8085f705dc1e686df036e09e44a98733072621c4833832705f6206c81f92152112001c1eb894085f72b2c4a641b782ee0f344a9894d12724ba471b92450b26206c4a58947036e223c565832682ef079c07887351fc20f344a082fb01e22534438802707e60f1c3d58a3106ee008c1bc817687e70f3485598bb07e50f1e1e68941000e59fc1e3882685f70bec1e6455dafa61944b3886b10e260f2437687d9231220dc33c869f096e171a29fc4b7099e0af2294c67d079d14460aa945885775f4cb38860121620aec8e0431b8636166c10743638b622352045c41701fa022a016c02d06c514360168560826700b40994407805a) (ReplayFast.packedGroup 6 0x1e603c802282d305a401140c38186008a21bc4f1004510d62728022886713ac01141198232008a092c1250045048e0918022821f043c011411b8236008a088c1110045045e08b8022825304a4011412b8256008a08fc11f00450486090802281cf039c01140e981d2008a075c0eb0045038e0718022817f02fc011411d823a008a0e6c1cd004503960728022822b045401143d7969a0f5a06dc0db28e10f0e1ae83c2886306ac27a442f800a2152216c5490ac110a61f6850e85cb06d417244238b4e620220ec5e10e0d06260c48062882f0fb46c3425d8a56097213dc00504f508661bb8218806f001401b433d8bda0cf21c0c005070110560028ad0881f001446c4147800a051a206c0051575102e1f69226881300144bd4405800a19ba1ffc5ff29710a8e00282a287f70fb487242a7800a0a9a1fcc0050ce50fc6002866087db001433543e9800a199a043c417010d0f9e20b84fa879b105c1fc43ad882e0ffa1d2c41707f50d6e20b8638864f111c193434b88820c9a1a4c443064d0d062708326864b10e4193431988760c9a189c3e7064d0c0e2778326860313a419342f3886a0c9a178c431064d0bb6217832685cf10b419342e187da0c9a162c3e9064d0ae61f88326855b18bc19342a1886e0c9a14fc631064d0a662198326852310f4193428b887e0c9a03cc079064d01ee03d832680ff01fc1934283881a0c9a13ac40b064d09ce14c817e84d306d43f44253800a28a2126cdf7238d092600286f4848f0014450418d800a063211dcab306950536002884928c90326064814d0452429a103d23b09d607820eac629032901f60ea8022804301f401042018a6a53220e7c6fb02f600841dd840922e2138427492a703be4dec92941c1864e13cc011418b82f61c0cbb48fe10af2160c2c595f882af1bbc20286270aae1ffc93191ed0fee1cb40ab406780ce084a0a2c4c31e15041e3408106826354ec40596c7004d049e05184b480af49ec02b41138d621adcb8a80268207001450c410189da0c9a06fc0df1812040460940df8206041464440cb9a2a334c07f8c64805b0134305928711d200b42128fb6817700142994061800a0182016d87f005900f634a8e82805b00147d5803d30a600b4026860b11d207b40c5939b2f9661ac95585291d4500f60169287009a182c47481ed007a001c88e8194810309d4027c131004500f600286d10dea1c9a016c00504c600f200bc041002e00b4305928711d2428c436402d802e1dcc020800501963dbc30391dd1f7e020421d90a321d606540c380df0cc200b48da804f0176370a06fc00501022a8c04082948197005c3a89305033a414205dced9044e3c3200bc0cb023a02ec00b80cb025209c2065c017017601040028295154501261818300802f02ec3b98041000a199c982973b11d210ec21880df0226005c8da84b8802f005c0ca923b009207bc45988bd09a6032a024c3690dbe00140c540178a3a09e428080050616065400b8079024e053c0a28923247601220a2c0791c39049e03c8e1d03e204741344017800a5dc404180170f09044e982973b01be1b7c13c84310082001433388e901761dcc5918dd902261e147c0817b0626078409482ae82271b7c2c240dfae7610ec02080050cce23a4982866101761dcc0c381131ede1b4423091b5024e037c25d8e87025207a206fd1b5030e1404002878511c6078444484291db236cc6ab82c901bd049e368836a8227044c07b836a82274e5443f835281bf044c2b384bd14e902ee02080050c1608d49438da311d200f433080bb040e008c133826303da09e4212863d291e037c57140bb800a00f412e826704c619847d592870082182c4748da303da1dcc03c987f11de41a421282d5029e232c0ca8b6f000e18a40228e7f000e0d2456e82e0808b39641b88ec2807b61fc3a84005800a09bc01e8a2a800b0014022988d04de06ba022c26f1c8e0bcc0a24005838202ec0029265064e0474092826f0829001605d81cf000a18bc179823b1259001605d81cf0bf200140da804505ca113a022c005047602ea002c26f0176073c2fc800504022f1c0224005800a049a022c26f008a091a100c0bb039e17e413782010d65091e01e89b8839f02ec0e08125023a073c9328489053e011c3018af726be14ec20589b7007a11e44dc41cf83820474137812508920c9c0e782470abe312a123c41b084231220e7c449039e0c9a119c56b196d070611980ba837b06f40e041cf9d3a313420e8e96817709bc1c480bb028b09bc1d640bb807a051405d81ce828b09bc27b4049828a2dbc2944045808a0122119c26f0a4d07060df81c10cb1077e29c97f283b7370c10d8e18839f23d43aa41b583da07c40e9412d893e131c1fe41138ace2c1a027c02309ae28c453a403d84de06d42d285a7007a4a1c096804f03b6044c1938517083608ca089c5a7025a00f42d29287036a013c0e781df0aee168408994130a51073e25b8449064e073c13982491145073e119841d039d08ce65b82531d31013e01e81b5009d077e0da85a70d7e0a441c441b58b42169c01e8577025a181425b89670a524aac0a2403d825a16842d38577036a00f40ef81232f69077e7258d3f1b4a14a4a098144807b1afc01e41b5825a16842d385770652273c25b8529028a4aaca098b6f022213220a2c32703be))))) (q (q (q (ReplayFast.packedGroup 6 0x644a2c83af075a01cc1dad7790546318c0038163868a058a1d7c5870e5a0c4c08087590816098c013808106f6034c52c85c307aa49f481b87ad02fe1fdc00e9163000d06462c3872d013e182c0268279046a07b40a094b9296e05541d6810103221d6420586510cc6009c1bd8a590a26001c00e88cb102e1cfc1da409f813e161c1d7831303da0efc16e94b70d4e08140d2817102de22740f380230eb2102c2c2946d055a21421dfc3af06260efc0b781730992009c268837b14b20f541e583b70f510efe18983df099204161ee80a102825c1c003409f875e0c4c01a804d03da0f7c04f80c308fe1efc1df8205034a079ca5b85671f8a041204fc3af062600d4026823507be0efc04f8171034a0504a5b8fc507bb009c268837b085a29621dfc195064259d41ae8fc5000e009c268862906f6165452c849d23b5027e13c81ed040a009422a858d013e06b40f38023009e098c95043af8c1601341d690a30a225de4151835b032a009c003956106f60f521b7c1bd03cd0db6b3a86ae8143009c268837b23f2296201ac5a70c1601342d183ad0b3e1214243847b0af600d41b681690142095408b95fc81430ebc050808086db009c27b82b51d460b5c12a941e806b169c013804d032a12142bd8279046a07b401a836d2cea0b441ae8b45000e0094314949302e256b21b6c60b009a168c1d681690b4e009c242847b04f208d40f68205039a00940b884970506069419394b72b5a1bdc37d96e507821e3a01ac60b009a168c1d685a70b3e121423d81ed06da00d40f3819d296e052c2b3810486db009cb3a84f7056900d630585a30b3e121423d81e702de069466380350d1e45140f14035890a121c01a433f80b20222151d675297241aa082c027020a0ad426f8806820b099c13181051d4509ee0ca8027000e18a4a49426988fa0eba127c079048318ac74e423d830e091a0f9c37d1d1e2cdc07891d7126229ea0f8c3bf06fa0a5474941d38c0610120dbce7106da3a220bec17d12d504ee0f981f1027605f61b7836d1c8104ee0f981f112d50416661810518a903f60db802480730bac008c01107da05f411e81e3099200e409d81d30206400201cc3ed002205f411e81e30c2e00e400380fd2dd64d54189834a82770fb4008817d047a078c0c3813b0b4e09ecb8a923d017504ee0c38609027508f614a80fc82fb03f401c83ed000a0a544df94bb02fa02f411e417d80220fb420a8fb704e104f60028578807b3a0401e8e7c81fb0044281403985460d4c00883ed000a061c87583fb0ea21ce43ac80fb0d9e533433b80bd018a205cb538039075a05f2008c0050482004412d813c8023004412783dd032a0d4c003833f09921ac412084b707da00147c4884d106e55b433c841d09c60d04134835b01f91076081835306ee13021eec0110547132412085a70da24f5415183fb0b0615f4420424f8022132400280230186093c1c0401180225a9c1a942698b4e0fb41f3824f239d09160d0808a84830fb43a881d3299a04f67db838082771acc1fd4035852a0eba008c5a707da132400880c71f3a0034224813b28e200d209dc4c91f3a04ec1fd87392906169c9c1801106821aa41f68187027a1bec412817d84ea4a9a09ec3fb0afa040c1f680a30546169c00286e726aa17ec38a94e91ee603f612b82868073061c09d817d1b15004615184c90022169c1f68005030e0fec2c18739018e5a1c7ce813b06a600e421180c307ce56c413486770482182400386271ac20b246e5403987f613247ce801b0afa160c2d38fb7108200d2008c3ed0ea2040421b85b10b4e0fb40c382450a02212c36d80c72d0e3e744938b57002a04f409d8471083a5a8c1a980070072004431380fd18f201c41bb8358848b04041228607075a00347ce424587da0914a668422848b16c42d3824508a61ce41ee42458d52091401a456180fe15822c2c543032e0c9a2bfd38f042a01ec193457984ae09840e9456f86ba0eaa20bc4172ae915b622891810cd2123c02083ac8ad703c422145679132139a2b0c07b0049157e79a881d1ed220a466d814128b214e60f381688a6715dc937449782e2125a295c12b28b1149e0cf81e88a3b31ec34c8c7481bf0a5475940cb81be032a28dc275064d145e23e985c8a1f1834262420d841a292a281c4bb0b0e0fea27dc4c50c2218348eb44f986f6083a27bc4df09a112261188489157913d611481948327064c28144f381363af2278cf63011113be0788301069113b6156832c89d70d2c00b832689d304042e344ad8daa12b2273c4510879139646f806088c3194432b846089c31fdc3d0911e89930fb43a8442b8aa222541f086b1085618841fb44c79ec6151c04382f0897b03c418084b289770014061840a8973181c1d644978506151a23cc403231e03c2230c0c3092107e60fc83c90a4a217a1f2c0f106950cb613a834a851310ec2aa838d065a0a241e487d70fb61e8482e933f1e6a050400c800721d60f94546444f89be0e3413f44498626146a223c32d02ce01bc8734443864e50841a444419ec6020a21fc06d088910f607884ae88770dec01340fd81fa1a92043c0fd010d10e607e988687cf03f41f3408381fa020a181c0fd09f103ce07e80f281eb03f407a41e781fa079a14ac0fd052907a607e81e883c303f40f040238606008a180c3010045) (q (ReplayFast.packedGroup 6 0x1554107802d004e182c026985d03d208e40c78679093e045c25e40a1806a00b421d409f806a017c943859d084a1d9202fc035250e017c0ca80070a1a07a42ce842501034e6c3148edc80cb3db430a85e480bf00d4943860b009a61740168279046a017c03281c1236901960ca850d004e001c0f284d106f60d64040817f2d5e0192040c5952bb101960ca94a90742381202fc035250e0134b3a860b29723f8c1b4802d004e09e411a81e502f6011600381952b5a18a47558263292500d6026860b07be00d4032804505460eb4080805f00d302040ca405f80ca182c026804505460eb401a840f003a0d440f8807d00bd0116032803507be0114189810100d201f40ca8081081e007402fc02706f60d641e5817f013e017a040c0070a1a18a491d8081004d01a6032804500d2040491d409f86e603c48ec4069808a0c4c01a83df032a009c03480070a1a18a4040c37b000e009c52c84db05dd01a601a8065008a07840ca8313009a09e411a801d06f60d6452c817f0a9e4b5c1ea86fb02f602dcb6080da808b0194305804d075a01143b2835a80bf0d641e584c106e605fa022c60b009a0eb4032859f006a011436f86d9032a009c003851903e90116305804d075a019401a8fe305aa06543158045011601cc62b8c4d06e2095461f404580d20194305804d075a06543158fe305aa167c01a80c3086e105c013805f04c60954bf1849308a6232c00380450a32130c4cf405f886e06540408089049e017c261817080d301340ca862b006a09e411a833f2c62045c73f89210a1a25bc0334065806a013430581ed0196079403283ad00d2039c071814f004a04dc83540698c16013403283ad0b4600d4099819503da01a437b86fd0e02001c217851903ea009a034c60b009a01941d682a3006a07940ca80cb018609e411a84f100d211540d680a904aa027c0bd81c51026126c6238e7b043e379204fc2352d820282034c04d046a00d413c806509e2182c1d682a303ca065406580c303da1f2443b809f037a01a40508263025e4a82050c1f31241027e026803503ca07b43e4823504f20194278860b075a168c09980cb0186072c1dd8bf31082027c134804e813f013411a803504f20194278860b075a0a8c0ca80cb0186098c09781f30eb2142c86884d909a1019601a81e50266032c061804d0c1608d40f68023013e59d4a5c82d12e2a028437b80650226098c12a92a12bfa1f240c8411383da08d402680350196182c04f94b905a2028409986f700ca07941a896752e2a009c43c8023018609e40278079045e06f401281c508aa02a49e8849b1d221d14746406583ca128c0df80e300c9028601a8133013e0b440f28279046a0da40bd831f0e065b0204fc0cb00460c4c01a81e50266065402681ed07be06dc00389d90a1a044c04f80e701c6009409b97150141027e00380230626030c026860b046a07b41ef804f09ce331c03c82f1037a027c22a84bb0141027e0f688770d22027c3b682868227065406181ed04c6095408b80ad254257f4314869107160eec1e487d70fee44bc7c48113149106de0658023006a04cc0818027036e0a761bd80ac836f032c01a81e502661bdc14e81ed009a008c1898195018609e411a804f198e01e4178822f0e4e06f443b817b038a0b5c22a80a910264f4424d87c1107206da14ec04d04f208d40f680e701c6070c0128137016d08be02682350a8e13c417841f586f60d620c8c27903e60134305823503da064413d94b910f2486c0128547075a0a0a0f9c23525590646393827a826f52dc16b91ca819700d40f440b78e4e0bb42a3409f83da098c3318671016e082201ac09f033a07b40268035013e04dc03d829102d20c6418980cb0c1609e411a819104ce098444e81e302da131c0f9836f101d07ce0268279046a05b426386ed032a01b40fa80070a9a18a40f3822f059e058a0c8c1ed009a00d404f813700f60bc40b483190626032c036860b04f208d40fa819102de131c0f98817037a198c22987590b1907ce3768195000e1534314822f0642101c38286ff172a0b9414a82e308ba0c4414e85670d1a07ca117c22f0f7a1c5a0c8c09f026e05a406581e6826f00d4305804d075a437435897792146032c04f806d04f208d41ef8195004e001c3168137032218b42ab806d30ee100c213914b0c76207c42695210e220d141fe41918aae1bb438781cd108a21344278f970c76417421395210a5e0ff481789f6826f0654305804d075a5de4003862d0aae428c13c8235010e3d8c376870f109e4174b2284d08197027c03680350c1601340b0819501960eb404384dd0c56428c86e97791f06017c01386b1000e1bb42ab813702e30dec24f40cb806a13a204fc0350c16013404f81610322032c0b881010a361614193854105060db4b8394b7070d0db62a08195000e18a41b68213075d0db60f6967506da3f1442885e5004e114c24982611d4a1d1475443af83da0814490889d004a098c7d34171832a182c02683ad00e614441da40cb809a182c06583ad2ef20d6a065c04d075e51640b08279046a07b41898101019656b448a81710f7e05b40cc82a9004a0b8c22a840a81970744a2c8279003a0d74b8396e5078208140b887bf01963e4401243af809a182c0aa83ad09d1064604f8035032211fc2e34191813e06540b0860b009a) (ReplayFast.packedGroup 6 0x7b40318391024a04b40d695ef01ca011411d40638016004c0f6826b00ae051c3468fc31bee064c022820b09562144242861b0562035c15783750c2a15b40f285010336151a009c00b03da015c2488013056206fa009c00b002602240318e92802701a4009800b03ae035e00581ed01121a344bb80eb01a10226005812d01d657ba034c1ed0922004c334800b00ae01a415884c51d6618448eb8b36802707b424881d300ad002e06b81cd03da06dc02b800b035e0114558823b009e004c044400b83da06dc005804d047506de0f697c904d612440e58abd0c8a015c0db86690ce21dc40f680570396035c0e3823b0026002c0e68088839707b42489333054e072a115c3cb046e127a0e9ce47036f1914999840903a606da06bc05703da06bc846829303ca07b40c9826b0cd2198c338805706b6143ca6c80d6839707b40c986690cc609ac02b8abd008a5f2411f850f00d301140df405783da0a9c02b8193045612142748057054e08ac022848900d207b40c986690cc609ac0e585b50ce208bc2c18b330cbe013c13a81690522151c0f2861f02f64f2a117c1cb03da0a9c02b819300d219a4331826b047d08ae03482a703da015c0c986690cc609acbe4823f0395071e0e3804e839701a416f8057025b2cdc7594069854e07b4096859f00d2072c247858908a20934085832c80d304b40b083df062608ac346801d00d108ae0f682a700ae011455884e6825b0a9c0f68057025a139c07880eb03ca07640228ab0825b07b4153810b00ae06540968045092249ec276911d000d04b60f682a70216015c1388abd07da4654013892306f604b202bc12900ad087e02282fa83e70c9c28d8c2b0506084a02bc05705be0a9c0ca81f301aa01142818027053a2cdc6e98c8104523c6a0f9c05705be0a9c0f681f3008a0b140fac1950a06009c14e81c5966e30045ff9895038907ce24897c90396098c16f81950692150c2a0853b2d821dbc59b81c59ba6389c10d8c80830b183493d4057854e06540f681f30216035402280570c320322085c10b0bba18340c2927b038a12420f9c11709cd07c6002898283db0a9c06141d982d20d220e5c5750b02123a0c9c1930921071602281ea837f2b1475541478712051c69f41b9902e183c31a41b7857e08cc20d85f0835b00dc72340e9882203a42574193808a09c20c8c00509760fb402288e68107370c70c821d1e19016e02d816f010505c60c980390ee5053e00383451d7e09ca092c6030bfa078a08dc20f093e5b740bf40498092465c16985470e3a0d92020c67f093d00360ca800d064a0c6402280410191027e1158c2104a23622020c045001a0c6417383250081011e0dc8352808315a413b804117ea0be45a74041861652a2006c045001a04940978271013e002ca4a8abc801b003402281e903ce16dc0208047029e12e41d685fd0236065438a80070ad203241ab913118d9041608282ea829f01140a782951541053e004804700820114a1783cd0b9603fa023c00d008e0fd421c40418082011a099c37b09f9046ea61819481ff03fc0ca411388720f9c0779466808f027c14a804681ff084c0644047808a2a84023409f8c06145a038c0610d0a0532006c045013e2a840068047024a09c2006c071008a027c550860330ba0f34006804b1fc655d41a6835281cf19f40bf409f852a04ba023c2710462011c2794071813e01c414a843681434bbc24f4071813e009c25b804507be01c4023804b01ce10cc08d81950c56028432a859b0d4620cc3f3885908d2496c22686b1093e3f8c1c183cd285e179c30180b681cf0a5404f4071804e0dec03840b799c637147658d2480e3009c107865500e210cc24f81950cfe0c12038c027041e1954022985d0c06181c1d2859d20d246e425b83df016e3b7c1a9815506b21564038872b000e189c31140b78b3a41a412280b706b201c463980e38c56065205bc59d21ba0baa04fc045154202a430182710462011c04d8ebd013d02a6c2e8047078d02863158a712ab619fc4f8856303a2267204fc125025e09c430183c68103083c6b9849e80cb05fc10787f5093d017e2538302808b3edc01a928700be4064003802d004e0654032804504aa098c130804d0102144404f86290141027e0aa816f039a0694b3a82d115ca33bc07f817d22ea0762040c03500be0114305804d30ba0a540b44065806a017c0ca928702aa5ddc003859d084a46d40408da3068a0ccc28883d4808b00d4943805f0c160134c2e809f008a065400381d102c24e6c8da80c11bf2057cae74045813e017c01a92870c160134c2e802d00ca011431082910a2206540038027014302841fe83d50796154c3ce40a1814227dc52595a921ea5f92050c5532a42207c41387f70fba6084b0089ea808b019404f805f006a4a1c305804d30ba00b413c82350a721444a548195124259d40cc804480cb00d4943805f02aa182c026985d005a09e411a81ed02de028416e86cd0a2a04dc0d28561039a1dcc6d184c7035a01947da81e28143027c01a805f02de00b413c8235008b0114013409f806a4a1c80c805f806a017c04f80a106b202a40f2802d250e1b64305804d30ba09e411a80e301ce1bec0bd80b681cf06541ea83a129525d8a071c20f004e065413c82d106a20e84a5486551bd609746eb40db8f9605fa054c3fd06b2))) (q (ReplayFast.packedGroup 6 0xf320b8c00109d505b60008442805b000401640178002005a0b1c0010ad5057e0008a4482b30004163414b80020c6a0a4c001078d051e0008528828b00041d9413d800207ea09bc00105d104ce000988e825b00044f8412580020fe2089c001074d04360008a7482170004b4d4103800263ca080c0011165033e00080ce81ff0004c0040fd80024d6207dc00126bd03d60008a7a81e70004b7c40e980025a72072c001292d0366000947a81af0004a3e40cb80021dca062c0011b01030e0008d0e817b00049a540b780023dba05ac0010cd902ce0008a72812f00044ce408b800229c2043c001041d01ee003800100f6009c52285a1010e45ccb618a7a810f00042ad83472d8629ec39a81890ab901ee0008007068e0f4453a40698002135c26f8a75041e12dc91d843a80c71ddc2c382bc80b74c1c36182ad048d016600092c880af05a40f2403f816a481a01ec001226900e62868194806f225452c4035a8f226a2012c00109f1008e10a8e0f0889004607e985a8003000414a801080375b0406c40118022006c0008ea309be137419c84d08023006c2d383ed002204f40518492802300d4008801b000a06d41f68aa5032602f401180250c1e183430986d3000e094cb3a9369032a00f40598162806b001400d83ed032602f42d38011126a1d5c01a80fa804b008c002801b07da064c05e85a7036a009449a85ff0851009600886cb00ae0632011c01b24760fb400d81e30046001400d83ed0b4e00440008451091a032c129402382061a3200dc00100360654031808b09061204074803f004a009c01183e7006e0a2c06180d11fe645dc49e86e2806f006c153803f000206540318025004602b42da83e7018a03a401b84450a86150429a96c104862484b3a80d6806f00fc000802307ce0a9c0ca8063004a009c074845d0072025a011c01b054e00040ca8063018a16cc1a080730c56008c02c8037189a2efc37b806880b30d6c62a86f7010e2f147b1402380360a9c0ca862b000201cc01f8063018a3aac62a831d010e008cc498112804b006c2418011004a0d0402c93df06b501660ca8025068218ac0318eaa804b004401f800100360a9c0ca80630906227c04584750902031405e83e700b2009407297df297a04b202cc31d058601ec179856100b619640de85070296200c218403f8002006c0ca8063016e120c080803f00b2138c04581d102be3432045c001052a0004079808b032a02dc0f440f3800204040f440e9854e0032072c0110da60ab414f8428804b004400082a7016e07a400680250c5618a422280070a821b4c1c3402580020aac153801b016e07a4241889f018a02f4006845d2ba23a5c75284450bde0a0c3dc80251b32081443c81e681af006c013848301a1030e00082a7003602dc0138483113e031405e8c5500e60a6406180d19d621d1475a40c38e362f1443b81e6816f0004080807318a9025e7558e9b1b3e189410c87b880730a9c00d825b0906227c06280bd0002040414582f303d200e42b040898b6a4fd201cc16d0a0e3ac47558bc70e8a18a42a38eb5000e53349b486fb0dee04dc1e0817c8047006c241889f054e031424080bd0002025c728810d24e201640b6808727520d0417980f30a8e06ac0118767050d006e00d82a7007219a4031827080af1b740084039854e006c0ff80388037000400d805703d2079c0b785b700c606540448341015b2cdcbc44089978a18ac0268eaa80c70a54000403f852a00fc043401b8002015c0f385b700c611cc09d8881094e17749c3817d03160aa400a801b01e9018e153800d070200040318089004e0a540998d0c8113038c1a040638002015c153800d070202b41a08089016e018a044c089000102de0f381e902de16dc0ce81a3052a2c845e282eb205a11bc3da40ad8002015c1f380630516022614a8b1280af00040ca810100e6015c14a8c5480af138c08084b7000201b402b8651032a022c31581d10d4620ec3c9815f021101a67b1808680af00040ca81010c56015c2cf82a7001a12542c085b1032e0134031c2951d55015e080808b0001013681684c4804714dc0114037b02a001a011c53d2fb100060008023000a0fb42d380c3001a6202011c027000210dc21a8023032a0dec24f83bd07f9002e947812c8003015c026800109b2130c8468a7e8003002c00083ed004e018c2fc82030c421944026805703da1a8c418883b0ff6417464a8037021609642628613211a29fc33f8e170dd500de01b8c9880c70134005805700d200041f6843a800307b4248819100ae002c026806303da01a40ca862b04de087c22e8027000213642618a7f02c201f44cf89f30ab20d0c03a839b02ca439a000cf0919ba36f43298001070600c40a44069832a18ac0568041093e1a340a2406383da12442fe803904f205c4005805703da09bc10f850f03ea0136026805703da018c24885fd09f5018e02680570bf213ea026c4510976009c02b81ed211a0134230848f0b1e0654b1b84d0809b002c09484510b66002c0f681172bde018c3ac92a1009a179c303860b247a0564af784510976009c074800b00ae07b40ca8f41015a18ac18783830e8a02da026c1ed00c64524005811701a211440748057075a013407f40638016045c06895ef08a203a4301840d008a03fa009c2a70089002e84680130016) (q (ReplayFast.packedGroup 6 0x3c0c67483d300d217b40588ecb1d7634ac001811500561472058c2c90596358c05b8f1e80f3108406a40318d3212dc01880790226054c48b8d09016223ec65e411384de01e6018862107be12dc20d80d50bd61a5c34c803300f2095c12a8ce9193a029e7be8ca3043a065203cc06900621a642f5841b006632f412d8d9b096e054c31083df01aa01e40ca8f4108cd00c6092825f266609642f5841b006100ce034846300664b8a018ccc31b3e00c4034984c813b005c30180b480e719f4528405f8182058a00fc37b00d5006e21d801b00be074400f8195071e006c00390e30fae1fdc92186b12ce2053a00fc01b032a017c0f8856f24760d4c00683370ade061c2d085b1003e0274039963118c62d3c98381990099027604e805b80b60a7c156813e813b046c222401f8ade061c2d085b10346065c00f8bd504961b3c361824680bf006c02f809d014e009c0ca862b247602b614a80ac814f029c04e89a9012e60ac5ad90f7122503de301847701860af204ec0a700360074003805f0c42033421d80972fa6040c328809c814f10ec00d8113003a017c31081f10e82168491d806b001a35c40538a8d01c6046c222806d02760d4c1f586b101ed04ee00d801d03e248ec0068d71151a153c89c96e514a2111c0ca40a780be038c0f88113003648ec00685a100be188408d844500da029c1d583930e660c840fc40a78036044c02f8621030e029c82c87510e461ce41f48816814f044c0f8801b247600346b8815d06a6061c02f86210b42046c222806d020607843a0806b003a1ac436786c307d6091c53e86f91e861ca40538a492d4e0bf417f98af2dfa187a08dd73904ea1b4c36786c30479044e00d805f0c42001c066843b02061d0403583470ab602ec03481f12d860df41e487d50226100c297817121ce003421f4113950a1fec59b9184820703040d740ad818202b202fc06900be065205dc5a10aba0e2c09d82ba813b317c4cf405f813a006c02f801d1352233407a837b004e16844258a8d0a9e040c0ee83510da64f7c528875307d2583439b80bb04921e8c391863b055a0f8459a410380360eac0ee409d803602740ca811306420cdc0814113832a0e4c399875b079248043ea87d7207e1e843af85310a4a5ffcc15410386a60eac21d409d87263eb4003405f800e234c003838f0036438c3eb87f709c2490c4d486b106f659c4013401b80be137c0ca801b013a001c3148102813b006c0f4809d0346044a04ec7090036079c2db81e900be137c0f8809d031a064408d80f102a21c8438f819f2dbe011c5c382cd1805054600d8113852a3a1a04ec19502de16dc0d58073013a044c1a4804503b605440cf8ed882a31fbc0d28bed1a6d044e2db816f03560654039809d0e12044c9468721008e3c541668d5e8227067c084c2951cf902760ca80d5064e011429a82832b6e4e3c3f780b707ed006e0ca801b044e0884315862103d20d14003833706a60cac0f3805f09be07c404e800d2de2044c40d903f02b61bb437d86f7237a294204ec16f0b6e07c40ad85370a821bec2bf834b008a35d200dc1e9032a0d14003833706a6060419582d90642079c0b785b700be137c0f8801b00da067404e8109072e2fb4c3b8151052a3a720a8c04d0541042626f85410df61bdc528815f16f6209c4108795106e042435080d30cf219ec2598a46813b01b426f818d03220034179828b2de2044c41388210f2a20dc08486a101a619e422b809c803707a40ca8345000e0cdc1a9818106560b6419081e702de16dc02f84df034a08140a881550226208441b86a10cf2006c0c68191023603c444c8201053e115c0dc8546803706542db81ab00e605b42a08535052a006a0d5c2951895040ebcc838b2cfe208441b881f0fee154c4bf86a10e2e1c4432886790dda1bbc35887750ea2040a0bac39b131d017e02f81e6823706441bc810a80bf07a40ee829502ea017c1ab86fb02f6043426b838f0f8e0eec549913b176a219c01388370da6046a0bac05f14960e540f481952fca083419587d50f8a40fc17a908915260dec2908101004d042e0c6800d01e2111202fc05f0216292a02fc175035a01a41c781ab2ed23bac0c6805f03be00820d5c38f000e01a40d541ad82ea001c08581ad149506be0788170835b0e2c03483bb035706ac5494175800e116c4fb410b800e5b143eb87f7071a1f543e283ee80f7428c0ee406b80d601ec085839513c6001a085c02700f601ac034817501ea0e6413f8097254a0ddc08590a306a505d6855838d089e02cc04b835f020324741a9407b821a01ac03d8175003a0404013812d000e0aec2d081d1065e0e2c04b855b0ab905d607a807b00d604b40e89011012d01ee035807b257a03d203dc01d051a01ae034807b004e01ac0af810d012e074409681ad01ea1c0cbe991890ca205d20d6c1d1025a05cc2d8806929e2022c0d6800706ae15bc91d835301820654b319307009a0cdc5ea41ad873e06ae0ea8fac82eb19e47248f3280d7057c013807b012e05d42dc819b000e01a4052806b0225066ebc981e682eb01a407a9415000e4c440ba80b282374c2c1fb407b80f6057c013913903b90006000811a8103000404040a9800202a2032c00100c9017e000805e832700046aa4191800210e20c6c0010605062e000826c8313000475e417d8002) (ReplayFast.packedGroup 6 0x2d6c41d905d0092135c055404981b20d4c35e804881b3007c26b811301e5032601880d7024a096400580090ca2009c01d8321032a10ec043859b01b212dc34f8831107620d43fd905d0f76032404786bd0d6e27041a9804707fa0d441ac81c1074208b206cc195018a024c31580d48197534c24f4093819636f419e8092818b031404340d582520352049ce5919ba36f4019c0951d7500c6005800901ca04943288027007600c412f81490bce180c06c835301c6046c01580931d3a0c84090803309b204348f280b30d6e001c023801d012e065407a807d00ea2d2c0964033997600cc74b41219976118c74b4093810e03142cd8cdd0d3636f45f38ef717d23aec3a1883708be024c2b8411b803e006c26b80f3016212741a881950c56008c49140e38076009c0728009001600c4092825f0292179c30180d906a6194425b80e3003e03cc0898821106e2d6a089c01f0b36006c25b808f032a01e4315801d0217030400040f3803e166c00d869b10764174047835100f20f5400e817f0de65512071c0d9024a097c0158cbb1d4e3664c238ecb1a0d036609286510d7a036425b804900561a6c418883b0ff641741c180c9896e021c52c91e507fa32549cf83010a46461424f4049803629648f2851f0192012206cc6bd024a097c065802b003629648f285270a3d032e1c182cb010e326c6de84631b7100c610c8030819306840f440ab80120b2c6e1405585963702018c3530876002c0048651004e00ec04380310186180c02a80ab096e031626783e5026d02ae043859b0156001c0478821016f20dc0ea869a81572af41a8819516ee02761ba81211245015601880c30c06021c55e80ab0ca200ec26b80b700aa021c26b80270b36002c0048125007611b4226849f01e202741ae834b018207a204ec02701621272018c027010e166c55e80ab00160494328803b013a135c05b80310fce11ac23683df0896113424f80f1096a03142224031810e135c01840b7810e135c05b87e71066038c34d40b7810e135cb42846b14b20f7c058d77b23ca07a204ec087157a02ac0928651004e00ec05f809d007a02c43f3968514b25dec8f2835907fa156411c40b1810e133c41980a7ad2a065204ec027010e166c005809d0602082204ec087024a194424f8137089a11b402ac7e7006320cc34f400b81ca03cc2fc863f0c82190c02a80d7006203a400584c5013100c6079805501ae02ac31f85e10bf2188400480e50ca2009c01d801f0036135c2cd86a3106620ec3f3905d08d60f7c0188873011f001c24e966b23ca0ff2018c0311d65015607986430c7e19142f085f90012039409280e9098a21cc02a8263052a023c04c8b371cd633b46e98f07012a17dc1658eba81330c0415e408f832a003406582bd0389015607280f30c8a17e42628009024a00ec0a483ff008a147c02a8cc31c6a352c74d80950be63e94b3b40558036249452c4009832a00ec00480f301d2191431f8c0518063c9473684bf21810026092803b00123c7475a8e2904c608746ea4015804e01541bd84d106b2217426987de80130364072803b0132023c384835706ba011c10b8009002a526c1529084813363a4003408f81ca049401d808f04c60844109835105fe3d94658835280f3006c03c408f80763ad203ccb7b07f901de3588054807700ec3588321004e001c0ca862900b31c44423885900ab1cc41bd80870caa5522028c027032a001c00f86290e22195426b911280770bac16e83510e4209e4028803b032a52a4064403b80a20bac36b86d90d8e0b74390871d02b609e402c8055007613c4220811f024204f410484ed0582179202ac15902520a540ac405185d60b741a88721172e01440ca8bf5172e08749e58ba080a32fd427a8b4e80930644085401f803e021a018c01b01cd00ae092933304b2367c092825f005609640018cb9006204ac6034031824a0964015825f000632e40068cb7083e08a403b80530232321a015c02b2666049412c80310bda1884c2a83071d76090c6fa82c905660b2c60c8c4318a604e417f8fda805700ac018c08f292900ae09282592666097c01581590e9a17b41838ebb0c56087411382ab056605a46f886211d0e0d841b586fb05fe0c2408d8baf1762151a015c5ed2666049412c802b01223b2c18382ab0c560874113816909aa0d8416582b31bde0bfc73b402b8006049412c8f8f02563412001c0310092049412c86450006027474d40038092049412f933304b21a5c25b8069009e4e1c65f8d9d18a26154001802a80931a64758806900620a9c12b825501621a640248cd91b7617b402881151efa34747088091043a0c1a028c699096e188403c8c6a80930a9c018825704aa02c434c8049193a0264606802b00a201547a08ca281330a9c12a82570d32012464e8031014e02c2024c2a70062095c12a80b11bee1a6404c8091016e17b4c2a83071d9618ac10e822705960acc0898f7d05e205a45ce8e031c4601246fd4113844e0894630940318b102de15382550d32374204cc2a70062095c12a80b10d32188405b8cf5022a0bdc04c8194816f0a9c018825704aa02c434c811305920b2c05b811505ee08940ca40b799e202dc69641138bda0a9c018825704aa02c434c8ebb000600ac08981291829044e34c8621022a0bdc0fe819481631a5c34c84b70c42)))) (q (q (ReplayFast.packedGroup 6 0x941fe8593227e16ea012c00b06b2170c01b8f33004900de004802b004a002c1ac85c3006e127c0e883b70eb6132c1a787330f6621ac1d894550ebe0f5400386ed06ae212c91d87290e4a065452c9223018100de2508ba4805700240138655054e166c3ad800b06b200dc003800303a205842e184cb09ae38dc1dc947f103646d4006802a806f0024013859b0caa002c1ac8733006e07442e183b7076238dc1ea88571f36406a01bc3fd0012134c013859b00160d645bd92a5103a0f5442c8077203500c64688008805f030424f402b8012166c358808e804b002c0b0835880330c9c00684448017002400c800a804718ac15b401f80121ac43688036803300243ad8023098200940038019004e1954032833514b1006600480190eb6008c260849f004a001c00f85c50dde11340ab81c1245e00243968b70803f48ec00f40258046127c3ad84c10032009408383cb00fa16ac056402580123c4c91d8027000219540dd8f8d1e21008e01180190eb6039c78980df0865008e00485b103021d6c91e80230866030425281e10ab20094003802b07aa1bec0bd8f8110ca29640be83e117c500ae96b8194804b0ea49a74023803200243ad923d2476009c061918a803f00243778709004e19540a591b50939006625b923b0012135c03e83cb096e46d4013813714b213fc004872f0b361d6c0d483730b5e19e4225853e80170ff42698555227e4ef2004c087004a01ac004800b039a025a009d5ab0329002e004801301ea002c0038347003e043400c815f02f60eec011838f02ed008e25b8043028e03ac9a1843c8017007c0868025004e0024bc9800a8027007c0868555051e004a00fc009004a01ac03e4009825a002400d810d02c2025c004810d011a3e5c3d987d510d6007c0af96c5000e007484480f4803f0594004810d0036007cab88006803f060401280272272081c91d819506a6022c01781c080130024bc2812c802719f41ce83ce80130094013812d012e0024059924501ea0ddc1a9891d08b6001a004c02500f6009a001c37b07fa001c32a84d30b3659ac4108837032a18a435140018076009c004800100060d4c00f950d000710ec04380030002188400480270076008c009802b096e134c8da83fc8057021c32a8f230b361a8c15a883b001a417404740238012009c043865517f609e4000819506a212fc1d08e24803f021c32a8f2305960b346e883ff1acd004e013800700021884190849d00b1000e0048027007609bc06840018002000c0048069004e00ec011801f0012009c0c5865a80070004009803b004e002401881950002524cb9c862b0056012400682b5064e000c08f81ea8093195c07c830d019e2f5a021c4cf09b20432018c009004e00ec00381d5292500ae01382310652000c011c00d056900060ca80010012009c21d80870caa00ec13d82eb30060b6c45a835d07aa29641ac8031004600ac1fe8e750602063c24f402b803a042c0e04023818a3572000c009004e10ec0438655007606540118509005600041a986bd1b9e3c5c11482c918fa33146b2402b810e1954003849d0c523c5a000c0090876021c0138655032a008c018835d06a20d641ea8001005500c63158efc805710ec1a883d506ba0d640ca802700560ff400e80da8057008c0ca8009004e10ec04386550056127c5eb8d1706024632015c087031e009a011c0090876021c01d832114b2479428f83fd04f60504269802302aa0d441ac83d502ce1002011c43b14b200ec0048027010e19548f2905f0ae60ff4269851f0a0206542cd80232c6e0a54043818f093e03c4180834a8047065413882310136010c0c484130139002e144815e8013009c1bd80090c0a049402282630076002c52c94b91249002e0048125008a00ec28f82db05d50026092802b0c060034011800b004e00240548e9d01ee0dec09b40098056180c05a8645024a00c400680230016002407280d7052a0154165804880ab362413e811719e5012614a81950cf217d40248caf07e604547dc8c0b04363282024cecb1d76025447281151f72027a019c5f5006500ae0ca8049005600c40048651004e1d1c1bd84d1010e0104b1b84d306020152024c009006200ec8f2843b00910156015802300160024092802700763a7412c80d701250126013849d003a039a015c02300121944013803b003e006c034859b0d4620c441d903f20ba023c01591e5003a29640bf86bd06a60d4484483d4805701e400f402380460754003402384320d4c13c80310d2e002c072812506ba0d440ca8023001a03ec03380828047065431580e5004e008c015801f00360d641ea80019cea0ff400e800101820f92015c62b0d2e00ac02480d50d2e04bc024c09d157900c60058009024a00c4024800d0c06030c03780ab00aa049430180c3001a01a40ca862b025207ca055c2cb1b8d01be0248603018600c406b812504b2002c00480e5004e0d4c03780070d6a02ac03481950c52398c6e3803319c902ae0928603018600340138f0b1b82397466f8629019a025407b830700360202037c3510422065414a8129185501260058009024a1944013803b0192007c00d84d716b6166c41d905d0fe2023c384804901560d4c02380f301620d640f4819514b2153c00e806f0c56000423c834a815700ec0138651024a002400580c9003e) (q (ReplayFast.packedGroup 6 0x16742728193004e19547ca95eb0f690056004801106b200042678005001605fc2dc8593233607940f48821106e0054015886e802b002406980eb007e127a008c009000200440b083fd002a001c002835700322dec40f914b02e6133c17588eb14b20f84215806d02090066005817f003e442200ac009002a00440b083fd0b2656d40004015801200440b083fd00020014005817f0ca2195401380a5099a2962008c0090002133c002800b02fe00443288655004e1cd405297d314b20ff40f3819b1382494c00388210cf220dc8ad40118012002c0bf80050002133c381801107fa079c0c896bf0b262decada83bb0c42206c00383f70ff6066c07e80a117d60082008c00b02fe0074003800900020334267829b0b85000e0988a588003002c0bf80050e0600540138003002200040b9816106c6030404040018022002c0bf80050e0600040f0817b254e3f82000c009069e002c0bf80150006004401380010032008c0e0801d000e19540ca850d0c52009406280f71db5009607489151d02045c09484b320921b52011c0090382007400380270caa00040ca850d0c523b540748ed28033002c0bf801d00310046005817f0006007400a802701e2004400cc039004500460788003002a01240134003801200540138001000a002c0bf834f07fa2dec40d881d10421fec42c883700060f2c0f381e5019605cc38185b501e23e0401240038012000c1fe800b02fe0014381834f0776006401080f1039e00440314019800a006403b901e802b00541fe800b02fe1cd400287030b6a0d3c01783bb24a605ec33c803b093e008407880118022077a01dc00916f6206c3fd84d326ee4614069840303be151a017c009002a0ff45bd881b0ff6002c0bf8005069e0f2c0f381e5014a032c012c17302d216d4078830109de2e54a84816d0572160425640158012002c0bf8735000a1c0c8b983b7079648ec95d802e800b0054005817f000a0074003802507aa074403e92f906b100560048005004a002c0bf8015004e5f4c91d865100fa030462f849e802b0024002800b02fe0074012874100020054060807d09ae101c0844015800a002c0bf801d000e005405c8023801204dc3a080010caa02040e0803b1da9005600281d1004900160048025001605fc2da83fd09a6008c00a8005004e000400186f7008227041988a5906b205bc7c0404180120ff440e8821106e2164005817f00061bdc00c80770e4d00660048621008246ca002c00900460ff4269859307aa001402a800909a6002c0bf86f72156464ca3293df0ea215d41a986b107ae122c2a240058012001400a849f00460ff4005817f069e19441f483f10ce2016400392910082061462f88ed0e46006439486d302d20d8202cc00907fa134c2c9805107a9005600483fd09a6164c1ea801500ab001c028c55300b10056005817f002a1a143418023004a0d3c37b805102de4a9c0448575078602141754051802a0ff400484d306b215549de8821106e002c0bf86f70d0a1a0c33c834f0086009c00091672365010e33b88250e461944310869a802b00240218025001605fc01183fd09a612d410085870b124bec02a86f725220f5c013800106b20cc44108051002901560048023008612d4005817f0aee0d3c001814d004d010e01183fd004a002c0bf834f0086004607580ef01da19e425381e902de015402e86f701120044282807f0daa0ae41a4405d8012134c2c98007000659ac013882102e220dc31086a080ab00242c998cb0329010e00483d507fa002c0bf80250046010c02a9291000e154c269859300b359ac40f87f70025015600483fd09a6002c0bf85b5004e000400186f72f5607243988f8114b2270418b882100a320dc1aa40438012160c39a80270006070c04440238012100c1fe8b7b10361fec011849f00824a02011c00900860ff45bd881f2296100c269802501e215440e6835900460652021c00907fa2dec40d87fb00a2010c24f405180ba0022021c00907fa2dec40f914b080603c42a881f7032900de948802b8cf2029a012c0250056009c01b8043009302040b04043806e0094015802701020024005817f003a001c00080b9004e1954770803b81ca002424f8137001605fc00e8007008249ec25481c11dad00de00483cb004a00ac01386550002002c0bf801d000e0f542da803b0b3a00dc0b08359017245543d690a9034e03fc7704037804a00ec015800b02fe1674013801d000e078401b86b10d7243741a94037803a00da01dc009004a00ac013859b07aa002c0bf801d000e296426d953b006e002c0bf801d000e1bc401d806d02d248741ac403b89de0e141ef8af4806f101c028402b801200ac1ac834f001605fcbe983e907e219c439a823f2ce2168400e800707aa0f2c0b583db093e1a1403887cd14b2449c1a9402b87960f54004800b02fe058426b97d307e20fa439a834f047e19e4328801d000e4bc405b87ae804b0ff41e583d500120e8c9768b7a801700243ad8733004a0ff42c9800b0796132c1db90248017002401283fd0062127c01b80f10b66134c2c9802b069e002c1ac875b02de00ec1ea96e50de60d9c9c580070a9229642d286d11ae23e0417082488077002c1ac816f001200941fe8031093e00dc07885b309a6164c89d888710d2001c82e86fb1f02270452c40378012) (ReplayFast.packedGroup 6 0x265c00f8017000d007e005800f0022268c0028013002a267c9598069001201b485586f7318226841f18bfd103618843e287fb0e460164369852f005a0d4a00bc04500a1004e007801113462b2c40d8013227a26a2009c00b0026001c007801113462b2c410883700da00da009c00f0022268c5658821106e207c3fb85510006263c0668079132e004c4d497690cf201c2009c00f002201b40314011801e000c4c7800500f9003e001800f000a0582007c005039a00444fb8acb103e001400b89f500ca27cc0078119032a002c565881f2296011431598cb2c6e020c33c86510806049a008c00b000a00540a38021214600944fb89f513e6007c2a489c1123a207c41380070fee1f7400989eb011e008c5fe870d0021009600281cc804300bc1a9401f93fa00c44f940158602003a001c01f002a000c4d18085133d000e01081b10052000c01381948007002c8518353010a000c40d88271c6e1f74542805b014a42ac012802b163900a60ca800b004206c40138085000629f440d88271c6e1f74542805b00be51bc0808006804f0014b858a7f010219fc02a820d0442088c315862902d2001c1ab8c62803f0a9c0058005002a003c18084b7001a007c0148027000e35c4010819500762a4c543867d006900ee01084b7000a011420c806131962a3401f946f00e6012c1a981410a5500d63159695106220ec81f87f10ec614b403d4027804e018c54940298016001400783010052001c48e92910dee061c34186850cee209439183e90a1d00a602e8194803f00140078301002a06c44d18883008a16ec41388210fba20dc00f8029000e00d402f89908053002c00784b725221bdc33c86830d0a010a00fc015134600140078301096e26a4c158066802b001400f843302c2002c02b803b002a06c44d48995133e011c037804d02ae265c3fe800722722c647b483530052268202bc015000a024c0b089a9020e267a00ac00b000a00540e0923a802b002c00285a102c2220cbe983f10e6a0fa411f86790ca2007400396710d6200ec02b95f7134220d436f801506a5024e060800e812310cc00740018176000201ac1750001002600080350011023e2af8008811b07e4000408b82ee0002013c1b30001002e0058026805300a4004408981ba0022043c0010f020022042c37f0011020e5a1800881031f0c004407f8002306c004407b8a96002203cd821000101de09a800880e35734004406fad560022036d2f5001101ae900800080d3242c004406792120002032c8dd0011018ebc0800080c3565c000405fa1c6000202ed1530001016eab2800080b34a0400440579016002202acd6f0011014e5958000809f50ec000404da0ea0022025d1ef001101261f08008808f113400440458b260022020c343000100fe1958000807b0d1c000403b899e002201cc4d3001100be1bb8000805b3cec000402b86460002012c33b0001008e1c7800080430e6c000401b8726000200cc39f000100461e48000801f000400d800f0022008200bc0010016009c0f885a521460d4c00a80071ae21b44875804511c2012c01e80c6802b002400084cf06761c62007c0010016009c00a843d014607c4008800f002e099c22c8133017e12f40ca96a92e5607bcbae8178802f002c013804f002e0092007c015087a15dc232800f028a004475140158022003c0758015028a3a8a00ac00b0056004608b800b004e0044078802f097a10f40b8856528163fcc2994011801600040048123025207c40ca8027001e1264267862b00220054983850e802b33746378d1f00a602bc04880e08023002c004800103e2065431584cf024604a401385b3002212cc2a185412d8200540118f0a802b12c425980110b66005400c85fb0a65008e004862b099e347c142826304aa011413e8ac68033150c2fc804c801f00240ca800f099e18ac786800b001e009c00c93070029006600281170031003e00580050032065401381b101e2007c0118171053e0ab401781151f720444277802d001e02642bb858707b21c843a9400f8002002c013802d0e1207c44bb90ab001e1a0c5b380bd03ca19dc18a8046805f002c01380f102e21c2425e843d241e15dc007805a8047002c078802702e203c400c80050252045c8248038803f002c01740198002002c002802303e2009c05f801f003200ec2d08103023a043c02f8565303100ee005801f003203c40138023000a06c40f281d902e217f408780399f7612f200fc00b00120004002802303e202fc01381b12476079400f80f102d207640b8816d0bfa0ab45928060805f48ec0134023800a06c4011802f0072065401080f100ae0c9c7f396a880730024027801f00ad00be005802b804e16840108464804b498400440238016008c01680268047002c013923b004500660ca835b0031008e00281b103ca008407881d88043002400fc4cf1d45006600484cf048100562b284c4802314d4902400b86f60002002c01b0001000e5bd800880030024005817f000a1c0c000801106b200541fe801d000e000c8c480272a760a02001c009001605fc00a83fd003a001c00080050cf2000c24f940f004e45cc11540038cf2002c0bf801507fa0074003801106b2000400286830d0a000c0f091730306009a001c009001605fc00a83fd003a001c000834f0866000c004801d000e))) (q (ReplayFast.packedGroup 3 0x3c00189fd02ca013a008c00501220022007c00500fa00260088009032a0df4007401180122a4c0ca801b0e66000c020800915260014035808d167201d400a400f800600e4020808a80130014001800b0012003c003803d0e6a0654a5e86291dba0da47f081e4801f002c8c9838b001e5e4c008800b00060654ba88041002637c2008c2a70016000c8c98021001e5e4c9ef86d305560e2c132826304b20654ba880410022004e1068039011500461538ddf194a38a40198d7c801f0794004c1810007002c0078003000a263c00889a300da01140098015133e002495980172f26001c14b966a802f003c00889a300da) (q (ReplayFast.packedGroup 2 0x240008007247600346b8801313ea27cc044814300ee0d4c89c89ea80270a9c0088003001600240078007247600346b880010eb6006411b8a7d00fe01241a98ee722720f12000c00b0012000c008800f054e0004003923b003a00344fe8a851ae205945468049010e0652000c0030012002c01e85590002) (ReplayFast.packedGroup 1 0x2002c91d800880030004004800503810006008800f0006000400380cd0dde014c42287f70ffe533c4f94007854e0044001800f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39664 : (runProg 6 (evenMask 217) (s39664,get4 s39664 0) p39664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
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
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6655 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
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
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h24 h29 h30 h56 h64 h78 h80 h84 h87 h93 h108 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39664 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3684,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z930 u84 84),(R (R (R Z5075 u14 14) u78 78) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1782,(R (R Z6708 u64 64) u128 128),Z1782,Z1782⟩,⟨(R u113 Z2553 113),Z7526,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z185,Z4048,Z185,Z185⟩,⟨(R u23 Z1166 23),(R (R Z5175 u14 14) u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1984,(R (R Z6882 u64 64) u128 128),Z1984,Z1984⟩,⟨(R u23 Z2807 23),(R Z7648 u24 24),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z357,Z4492,Z357,Z357⟩,⟨Z1389,Z5623,Z1389,Z1389⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7108 u24 24),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3042 107),(R (R Z7826 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z565,Z4871,Z565,Z565⟩,⟨(R u30 (R u29 Z1528 29) 30),Z6194,(R u30 (R u29 Z1528 29) 30),(R u30 (R u29 Z1528 29) 30)⟩,⟨(R u109 Z2322 109),Z7412,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z998,(R (R Z5095 u14 14) u78 78),Z998,Z998⟩,⟨Z1856,Z6780,Z1856,Z1856⟩,⟨Z2628,(R (R Z7560 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4132 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1301 u93 93),(R Z5205 u84 84),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2021,Z6954,Z2021,Z2021⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z7675 u24 24),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z392,Z4692,Z392,Z392⟩,⟨Z1413,Z5700,Z1413,Z1413⟩,⟨Z2206,Z7160,Z2206,Z2206⟩,⟨Z3093,(R (R Z7850 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z605,(R (R Z4915 u14 14) u78 78),Z605,Z605⟩,⟨(R u29 (R u23 Z1583 23) 29),(R (R Z6398 u64 64) u128 128),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u109 Z2358 109),Z7434,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 Z1100 30),(R (R Z5128 u14 14) u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R Z1884 u108 108),(R (R Z6817 u64 64) u128 128),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u113 Z2712 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z286,(R (R Z4177 u14 14) u78 78),Z286,Z286⟩,⟨(R u30 Z1320 30),Z5304,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2054,(R Z6980 u24 24),Z2054,Z2054⟩,⟨Z2972,(R (R Z7711 u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨Z459,(R (R Z4756 u14 14) u78 78),Z459,Z459⟩,⟨Z1429,Z5960,Z1429,Z1429⟩,⟨(R u107 Z2238 107),Z7219,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3158⟩,⟨⟨(R u80 Z753 80),Z4961,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R Z1621 u93 93),(R Z6478 u24 24),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7476,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3881,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1133,(R (R Z5156 u14 14) u78 78),Z1133,Z1133⟩,⟨Z1955,Z6844,Z1955,Z1955⟩,⟨Z2769,Z7623,Z2769,Z2769⟩⟩,⟨⟨Z322,Z4232,Z322,Z322⟩,⟨Z1353,(R Z5388 u84 84),Z1353,Z1353⟩,⟨Z2076,(R (R Z7026 u64 64) u128 128),Z2076,Z2076⟩,⟨Z2993,(R (R Z7765 u64 64) u128 128),Z2993,Z2993⟩⟩,⟨⟨(R Z511 u78 78),(R Z4789 u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1460 u84 84),Z6062,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2300 45),(R (R Z7286 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 (R Z824 u78 78) 80),Z5054,(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨Z1742,Z6646,Z1742,Z1742⟩,⟨(R u113 Z2517 113),(R Z7501 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,(R (R (R Z5080 u14 14) u78 78) u84 84),Z934,Z934⟩,⟨(R u107 Z1815 107),Z6723,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),Z7542,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4072,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R u23 Z1172 23) u24 24),(R (R Z5180 u14 14) u78 78),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z1988,Z6893,Z1988,Z1988⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7661 u24 24),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4556,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1394,Z5635,Z1394,Z1394⟩,⟨Z2155,(R Z7114 u24 24),Z2155,Z2155⟩,⟨Z3052,Z7833,Z3052,Z3052⟩⟩,⟨⟨(R Z587 u16 16),Z4886,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 (R Z1545 u14 14) 30),(R (R Z6232 u64 64) u128 128),(R u30 (R Z1545 u14 14) 30),(R u30 (R Z1545 u14 14) 30)⟩,⟨(R u109 Z2326 109),Z7418,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3773,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1005,(R (R Z5100 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1862,Z6789,Z1862,Z1862⟩,⟨(R u56 Z2646 56),(R (R Z7566 u64 64) u128 128),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z244,(R (R Z4144 u14 14) u78 78),Z244,Z244⟩,⟨(R Z1306 u93 93),Z5235,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2035,Z6960,Z2035,Z2035⟩,⟨(R u113 Z2928 113),(R Z7680 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z396 80),(R (R Z4733 u14 14) u78 78),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1417,Z5776,Z1417,Z1417⟩,⟨(R u43 Z2216 43),(R (R Z7166 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z3103 u108 108) u128 128)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4920 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 (R u23 Z1587 23) 29),Z6440,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7443 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1104 30),(R (R Z5132 u14 14) u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R Z1889 u108 108),(R Z6822 u24 24),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u113 Z2719 113),Z7605,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4182 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u30 Z1324 30),(R Z5340 u84 84),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2058,(R (R Z6991 u64 64) u128 128),Z2058,Z2058⟩,⟨Z2978,(R (R Z7731 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4761 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1433,Z5986,Z1433,Z1433⟩,⟨(R u43 Z2243 43),(R Z7236 u24 24),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3179 u64 64)⟩,⟨⟨Z767,Z4989,Z767,Z767⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z6506,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),Z7481,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3885,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1142 u94 94),(R (R Z5160 u14 14) u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1964,Z6863,Z1964,Z1964⟩,⟨Z2779,(R (R Z7629 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z333,(R Z4262 u84 84),Z333,Z333⟩,⟨(R Z1358 u94 94),Z5440,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2082,Z7031,Z2082,Z2082⟩,⟨Z2997,Z7805,Z2997,Z2997⟩⟩,⟨⟨(R u43 Z525 43),(R Z4798 u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1464 u84 84),Z6094,(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u45 Z2308 45),(R (R Z7291 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3250⟩,⟨⟨(R u80 (R Z829 u78 78) 80),(R (R Z5060 u14 14) u78 78),(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨Z1769,Z6655,Z1769,Z1769⟩,⟨(R u49 Z2524 49),(R Z7507 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R (R Z5085 u14 14) u78 78) u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u107 Z1828 107),(R Z6736 u24 24),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),Z7548,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4100,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R Z5185 u14 14) u78 78),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z1992,Z6933,Z1992,Z1992⟩,⟨(R Z2839 u87 87),(R Z7665 u24 24),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z382,Z4584,Z382,Z382⟩,⟨Z1399,Z5644,Z1399,Z1399⟩,⟨Z2177,Z7129,Z2177,Z2177⟩,⟨(R Z3074 u64 64),(R (R Z7839 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u80 Z592 80),(R (R (R Z4905 u14 14) u78 78) u84 84),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u29 Z1575 29),Z6332,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u45 Z2330 45),(R Z7424 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1042,(R (R Z5118 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1867,(R Z6794 u24 24),Z1867,Z1867⟩,⟨Z2668,(R Z7573 u24 24),Z2668,Z2668⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4156 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1310,Z5246,Z1310,Z1310⟩,⟨Z2046,Z6967,Z2046,Z2046⟩,⟨Z2946,(R (R (R Z7684 u24 24) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z402,Z4743,Z402,Z402⟩,⟨Z1421,Z5791,Z1421,Z1421⟩,⟨(R u43 Z2224 43),Z7170,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z724,(R Z4939 u84 84),Z724,Z724⟩,⟨Z1591,(R Z6452 u24 24),Z1591,Z1591⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7451,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3465⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,⟨Z1114,(R (R Z5137 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u109 Z1918 109),(R Z6826 u24 24),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2734,Z7610,Z2734,Z2734⟩⟩,⟨⟨(R Z299 u78 78),(R Z4192 u84 84),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1335,(R Z5347 u84 84),Z1335,Z1335⟩,⟨Z2062,(R (R Z7000 u64 64) u128 128),Z2062,Z2062⟩,⟨Z2984,Z7749,Z2984,Z2984⟩⟩,⟨⟨Z499,(R (R Z4766 u14 14) u78 78),Z499,Z499⟩,⟨Z1443,(R (R Z6028 u64 64) u128 128),Z1443,Z1443⟩,⟨(R u43 Z2247 43),Z7246,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u80 Z810 80),Z5013,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u80 Z1668 80),Z6554,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u113 Z2509 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3601⟩⟩,⟨⟨⟨Z159,(R (R Z3978 u14 14) u78 78),Z159,Z159⟩,⟨(R Z1147 u94 94),(R (R Z5165 u14 14) u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1970,(R (R Z6873 u64 64) u128 128),Z1970,Z1970⟩,⟨(R Z2783 u120 120),(R Z7637 u24 24),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z347 u87 87),Z4340,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1365,Z5494,Z1365,Z1365⟩,⟨Z2090,Z7049,Z2090,Z2090⟩,⟨(R u43 Z3009 43),(R (R Z7814 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z547 107),Z4835,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 (R u29 Z1471 29) 30),Z6116,(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨(R u45 Z2312 45),Z7400,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5065 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1773,Z6674,Z1773,Z1773⟩,⟨(R u49 Z2529 49),(R (R (R Z7511 u24 24) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z991,(R (R Z5090 u14 14) u78 78),Z991,Z991⟩,⟨Z1844,(R Z6752 u24 24),Z1844,Z1844⟩,⟨(R u113 Z2614 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4125 u14 14) u78 78) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1254,(R (R Z5192 u14 14) u78 78),Z1254,Z1254⟩,⟨Z1996,Z6940,Z1996,Z1996⟩,⟨(R u56 Z2852 56),(R Z7669 u24 24),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u80 Z388 80),Z4604,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1409,Z5669,Z1409,Z1409⟩,⟨(R Z2202 u108 108),Z7150,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R Z3078 u64 64),(R (R Z7845 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u80 Z597 80),(R (R Z4911 u14 14) u78 78),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1579,(R (R Z6348 u64 64) u128 128),Z1579,Z1579⟩,⟨(R u45 Z2335 45),(R Z7429 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1091 u87 87),(R (R Z5122 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1875,Z6803,Z1875,Z1875⟩,⟨(R (R Z2679 u84 84) u120 120),Z7580,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨Z276,(R (R Z4166 u14 14) u78 78),Z276,Z276⟩,⟨Z1315,Z5276,Z1315,Z1315⟩,⟨Z2050,(R Z6976 u24 24),Z2050,Z2050⟩,⟨Z2959,(R (R Z7696 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4751 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1425,Z5846,Z1425,Z1425⟩,⟨(R u107 Z2234 107),Z7192,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z749 u16 16),(R Z4949 u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1608,(R Z6466 u24 24),Z1608,Z1608⟩,⟨Z2435,Z7469,Z2435,Z2435⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3874,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1125,(R (R Z5151 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u109 Z1931 109),Z6835,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2750 56),Z7618,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u23 Z310 23),Z4206,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1343,(R Z5360 u84 84),Z1343,Z1343⟩,⟨(R u56 Z2066 56),Z7018,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2988,(R (R Z7758 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R Z506 u78 78),Z4775,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1451,Z6046,Z1451,Z1451⟩,⟨(R u43 Z2251 43),Z7267,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R Z3210 u94 94) u128 128)⟩,⟨⟨(R u80 Z820 80),Z5042,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6606,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),Z7490,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3617⟩⟩,⟨⟨⟨Z174,Z4004,Z174,Z174⟩,⟨(R u23 Z1162 23),(R (R Z5170 u14 14) u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1979,(R (R Z6877 u64 64) u128 128),Z1979,Z1979⟩,⟨Z2787,(R (R (R Z7642 u24 24) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R Z351 u87 87),Z4458,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1383,Z5611,Z1383,Z1383⟩,⟨(R Z2099 u120 120),Z7092,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u107 Z3033 107),Z7819,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z556 107),Z4859,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 (R u29 Z1521 29) 30),Z6152,(R u30 (R u29 Z1521 29) 30),(R u30 (R u29 Z1521 29) 30)⟩,⟨(R u109 Z2316 109),Z7407,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3323⟩,⟨⟨Z906,(R (R Z5070 u14 14) u78 78),Z906,Z906⟩,⟨Z1778,Z6694,Z1778,Z1778⟩,⟨(R u113 Z2549 113),Z7517,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3686,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z931 u84 84),(R (R (R Z5076 u14 14) u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1784,(R (R Z6710 u64 64) u128 128),Z1784,Z1784⟩,⟨(R u113 Z2554 113),Z7527,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4050 u14 14) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u23 Z1167 23),(R (R Z5176 u14 14) u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1985,(R (R Z6883 u64 64) u128 128),Z1985,Z1985⟩,⟨Z2827,(R Z7649 u24 24),Z2827,Z2827⟩⟩,⟨⟨Z360,Z4496,Z360,Z360⟩,⟨Z1390,Z5625,Z1390,Z1390⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7110 u24 24),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3044 107),Z7827,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z573,Z4873,Z573,Z573⟩,⟨(R u30 Z1532 30),Z6218,(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u109 Z2323 109),Z7413,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,(R (R Z5096 u14 14) u78 78),Z999,Z999⟩,⟨Z1858,(R Z6781 u24 24),Z1858,Z1858⟩,⟨(R u56 Z2633 56),Z7562,(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4138 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1302 u93 93),(R Z5207 u84 84),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2022,Z6955,Z2022,Z2022⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R (R Z7677 u24 24) u64 64) u128 128),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u80 Z393 80),Z4700,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1414,Z5706,Z1414,Z1414⟩,⟨(R u43 Z2212 43),(R (R Z7162 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z7851 u64 64) u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z4916 u14 14) u78 78),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u29 Z1584 29),Z6412,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u109 Z2360 109),Z7436,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1101,(R (R Z5129 u14 14) u78 78),Z1101,Z1101⟩,⟨(R Z1885 u108 108),(R Z6818 u24 24),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u113 Z2713 113),Z7589,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z289,(R (R Z4178 u14 14) u78 78),Z289,Z289⟩,⟨Z1321,Z5306,Z1321,Z1321⟩,⟨(R u56 Z2055 56),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2973,Z7718,Z2973,Z2973⟩⟩,⟨⟨Z475,(R (R Z4758 u14 14) u78 78),Z475,Z475⟩,⟨Z1430,Z5972,Z1430,Z1430⟩,⟨(R u107 Z2239 107),(R (R Z7226 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u30 Z3165 30)⟩,⟨⟨(R u80 Z755 80),Z4979,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z6486 u24 24),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7478 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1134,(R (R Z5157 u14 14) u78 78),Z1134,Z1134⟩,⟨Z1956,(R (R Z6847 u64 64) u128 128),Z1956,Z1956⟩,⟨Z2770,Z7624,Z2770,Z2770⟩⟩,⟨⟨Z328,Z4236,Z328,Z328⟩,⟨(R Z1354 u94 94),(R Z5409 u84 84),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2077,Z7027,Z2077,Z2077⟩,⟨Z2994,(R (R Z7767 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z512,(R Z4790 u84 84),Z512,Z512⟩,⟨(R Z1461 u84 84),Z6074,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u45 Z2301 45),Z7287,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u80 (R Z825 u78 78) 80),Z5056,(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1754,(R (R Z6650 u64 64) u128 128),Z1754,Z1754⟩,⟨(R u113 Z2518 113),(R Z7502 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,(R (R (R Z5081 u14 14) u78 78) u84 84),Z936,Z936⟩,⟨(R u107 Z1818 107),Z6726,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),Z7543,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z192 u84 84),Z4076,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R u23 Z1173 23) u24 24),(R (R Z5181 u14 14) u78 78),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z1989,Z6896,Z1989,Z1989⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7662 u24 24),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4560,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1395,Z5636,Z1395,Z1395⟩,⟨Z2173,(R Z7115 u24 24),Z2173,Z2173⟩,⟨Z3061,Z7834,Z3061,Z3061⟩⟩,⟨⟨(R Z588 u16 16),Z4891,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1572,Z6300,Z1572,Z1572⟩,⟨(R u109 Z2327 109),Z7419,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1009,(R (R Z5101 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1863,Z6790,Z1863,Z1863⟩,⟨(R u56 Z2647 56),(R Z7567 u24 24),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z247,(R (R Z4150 u14 14) u78 78),Z247,Z247⟩,⟨Z1307,Z5242,Z1307,Z1307⟩,⟨Z2041,Z6963,Z2041,Z2041⟩,⟨(R u113 Z2934 113),(R (R (R Z7681 u24 24) u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z397 80),Z4734,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1418,Z5777,Z1418,Z1418⟩,⟨(R u43 Z2221 43),Z7167,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R (R Z3104 u108 108) u128 128)⟩,⟨⟨(R u109 Z657 109),(R Z4921 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u29 Z1588 29),(R (R Z6446 u64 64) u128 128),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7445,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,(R (R Z5133 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1890,(R Z6823 u24 24),Z1890,Z1890⟩,⟨(R u113 Z2720 113),Z7607,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z296,(R (R Z4184 u14 14) u78 78),Z296,Z296⟩,⟨(R u30 Z1325 30),(R Z5342 u84 84),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u56 Z2059 56),Z6993,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2979,(R (R Z7732 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z488,(R (R Z4762 u14 14) u78 78),Z488,Z488⟩,⟨Z1436,Z5992,Z1436,Z1436⟩,⟨(R u43 Z2244 43),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3189⟩,⟨⟨Z776,Z4990,Z776,Z776⟩,⟨Z1656,Z6518,Z1656,Z1656⟩,⟨(R u113 Z2506 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3579⟩⟩,⟨⟨⟨Z139,Z3886,Z139,Z139⟩,⟨(R Z1143 u94 94),(R (R Z5162 u14 14) u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1966,Z6865,Z1966,Z1966⟩,⟨Z2780,(R (R Z7631 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z335,(R Z4266 u84 84),Z335,Z335⟩,⟨(R Z1359 u94 94),Z5441,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2084,(R (R Z7033 u64 64) u128 128),Z2084,Z2084⟩,⟨Z2998,(R (R Z7807 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨(R u43 Z531 43),Z4804,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1465 u84 84),(R (R Z6098 u64 64) u128 128),(R Z1465 u84 84),(R Z1465 u84 84)⟩,⟨(R u45 Z2309 45),(R (R Z7292 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3252⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5061 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,Z6658,Z1770,Z1770⟩,⟨(R u49 Z2525 49),(R Z7508 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R (R Z5086 u14 14) u78 78) u84 84),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u107 Z1830 107),Z6740,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2605 113),(R (R Z7551 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z199 1),Z4116,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z5186 u14 14) u78 78),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z1993,(R Z6934 u24 24),Z1993,Z1993⟩,⟨(R u56 Z2841 56),(R (R (R Z7666 u24 24) u64 64) u128 128),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u80 Z384 80),Z4588,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1400,Z5645,Z1400,Z1400⟩,⟨Z2178,(R (R Z7136 u64 64) u128 128),Z2178,Z2178⟩,⟨(R Z3075 u64 64),(R (R Z7841 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z593,(R (R Z4906 u14 14) u78 78),Z593,Z593⟩,⟨(R u29 Z1576 29),Z6336,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 Z2331 45),(R Z7426 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 (R u23 Z1044 23) 29),(R (R Z5119 u14 14) u78 78),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1869,Z6796,Z1869,Z1869⟩,⟨(R Z2675 u120 120),(R Z7574 u24 24),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4158 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u30 Z1312 30),Z5248,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2047,(R (R Z6970 u64 64) u128 128),Z2047,Z2047⟩,⟨Z2947,(R (R (R Z7686 u24 24) u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u1 Z414 1),Z4744,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1422,Z5797,Z1422,Z1422⟩,⟨(R u43 Z2225 43),(R (R Z7171 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z746 u16 16),(R Z4940 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1592 23),(R Z6454 u24 24),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7452 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u30 Z1115 30),(R (R Z5148 u14 14) u78 78),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u109 Z1924 109),(R Z6827 u24 24),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2745 56),(R (R Z7611 u64 64) u128 128),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z300,Z4196,Z300,Z300⟩,⟨Z1337,(R Z5349 u84 84),Z1337,Z1337⟩,⟨(R u56 Z2063 56),Z7010,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2985,Z7754,Z2985,Z2985⟩⟩,⟨⟨Z500,(R (R Z4767 u14 14) u78 78),Z500,Z500⟩,⟨Z1445,Z6032,Z1445,Z1445⟩,⟨(R u43 Z2248 43),(R (R Z7247 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u80 Z811 80),Z5014,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R (R Z1673 u94 94) u128 128),Z6562,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2510 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3613⟩⟩,⟨⟨⟨Z160,(R (R Z3980 u14 14) u78 78),Z160,Z160⟩,⟨(R u23 Z1159 23),(R (R Z5166 u14 14) u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1972,Z6874,Z1972,Z1972⟩,⟨(R Z2784 u120 120),(R Z7639 u24 24),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z348,Z4422,Z348,Z348⟩,⟨Z1371,Z5588,Z1371,Z1371⟩,⟨Z2093,Z7077,Z2093,Z2093⟩,⟨(R u43 Z3018 43),(R (R Z7816 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z548 107),Z4836,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u30 (R u29 Z1472 29) 30),Z6120,(R u30 (R u29 Z1472 29) 30),(R u30 (R u29 Z1472 29) 30)⟩,⟨(R u109 Z2313 109),Z7401,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5066 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1774,(R (R Z6685 u64 64) u128 128),Z1774,Z1774⟩,⟨(R u49 Z2530 49),Z7512,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z992,(R (R Z5092 u14 14) u78 78),Z992,Z992⟩,⟨Z1849,Z6759,Z1849,Z1849⟩,⟨(R u113 Z2616 113),Z7557,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4126 u14 14) u78 78) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1255 29),(R Z5195 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2017,Z6941,Z2017,Z2017⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R (R Z7672 u24 24) u64 64) u128 128),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z389,Z4620,Z389,Z389⟩,⟨Z1410,Z5685,Z1410,Z1410⟩,⟨(R Z2203 u108 108),(R (R Z7151 u64 64) u128 128),(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨Z3080,(R (R Z7847 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z599,(R (R Z4912 u14 14) u78 78),Z599,Z599⟩,⟨(R u23 Z1580 23),(R Z6354 u24 24),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2337 45),(R Z7430 u24 24),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1093 u93 93),(R (R Z5124 u14 14) u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1876,(R (R Z6805 u64 64) u128 128),Z1876,Z1876⟩,⟨(R (R Z2680 u84 84) u120 120),Z7582,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨Z277,(R (R Z4168 u14 14) u78 78),Z277,Z277⟩,⟨Z1317,Z5284,Z1317,Z1317⟩,⟨Z2051,(R Z6977 u24 24),Z2051,Z2051⟩,⟨Z2962,Z7706,Z2962,Z2962⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1426,Z5854,Z1426,Z1426⟩,⟨(R u107 Z2235 107),Z7200,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3143 109)⟩,⟨⟨Z750,(R Z4951 u84 84),Z750,Z750⟩,⟨Z1617,(R Z6468 u24 24),Z1617,Z1617⟩,⟨(R Z2456 u64 64),Z7470,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3875,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1127,(R (R Z5152 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1939,Z6840,Z1939,Z1939⟩,⟨Z2754,Z7619,Z2754,Z2754⟩⟩,⟨⟨(R u23 Z314 23),Z4208,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1347,(R Z5362 u84 84),Z1347,Z1347⟩,⟨Z2067,(R (R Z7021 u64 64) u128 128),Z2067,Z2067⟩,⟨Z2989,Z7759,Z2989,Z2989⟩⟩,⟨⟨(R Z507 u78 78),Z4781,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1452,Z6048,Z1452,Z1452⟩,⟨(R u43 Z2252 43),(R (R Z7271 u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3211⟩,⟨⟨(R u80 Z821 80),Z5044,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6626 u64 64) u128 128),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),Z7493,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3618⟩⟩,⟨⟨⟨Z176,Z4012,Z176,Z176⟩,⟨(R u23 Z1163 23),(R (R Z5171 u14 14) u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1980,Z6878,Z1980,Z1980⟩,⟨(R u56 Z2795 56),(R Z7644 u24 24),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z352 u87 87),Z4460,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1385,Z5614,Z1385,Z1385⟩,⟨(R Z2100 u120 120),Z7101,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u107 Z3035 107),(R (R Z7822 u64 64) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z557 107),Z4863,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u30 (R u29 Z1523 29) 30),Z6160,(R u30 (R u29 Z1523 29) 30),(R u30 (R u29 Z1523 29) 30)⟩,⟨(R u109 Z2317 109),Z7408,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3326⟩,⟨⟨Z908,(R (R Z5071 u14 14) u78 78),Z908,Z908⟩,⟨Z1779,(R (R Z6698 u64 64) u128 128),Z1779,Z1779⟩,⟨(R u113 Z2550 113),Z7518,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3688,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z932 u84 84),(R (R (R Z5078 u14 14) u78 78) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u43 Z1789 43),(R (R Z6712 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z189,(R (R Z4052 u14 14) u78 78),Z189,Z189⟩,⟨(R u23 Z1168 23),(R (R Z5177 u14 14) u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1986,Z6886,Z1986,Z1986⟩,⟨Z2830,(R Z7650 u24 24),Z2830,Z2830⟩⟩,⟨⟨Z366,Z4508,Z366,Z366⟩,⟨Z1391,Z5629,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7112 u24 24),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3045 107),(R (R Z7829 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z579,Z4876,Z579,Z579⟩,⟨(R u30 Z1534 30),Z6226,(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨(R u109 Z2324 109),Z7415,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1003,(R (R Z5097 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1859,Z6783,Z1859,Z1859⟩,⟨(R u56 Z2641 56),(R (R Z7563 u64 64) u128 128),(R u56 Z2641 56),(R u56 Z2641 56)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4140 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1304,Z5213,Z1304,Z1304⟩,⟨Z2028,(R (R Z6958 u64 64) u128 128),Z2028,Z2028⟩,⟨(R u49 Z2902 49),(R Z7678 u24 24),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 Z394 80),Z4708,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1415,Z5756,Z1415,Z1415⟩,⟨(R u43 Z2213 43),Z7163,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z7852 u64 64) u128 128),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4918 u14 14) u78 78),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1585 29),Z6432,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 Z2361 109),Z7440,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1102,(R (R Z5130 u14 14) u78 78),Z1102,Z1102⟩,⟨(R Z1887 u108 108),(R Z6819 u24 24),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u113 Z2714 113),Z7593,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z292,(R (R Z4179 u14 14) u78 78),Z292,Z292⟩,⟨Z1322,Z5311,Z1322,Z1322⟩,⟨Z2056,Z6984,Z2056,Z2056⟩,⟨Z2975,(R (R Z7722 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4759 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1431,Z5980,Z1431,Z1431⟩,⟨(R u107 Z2240 107),(R Z7230 u24 24),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u30 Z3176 30)⟩,⟨⟨(R u80 Z756 80),Z4981,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R (R Z6490 u24 24) u64 64) u128 128),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u80 Z2476 80),Z7479,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1137,(R (R Z5158 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1959,Z6857,Z1959,Z1959⟩,⟨Z2777,(R (R Z7626 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨Z330,Z4248,Z330,Z330⟩,⟨(R Z1355 u94 94),(R Z5411 u84 84),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2079,Z7028,Z2079,Z2079⟩,⟨Z2995,(R (R Z7768 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u43 Z519 43),(R Z4792 u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1462,Z6086,Z1462,Z1462⟩,⟨(R u45 Z2303 45),Z7288,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3237⟩,⟨⟨(R u80 (R Z826 u78 78) 80),(R (R (R Z5057 u14 14) u78 78) u84 84),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1755,(R (R Z6652 u64 64) u128 128),Z1755,Z1755⟩,⟨(R u113 Z2521 113),(R Z7504 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z941 23),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u107 Z1819 107),Z6727,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2602 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z193 u84 84),Z4084,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1241,(R (R Z5182 u14 14) u78 78),Z1241,Z1241⟩,⟨Z1990,Z6897,Z1990,Z1990⟩,⟨(R (R Z2837 u87 87) u120 120),(R Z7663 u24 24),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z380,Z4568,Z380,Z380⟩,⟨Z1397,Z5638,Z1397,Z1397⟩,⟨Z2175,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2175,Z2175⟩,⟨Z3067,(R (R Z7836 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R Z590 u16 16),Z4901,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1573 29),(R Z6302 u24 24),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 Z2328 109),(R (R Z7422 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3817,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1014 u24 24),(R (R Z5115 u14 14) u78 78),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1864,(R (R Z6792 u64 64) u128 128),Z1864,Z1864⟩,⟨Z2648,(R Z7570 u24 24),Z2648,Z2648⟩⟩,⟨⟨Z263,(R (R Z4152 u14 14) u78 78),Z263,Z263⟩,⟨(R u30 Z1308 30),Z5244,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2043,Z6965,Z2043,Z2043⟩,⟨(R u113 Z2937 113),(R Z7682 u24 24),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z398,(R Z4735 u84 84),Z398,Z398⟩,⟨Z1419,Z5786,Z1419,Z1419⟩,⟨(R u43 Z2222 43),Z7168,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3105⟩,⟨⟨(R u109 Z659 109),Z4934,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u23 Z1589 23),(R (R Z6448 u64 64) u128 128),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7448,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1112 30),(R (R Z5135 u14 14) u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u45 Z1892 45),(R Z6824 u24 24),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2725 113),Z7608,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4186 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u30 Z1326 30),(R Z5343 u84 84),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2060,Z6996,Z2060,Z2060⟩,⟨Z2982,Z7744,Z2982,Z2982⟩⟩,⟨⟨Z489,(R (R Z4763 u14 14) u78 78),Z489,Z489⟩,⟨Z1440,Z6012,Z1440,Z1440⟩,⟨(R u43 Z2245 43),Z7238,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3201⟩,⟨⟨(R u80 Z808 80),Z4992,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u80 Z1657 80),(R (R Z6532 u64 64) u128 128),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u113 Z2507 113),Z7483,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3582⟩⟩,⟨⟨⟨Z141,Z3974,Z141,Z141⟩,⟨(R Z1145 u94 94),(R (R Z5163 u14 14) u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1967,(R (R Z6868 u64 64) u128 128),Z1967,Z1967⟩,⟨(R Z2781 u120 120),(R (R Z7632 u64 64) u128 128),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z341,(R Z4276 u84 84),Z341,Z341⟩,⟨Z1360,Z5452,Z1360,Z1360⟩,⟨Z2086,(R (R Z7035 u64 64) u128 128),Z2086,Z2086⟩,⟨Z2999,Z7808,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z542 107),Z4806,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 (R u29 Z1467 29) 30),Z6110,(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,⟨(R u45 Z2310 45),Z7398,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3255⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5063 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1771,(R (R Z6670 u64 64) u128 128),Z1771,Z1771⟩,⟨(R u49 Z2526 49),(R Z7509 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z986 u84 84),(R (R (R Z5087 u14 14) u78 78) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1833,Z6744,Z1833,Z1833⟩,⟨(R u113 Z2612 113),Z7552,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4120,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R Z5190 u14 14) u78 78),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨Z1994,Z6935,Z1994,Z1994⟩,⟨(R u56 Z2843 56),(R Z7667 u24 24),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z385,Z4592,Z385,Z385⟩,⟨Z1407,Z5650,Z1407,Z1407⟩,⟨Z2198,Z7146,Z2198,Z2198⟩,⟨Z3076,(R (R Z7842 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z594,(R (R Z4908 u14 14) u78 78),Z594,Z594⟩,⟨(R u23 Z1577 23),Z6340,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2332 45),(R Z7427 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3828,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z5120 u14 14) u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1870,Z6801,Z1870,Z1870⟩,⟨(R (R Z2676 u84 84) u120 120),(R (R (R Z7577 u24 24) u64 64) u128 128),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4160 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u30 Z1313 30),Z5255,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2048,(R Z6972 u24 24),Z2048,Z2048⟩,⟨Z2957,(R (R (R Z7687 u24 24) u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R u65 Z434 65),Z4748,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1423,Z5814,Z1423,Z1423⟩,⟨(R u107 Z2232 107),(R (R Z7172 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z747 u16 16),(R Z4942 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1604,(R Z6462 u24 24),Z1604,Z1604⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7464,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3868,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1122,(R (R Z5149 u14 14) u78 78),Z1122,Z1122⟩,⟨(R u109 Z1925 109),(R (R (R Z6828 u24 24) u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2748 56),Z7612,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u23 Z308 23),Z4202,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1341,(R Z5353 u84 84),Z1341,Z1341⟩,⟨Z2064,Z7012,Z2064,Z2064⟩,⟨Z2986,Z7755,Z2986,Z2986⟩⟩,⟨⟨Z501,(R Z4768 u84 84),Z501,Z501⟩,⟨Z1446,Z6034,Z1446,Z1446⟩,⟨(R u43 Z2249 43),Z7255,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u80 Z812 80),Z5018,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6566 u64 64) u128 128),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3614⟩⟩,⟨⟨⟨Z161,Z3984,Z161,Z161⟩,⟨(R u23 Z1160 23),(R (R Z5167 u14 14) u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1973,Z6875,Z1973,Z1973⟩,⟨Z2785,(R Z7640 u24 24),Z2785,Z2785⟩⟩,⟨⟨(R Z349 u87 87),Z4442,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1381,Z5593,Z1381,Z1381⟩,⟨(R Z2096 u120 120),Z7078,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u107 Z3028 107),(R (R Z7817 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4839,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 (R u29 Z1475 29) 30),Z6126,(R u30 (R u29 Z1475 29) 30),(R u30 (R u29 Z1475 29) 30)⟩,⟨(R u109 Z2314 109),Z7405,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3262 u128 128)⟩,⟨⟨Z883,(R (R Z5067 u14 14) u78 78),Z883,Z883⟩,⟨Z1775,(R (R Z6686 u64 64) u128 128),Z1775,Z1775⟩,⟨(R u49 Z2531 49),Z7514,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3759,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z993,(R (R Z5093 u14 14) u78 78),Z993,Z993⟩,⟨Z1850,(R (R Z6763 u64 64) u128 128),Z1850,Z1850⟩,⟨(R u113 Z2617 113),Z7558,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4128 u14 14) u78 78) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1283,(R Z5199 u84 84),Z1283,Z1283⟩,⟨Z2018,Z6942,Z2018,Z2018⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z7673 u24 24),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u80 Z390 80),Z4648,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1411,Z5690,Z1411,Z1411⟩,⟨(R Z2204 u108 108),Z7154,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨Z3082,(R (R Z7848 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R u80 Z602 80),(R (R Z4913 u14 14) u78 78),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u23 Z1581 23),Z6386,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2356 109),(R Z7431 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3832,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z5125 u14 14) u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1879,Z6811,Z1879,Z1879⟩,⟨(R u49 Z2688 49),Z7583,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z283,(R (R Z4170 u14 14) u78 78),Z283,Z283⟩,⟨(R u30 Z1318 30),Z5295,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u56 Z2052 56),(R Z6978 u24 24),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2965,Z7707,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4753 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1427,Z5855,Z1427,Z1427⟩,⟨(R u107 Z2236 107),(R (R Z7201 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u80 Z751 80),Z4957,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z6470 u24 24),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R Z2457 u16 16),Z7474,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1128,(R (R Z5154 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1943,Z6842,Z1943,Z1943⟩,⟨Z2759,Z7620,Z2759,Z2759⟩⟩,⟨⟨(R u23 Z317 23),Z4216,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨Z1348,(R Z5379 u84 84),Z1348,Z1348⟩,⟨(R u56 Z2068 56),Z7022,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2990,(R (R Z7762 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R Z508 u78 78),Z4783,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1455,(R Z6054 u24 24),Z1455,Z1455⟩,⟨(R u45 Z2298 45),Z7279,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 Z822 80),Z5045,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6628 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),Z7496,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3619⟩⟩,⟨⟨⟨Z180,Z4020,Z180,Z180⟩,⟨(R u23 Z1164 23),(R (R Z5172 u14 14) u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1981,Z6879,Z1981,Z1981⟩,⟨(R u56 (R u23 Z2796 23) 56),(R Z7646 u24 24),(R u56 (R u23 Z2796 23) 56),(R u56 (R u23 Z2796 23) 56)⟩⟩,⟨⟨Z353,Z4466,Z353,Z353⟩,⟨Z1387,Z5615,Z1387,Z1387⟩,⟨(R Z2101 u120 120),Z7102,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u107 Z3037 107),Z7823,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u107 Z558 107),Z4868,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u30 (R u29 Z1524 29) 30),(R (R Z6168 u64 64) u128 128),(R u30 (R u29 Z1524 29) 30),(R u30 (R u29 Z1524 29) 30)⟩,⟨(R u109 Z2320 109),(R (R Z7410 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3328⟩,⟨⟨Z926,(R (R Z5072 u14 14) u78 78),Z926,Z926⟩,⟨Z1780,(R (R Z6700 u64 64) u128 128),Z1780,Z1780⟩,⟨(R u113 Z2551 113),(R (R Z7521 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z933 u84 84),(R (R (R Z5079 u14 14) u78 78) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1807,(R Z6719 u24 24),Z1807,Z1807⟩,⟨(R u113 Z2556 113),Z7541,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4056,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R u23 Z1170 23) u24 24),(R (R Z5178 u14 14) u78 78),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨Z1987,(R Z6889 u24 24),Z1987,Z1987⟩,⟨(R Z2834 u120 120),(R (R (R Z7651 u24 24) u64 64) u128 128),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4512,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1392,Z5633,Z1392,Z1392⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7113 u24 24),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3047,(R (R Z7831 u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R Z586 u16 16),Z4878,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u30 Z1537 30),(R (R Z6230 u64 64) u128 128),(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u109 Z2325 109),Z7417,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1004,(R (R Z5099 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1861,Z6788,Z1861,Z1861⟩,⟨(R u56 Z2645 56),(R (R Z7565 u64 64) u128 128),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4142 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1305 u93 93),Z5221,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2032,(R Z6959 u24 24),Z2032,Z2032⟩,⟨(R u113 Z2924 113),(R Z7679 u24 24),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z395,Z4732,Z395,Z395⟩,⟨Z1416,Z5774,Z1416,Z1416⟩,⟨(R u43 Z2214 43),Z7165,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3102 u108 108)⟩,⟨⟨Z618,(R (R Z4919 u14 14) u78 78),Z618,Z618⟩,⟨(R u29 (R u23 Z1586 23) 29),Z6436,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u109 Z2363 109),Z7442,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1103 30),(R (R Z5131 u14 14) u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R Z1888 u108 108),(R Z6821 u24 24),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u113 Z2718 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4180 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1323,(R Z5324 u84 84),Z1323,Z1323⟩,⟨(R u56 Z2057 56),Z6988,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2976,(R (R Z7726 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4760 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1432,(R Z5982 u24 24),Z1432,Z1432⟩,⟨(R (R u107 Z2241 107) u108 108),(R Z7234 u24 24),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,(R u30 Z3177 30)⟩,⟨⟨(R u80 Z758 80),Z4988,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1625,(R (R (R Z6492 u24 24) u64 64) u128 128),Z1625,Z1625⟩,⟨(R (R Z2482 u108 108) u128 128),Z7480,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1140,(R (R Z5159 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1962,(R (R Z6862 u64 64) u128 128),Z1962,Z1962⟩,⟨Z2778,Z7628,Z2778,Z2778⟩⟩,⟨⟨Z331,Z4252,Z331,Z331⟩,⟨(R Z1356 u94 94),(R Z5415 u84 84),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2080,(R (R Z7030 u64 64) u128 128),Z2080,Z2080⟩,⟨Z2996,(R (R Z7802 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R u43 Z522 43),(R Z4796 u84 84),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1463 u84 84),Z6088,(R Z1463 u84 84),(R Z1463 u84 84)⟩,⟨(R u45 Z2306 45),(R (R Z7289 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3248⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z5058 u14 14) u78 78),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1768,Z6653,Z1768,Z1768⟩,⟨Z2522,(R Z7506 u24 24),Z2522,Z2522⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R (R Z5083 u14 14) u78 78) u84 84),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u107 Z1827 107),(R (R Z6730 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),Z7547,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z194,Z4088,Z194,Z194⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R Z5184 u14 14) u78 78),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨Z1991,(R Z6905 u24 24),Z1991,Z1991⟩,⟨(R (R Z2838 u87 87) u120 120),(R Z7664 u24 24),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u80 Z381 80),Z4572,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1398,Z5640,Z1398,Z1398⟩,⟨Z2176,(R (R Z7127 u64 64) u128 128),Z2176,Z2176⟩,⟨(R Z3073 u64 64),Z7838,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4904 u14 14) u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 (R u23 Z1574 23) 29),Z6312,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨Z2329,(R Z7423 u24 24),Z2329,Z2329⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1015 u24 24),(R (R Z5117 u14 14) u78 78),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1866,Z6793,Z1866,Z1866⟩,⟨Z2662,(R Z7572 u24 24),Z2662,Z2662⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4154 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1309,Z5245,Z1309,Z1309⟩,⟨Z2044,Z6966,Z2044,Z2044⟩,⟨Z2942,(R Z7683 u24 24),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z399 80),Z4738,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1420,Z5789,Z1420,Z1420⟩,⟨(R u43 Z2223 43),(R (R Z7169 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4936,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u23 Z1590 23),(R Z6450 u24 24),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7449,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3464⟩⟩,⟨⟨⟨Z87,Z3863,Z87,Z87⟩,⟨(R u30 Z1113 30),(R (R Z5136 u14 14) u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u45 Z1898 45),(R Z6825 u24 24),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2726 113),Z7609,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4188 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1327,(R Z5344 u84 84),Z1327,Z1327⟩,⟨(R u56 Z2061 56),Z6997,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2983,(R (R Z7747 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z495,(R (R Z4765 u14 14) u78 78),Z495,Z495⟩,⟨Z1442,(R (R Z6026 u64 64) u128 128),Z1442,Z1442⟩,⟨(R u43 Z2246 43),Z7240,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u80 Z809 80),Z4999,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u80 Z1659 80),Z6552,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u113 Z2508 113),Z7484,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3599⟩⟩,⟨⟨⟨Z158,Z3976,Z158,Z158⟩,⟨(R Z1146 u94 94),(R (R Z5164 u14 14) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1969,Z6869,Z1969,Z1969⟩,⟨(R Z2782 u120 120),(R Z7635 u24 24),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z344,(R Z4296 u84 84),Z344,Z344⟩,⟨Z1362,Z5478,Z1362,Z1362⟩,⟨Z2088,(R (R Z7036 u64 64) u128 128),Z2088,Z2088⟩,⟨(R u43 Z3005 43),(R (R Z7811 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z545 107),Z4826,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 (R u29 Z1468 29) 30),Z6112,(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,⟨(R u45 Z2311 45),(R Z7399 u24 24),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5064 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1772,(R (R Z6672 u64 64) u128 128),Z1772,Z1772⟩,⟨(R u49 Z2528 49),(R Z7510 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3738,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z988 u87 87),(R (R Z5089 u14 14) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1837,(R (R Z6747 u64 64) u128 128),Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z7554,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4124 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R Z5191 u14 14) u78 78),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z1995,Z6936,Z1995,Z1995⟩,⟨(R u56 Z2846 56),(R Z7668 u24 24),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u80 Z387 80),Z4600,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1408,Z5651,Z1408,Z1408⟩,⟨Z2201,Z7149,Z2201,Z2201⟩,⟨(R Z3077 u64 64),Z7844,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u80 Z596 80),(R (R Z4909 u14 14) u78 78),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1578,(R (R Z6346 u64 64) u128 128),Z1578,Z1578⟩,⟨(R u45 Z2334 45),(R Z7428 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z5121 u14 14) u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1873,Z6802,Z1873,Z1873⟩,⟨(R (R Z2677 u84 84) u120 120),Z7578,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4164 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u30 Z1314 30),Z5257,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2049,(R Z6975 u24 24),Z2049,Z2049⟩,⟨Z2958,Z7695,Z2958,Z2958⟩⟩,⟨⟨(R u65 Z437 65),Z4750,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1424,Z5818,Z1424,Z1424⟩,⟨(R u107 Z2233 107),Z7191,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z748 u16 16),(R Z4943 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1605,(R Z6464 u24 24),Z1605,Z1605⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7467 u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1124,(R (R Z5150 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u109 Z1930 109),Z6834,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2749 56),(R (R Z7617 u64 64) u128 128),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z309,Z4204,Z309,Z309⟩,⟨Z1342,(R Z5354 u84 84),Z1342,Z1342⟩,⟨(R u56 Z2065 56),(R (R Z7015 u64 64) u128 128),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2987,Z7756,Z2987,Z2987⟩⟩,⟨⟨Z505,Z4771,Z505,Z505⟩,⟨Z1449,Z6044,Z1449,Z1449⟩,⟨(R u43 Z2250 43),(R (R Z7256 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u80 Z813 80),Z5026,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z6568 u64 64) u128 128),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2512 113),(R Z7489 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3616⟩⟩,⟨⟨⟨Z164,Z3998,Z164,Z164⟩,⟨(R u23 Z1161 23),(R (R Z5169 u14 14) u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1975,Z6876,Z1975,Z1975⟩,⟨(R Z2786 u120 120),(R Z7641 u24 24),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z350 u87 87),Z4450,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1382,Z5595,Z1382,Z1382⟩,⟨(R Z2098 u120 120),(R (R Z7081 u64 64) u128 128),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u107 Z3031 107),Z7818,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u107 Z554 107),Z4848,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 (R u29 Z1520 29) 30),Z6132,(R u30 (R u29 Z1520 29) 30),(R u30 (R u29 Z1520 29) 30)⟩,⟨(R u109 Z2315 109),Z7406,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3263⟩,⟨⟨Z894,(R (R Z5068 u14 14) u78 78),Z894,Z894⟩,⟨Z1777,(R (R Z6688 u64 64) u128 128),Z1777,Z1777⟩,⟨(R u49 Z2532 49),Z7516,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3760,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z997,(R (R Z5094 u14 14) u78 78),Z997,Z997⟩,⟨Z1853,Z6779,Z1853,Z1853⟩,⟨Z2626,Z7559,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4130 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1284,(R Z5201 u84 84),Z1284,Z1284⟩,⟨Z2020,(R (R Z6945 u64 64) u128 128),Z2020,Z2020⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7674 u24 24),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z391,Z4656,Z391,Z391⟩,⟨Z1412,Z5699,Z1412,Z1412⟩,⟨(R Z2205 u108 108),Z7158,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨Z3087,Z7849,Z3087,Z3087⟩⟩,⟨⟨(R u80 Z603 80),(R (R Z4914 u14 14) u78 78),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1582,Z6392,Z1582,Z1582⟩,⟨(R u109 Z2357 109),(R (R (R Z7433 u24 24) u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,(R (R Z5126 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1882,Z6813,Z1882,Z1882⟩,⟨(R u113 Z2708 113),Z7584,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z285,(R (R Z4172 u14 14) u78 78),Z285,Z285⟩,⟨(R u30 Z1319 30),Z5297,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2053,(R Z6979 u24 24),Z2053,Z2053⟩,⟨Z2971,Z7708,Z2971,Z2971⟩⟩,⟨⟨Z455,(R (R Z4755 u14 14) u78 78),Z455,Z455⟩,⟨Z1428,Z5860,Z1428,Z1428⟩,⟨(R u107 Z2237 107),Z7210,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3153 u93 93)⟩,⟨⟨(R u80 Z752 80),Z4960,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z6474 u24 24),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7475,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1131,(R (R Z5155 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1950,Z6843,Z1950,Z1950⟩,⟨Z2768,(R (R Z7622 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u23 Z320 23),Z4220,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1349,(R Z5387 u84 84),Z1349,Z1349⟩,⟨(R u56 Z2069 56),Z7024,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2991,Z7764,Z2991,Z2991⟩⟩,⟨⟨(R Z510 u78 78),(R Z4786 u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1458,Z6058,Z1458,Z1458⟩,⟨(R u45 Z2299 45),(R (R Z7282 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 Z823 80),Z5048,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1731,Z6638,Z1731,Z1731⟩,⟨(R u113 Z2516 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3620⟩⟩,⟨⟨⟨Z182,Z4032,Z182,Z182⟩,⟨(R u23 Z1165 23),(R (R Z5173 u14 14) u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1982,(R (R Z6880 u64 64) u128 128),Z1982,Z1982⟩,⟨(R u56 (R u23 Z2797 23) 56),(R Z7647 u24 24),(R u56 (R u23 Z2797 23) 56),(R u56 (R u23 Z2797 23) 56)⟩⟩,⟨⟨Z354,Z4476,Z354,Z354⟩,⟨Z1388,Z5622,Z1388,Z1388⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7104,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3041 107),Z7825,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z559,Z4869,Z559,Z559⟩,⟨(R u30 (R u29 Z1526 29) 30),(R Z6186 u24 24),(R u30 (R u29 Z1526 29) 30),(R u30 (R u29 Z1526 29) 30)⟩,⟨(R u109 Z2321 109),(R Z7411 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3337⟩,⟨⟨Z927,(R (R (R Z5073 u14 14) u78 78) u84 84),Z927,Z927⟩,⟨Z1781,(R (R Z6706 u64 64) u128 128),Z1781,Z1781⟩,⟨(R u113 Z2552 113),Z7525,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3683⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39664 ok39664)
