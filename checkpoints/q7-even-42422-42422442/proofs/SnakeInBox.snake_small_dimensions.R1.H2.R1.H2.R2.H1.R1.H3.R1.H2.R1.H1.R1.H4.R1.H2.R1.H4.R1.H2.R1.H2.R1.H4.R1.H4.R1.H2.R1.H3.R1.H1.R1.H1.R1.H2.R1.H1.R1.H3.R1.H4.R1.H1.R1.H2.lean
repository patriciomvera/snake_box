import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s31383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227925) (lf 57349) (lf 57349)) (node (lf 12550627475) (lf 1008916280780783688) (lf 12550627475) (lf 12550627475)) (node (lf 105565599989932) (lf 918844280247222300) (lf 105565599989932) (lf 105565599989932)) (node (lf 1007643) (lf 918836586887086138) (lf 1007643) (lf 1007643))) (node (node (lf 40134926082057) (lf 3375433) (lf 40134926082057) (lf 40134926082057)) (node (lf 10846928731713944436742) (lf 774698309066784784) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 117111747289221) (lf 7527172388865490616350) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990819) (lf 1071972721200316458) (lf 1990819) (lf 1990819))) (node (node (lf 43432789794827) (lf 3359103) (lf 43432789794827) (lf 43432789794827)) (node (lf 26941055082509) (lf 7084261376612771282968) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301325) (lf 7379508371979579588652) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941613) (lf 8707908114877520871436) (lf 1941613) (lf 1941613))) (node (node (lf 15944596496389) (lf 11544059948) (lf 15944596496389) (lf 15944596496389)) (node (lf 29140480991253) (lf 756691601501437980) (lf 29140480991253) (lf 29140480991253)) (node (lf 680003) (lf 139652204838996) (lf 680003) (lf 680003)) (node (lf 17114783975) (lf 1071984265401319528) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1335435) (lf 3408159) (lf 1335435) (lf 1335435)) (node (lf 88521357615247) (lf 684626310076760080) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115691405495) (lf 7084306415907579953182) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321741) (lf 7822347338732888768584) (lf 6510321741) (lf 6510321741))) (node (node (lf 110512261177481) (lf 3391829) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727649128487) (lf 7600869285471334072336) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120437257) (lf 116559507521576) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 1044923083607834632) (lf 15906676933) (lf 15906676933))) (node (node (lf 1187857) (lf 107212584484888) (lf 1187857) (lf 1187857)) (node (lf 15906218149) (lf 9371720692151699734552) (lf 15906218149) (lf 15906218149)) (node (lf 131405666967751) (lf 7822347323339725979692) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735147) (lf 828752501322055700) (lf 8523735147) (lf 8523735147))) (node (node (lf 954846693886673028) (lf 13691805772) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512784544503578646) (lf 900812289282998300) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 729111) (lf 7527136372163099492404) (lf 729111) (lf 729111)) (node (lf 1144052310303654074) (lf 8707908128071660404772) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 9463472261) (lf 3195179) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454617) (lf 711647907975233552) (lf 123708011454617) (lf 123708011454617)) (node (lf 175926223028272) (lf 112160789856286) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843423) (lf 9371954912317672259668) (lf 1843423) (lf 1843423))) (node (node (lf 13624254603) (lf 3195235) (lf 13624254603) (lf 13624254603)) (node (lf 97318121808009) (lf 7379562399781945344016) (lf 97318121808009) (lf 97318121808009)) (node (lf 7969930299079227113608) (lf 7379535391378320605224) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 860263) (lf 7674728314962298044424) (lf 860263) (lf 860263))) (node (node (lf 97316511015053) (lf 1597468) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318390276241) (lf 9371756720948718764056) (lf 97318390276241) (lf 97318390276241)) (node (lf 44535523155985) (lf 113261912113206) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449747505) (lf 936838893184614436) (lf 7449747505) (lf 7449747505))) (node (node (lf 12282175639) (lf 900818886352986164) (lf 12282175639) (lf 12282175639)) (node (lf 101717107974297) (lf 13690830876) (lf 101717107974297) (lf 101717107974297)) (node (lf 2023647) (lf 8265096207105371308084) (lf 2023647) (lf 2023647)) (node (lf 17114603713) (lf 1071957878195994672) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 10134560903) (lf 10134560903)) (node (lf 29140078370853) (lf 7379409277394614468624) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 7084369466302363254814) (lf 565315) (lf 565315)) (node (lf 876647) (lf 104464342736958) (lf 876647) (lf 876647))) (node (node (lf 42334217805837) (lf 3375481) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994736881380184383522) (lf 711652306021744664) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 59928551710733) (lf 954855488301465640) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925227) (lf 6272631652368769122316) (lf 1925227) (lf 1925227))) (node (node (lf 114910844690577) (lf 878301993499017246) (lf 114910844690577) (lf 114910844690577)) (node (lf 92487031301390908245950482) (lf 7600923333064909127704) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912858317001) (lf 123158187999296) (lf 114912858317001) (lf 114912858317001)) (node (lf 942133) (lf 936845490254381104) (lf 942133) (lf 942133))) (node (node (lf 101715094446217) (lf 100063880069155) (lf 101715094446217) (lf 101715094446217)) (node (lf 11585104751532957909018) (lf 900819985864507420) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 729113) (lf 918834387863830582) (lf 729113) (lf 729113)) (node (lf 3514795) (lf 7674728344649111994430) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548871) (lf 3408153) (lf 548871) (lf 548871)) (node (lf 1279038238836817932) (lf 112161125793868) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12886376620) (lf 954875276826345500) (lf 12886376620) (lf 12886376620)) (node (lf 1810635) (lf 954865383906115642) (lf 1810635) (lf 1810635))) (node (node (lf 84122371432583) (lf 3490121) (lf 84122371432583) (lf 84122371432583)) (node (lf 100616656707719) (lf 102264245534736) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670170696942895236) (lf 918821193724297246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 860261) (lf 1062977062656868435) (lf 860261) (lf 860261))) (node (node (lf 113809185431691) (lf 3473791) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879686315) (lf 711652312329994264) (lf 11879686315) (lf 11879686315)) (node (lf 130306960629901) (lf 810742499248603180) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315497005) (lf 1044923084010487822) (lf 7315497005) (lf 7315497005))) (node (node (lf 46732801187861) (lf 837764099630121004) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622771) (lf 819741997224149020) (lf 12416622771) (lf 12416622771)) (node (lf 1728659) (lf 6863008549512073887796) (lf 1728659) (lf 1728659)) (node (lf 206716105719896) (lf 8560036937906308562980) (lf 206716105719896) (lf 206716105719896)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191210140627843104918) (lf 83572547584016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200686117047) (lf 756691607138664478) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820701) (lf 954873080487510088) (lf 6241820701) (lf 6241820701))) (node (node (lf 7379454313395251101828) (lf 3359067) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 57727112224777) (lf 7084369458605781860368) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135164195684672269221896) (lf 7084360464600666636328) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 8560027915313891016712) (lf 7449944167) (lf 7449944167))) (node (node (lf 26939175854089) (lf 878301993096364056) (lf 26939175854089) (lf 26939175854089)) (node (lf 1450033) (lf 105563317338136) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 105565196386356) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773485263) (lf 8707628896098669903892) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 954862087250813060) (lf 14227767363) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101717107957927) (lf 11543085084) (lf 101717107957927) (lf 101717107957927)) (node (lf 974919) (lf 7527172400960118521908) (lf 974919) (lf 974919)) (node (lf 14093884496544902529118) (lf 1044936279760633894) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 10000375941) (lf 3211569) (lf 10000375941) (lf 10000375941)) (node (lf 1008911880453079192) (lf 810727101253779472) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1581247) (lf 10604216350) (lf 1581247) (lf 1581247)) (node (lf 1843297) (lf 1004417075240370184) (lf 1843297) (lf 1843297))) (node (node (lf 11476885643) (lf 3178861) (lf 11476885643) (lf 11476885643)) (node (lf 128104447385737) (lf 7822320286348798918672) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443753096) (lf 7527136365566029725736) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 860233) (lf 8707908112678497615880) (lf 860233) (lf 860233))) (node (node (lf 114908697059465) (lf 112163272884252) (lf 114908697059465) (lf 114908697059465)) (node (lf 105564995944616) (lf 7527091320773662916632) (lf 105564995944616) (lf 105564995944616)) (node (lf 6510223439) (lf 139650191573046) (lf 6510223439) (lf 6510223439)) (node (lf 7047094321) (lf 792724804620124198) (lf 7047094321) (lf 7047094321))) (node (node (lf 12282224791) (lf 954862082686615587) (lf 12282224791) (lf 12282224791)) (node (lf 106115288703145) (lf 1015836) (lf 106115288703145) (lf 106115288703145)) (node (lf 2023575) (lf 1144013269855338548) (lf 2023575) (lf 2023575)) (node (lf 17047486656) (lf 8707800048277673082928) (lf 17047486656) (lf 17047486656)))) (node (node (node (lf 11208351879) (lf 3440961) (lf 11208351879) (lf 11208351879)) (node (lf 88255274414891845003001860) (lf 711647914283483152) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 7084387480700872769566) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 129757338665068) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743115) (lf 3473785) (lf 95117487743115) (lf 95117487743115)) (node (lf 837764100167843978) (lf 810731499300290584) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 59928551661581) (lf 98967589650476) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 6494019602851450667020) (lf 7449960491) (lf 7449960491))) (node (node (lf 7674638256168252850316) (lf 954849988058570782) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 102816485367955) (lf 7527172385566955733016) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912858284177) (lf 113263120072776) (lf 114912858284177) (lf 114912858284177)) (node (lf 827477) (lf 101167016443954) (lf 827477) (lf 827477))) (node (node (lf 7969714099905612644488) (lf 954870335869190202) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819325083) (lf 1144014369366392860) (lf 12819325083) (lf 12819325083)) (node (lf 15101272265) (lf 9371900852629469298742) (lf 15101272265) (lf 15101272265)) (node (lf 3293449) (lf 8707908152260916215888) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3522841) (lf 1204357) (lf 1204357)) (node (lf 10478164980977407000588) (lf 116556554731555) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823350956091) (lf 113258019799068) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728715) (lf 900825486912454720) (lf 1728715) (lf 1728715))) (node (node (lf 110512261111943) (lf 3391821) (lf 110512261111943) (lf 110512261111943)) (node (lf 1035920284480454790) (lf 116557896908816) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6912811079) (lf 9371900839435329765406) (lf 6912811079) (lf 6912811079)) (node (lf 7315693637) (lf 7674485120582419595272) (lf 7315693637) (lf 7315693637))) (node (node (lf 113810124955787) (lf 107212047613968) (lf 113810124955787) (lf 113810124955787)) (node (lf 11611234445) (lf 8264898033328603856920) (lf 11611234445) (lf 11611234445)) (node (lf 8707854109071898132620) (lf 7527091331768779194412) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307497500845) (lf 765699907515662356) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516071190675) (lf 954857689941966892) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170901) (lf 918821190502694940) (lf 12148170901) (lf 12148170901)) (node (lf 121510330671253) (lf 7822239241346715402292) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615675) (lf 828759099465662500) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 2483101701) (lf 2483101701)) (node (lf 88521357598865) (lf 7084234350616960499728) (lf 88521357598865) (lf 88521357598865)) (node (lf 140200551866527) (lf 7379472335485979164702) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305045) (lf 927853681746493516) (lf 15101305045) (lf 15101305045))) (node (node (lf 1006739467) (lf 3375457) (lf 1006739467) (lf 1006739467)) (node (lf 101716168335525) (lf 819734305340571664) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614661) (lf 7822230227550390878248) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577798375) (lf 7674611221371986198536) (lf 16577798375) (lf 16577798375))) (node (node (lf 44533509398541) (lf 918841536568459288) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362477613) (lf 10201563160) (lf 4362477613) (lf 4362477613)) (node (lf 8191291231262545068174) (lf 116560312827956) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131407344877774) (lf 1062950677062189076) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1677910023) (lf 1015843) (lf 1677910023) (lf 1677910023)) (node (lf 7010591510958326464662) (lf 918828887084204060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777875) (lf 9371846808334429126708) (lf 1777875) (lf 1777875)) (node (lf 115457101795695841518534718) (lf 1044936280029069354) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221666949) (lf 3277107) (lf 13221666949) (lf 13221666949)) (node (lf 319523) (lf 900799095143366672) (lf 319523) (lf 319523)) (node (lf 12953526449) (lf 7084360459103108497438) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457348688) (lf 950352989393338382) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 15944059559947) (lf 3408241) (lf 15944059559947) (lf 15944059559947)) (node (lf 6789194545579406164104) (lf 7822338300747308433424) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7181295691) (lf 8265042157312772997160) (lf 7181295691) (lf 7181295691)) (node (lf 128108608430249) (lf 747685508469276684) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 88520417976457) (lf 10939760668) (lf 88520417976457) (lf 88520417976457)) (node (lf 864788446778294416) (lf 7084387477402337886232) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 44535388905489) (lf 113262180548666) (lf 44535388905489) (lf 44535388905489)) (node (lf 1657385142991847472) (lf 801734202898137130) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10330573011789929414664) (lf 1008905283517022260) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 7084382990303170461848) (lf 900818886352863260) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 5973385289) (lf 7822257256844736544822) (lf 5973385289) (lf 5973385289)) (node (lf 3219847) (lf 1044939579503476798) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7305658333200028598407) (lf 3547567) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517145063557) (lf 756683910557270032) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115941660810297348) (lf 8264979101420431556638) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 950356289807319082) (lf 1925351) (lf 1925351))) (node (node (lf 112711552868493) (lf 3219847) (lf 112711552868493) (lf 112711552868493)) (node (lf 1053944578863022218) (lf 900803493189877784) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100344827939107644646129676) (lf 109962706092076) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726091) (lf 8560081960708442816524) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 810740302842593320) (lf 10134659219) (lf 10134659219)) (node (lf 133602945163411) (lf 918817895189413912) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709085556881) (lf 116561923440716) (lf 123709085556881) (lf 123709085556881)) (node (lf 13724936099872574701620) (lf 114361558630480) (lf 13724936099872574701620) (lf 13724936099872574701620))) (node (node (lf 7969822190145161560200) (lf 107214866972730) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16845856939) (lf 927843783054671900) (lf 16845856939) (lf 16845856939)) (node (lf 761931) (lf 7527136375461634375738) (lf 761931) (lf 761931)) (lf 3293453)))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777399830) (lf 1144030866671910996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638576148511) (lf 139646433460252) (lf 34638576148511) (lf 34638576148511)) (node (lf 1663131) (lf 7600977402648716738632) (lf 1663131) (lf 1663131))) (node (node (lf 92919001325701) (lf 3359055) (lf 92919001325701) (lf 92919001325701)) (node (lf 26940786663461) (lf 6862999522521609830416) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893165191) (lf 98967321215016) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 765699906710355976) (lf 6778560549) (lf 6778560549))) (node (node (lf 927820697673220230) (lf 810727102260609040) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11879686285) (lf 7379472332187444281368) (lf 11879686285) (lf 11879686285)) (node (lf 100948774286038799349235726) (lf 7527172396562072010796) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307833036972) (lf 1062937482922655764) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 117108257235077) (lf 13087752250) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148056213) (lf 1144001175226662940) (lf 12148056213) (lf 12148056213)) (node (lf 972894631594852500) (lf 7527109350565335220276) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114816747) (lf 855785095276511268) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 4630618117) (lf 4630618117)) (node (lf 123705863954577) (lf 7822104113566684741648) (lf 123705863954577) (lf 123705863954577)) (node (lf 1144019321196298398) (lf 100066161770526) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 794719) (lf 954876379022393422) (lf 794719) (lf 794719))) (node (node (lf 5033517067) (lf 3490145) (lf 5033517067) (lf 5033517067)) (node (lf 101716168335497) (lf 7822257235954015617040) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455598217) (lf 8264961092519480180776) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 7674647250169005228040) (lf 16040911015) (lf 16040911015))) (node (node (lf 10035389090457605750792) (lf 89620801110044) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3288670225) (lf 7084360455804573614104) (lf 3288670225) (lf 3288670225)) (node (lf 1712209) (lf 102266795671606) (lf 1712209) (lf 1712209)) (node (lf 7449976913) (lf 765702107344224292) (lf 7449976913) (lf 7449976913))) (node (node (lf 3691241495) (lf 878301994975412276) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651826838) (lf 12214255644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777815) (lf 9371864822732938641460) (lf 1777815) (lf 1777815)) (node (lf 17114783983) (lf 855785096081817648) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 2617319431) (lf 2617319431)) (node (lf 1368227) (lf 6641539514444890226704) (lf 1368227) (lf 1368227)) (node (lf 1581217) (lf 7822230222052832739358) (lf 1581217) (lf 1581217)) (node (lf 15101272273) (lf 116009886548010) (lf 15101272273) (lf 15101272273))) (node (node (lf 24740957921293) (lf 3506545) (lf 24740957921293) (lf 24740957921293)) (node (lf 8560118009301034123400) (lf 927820696397660176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13758980235) (lf 918826691282436136) (lf 13758980235) (lf 13758980235)) (node (lf 1049465172316979368) (lf 882793497290637324) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 114910844559501) (lf 13087522846) (lf 114910844559501) (lf 114910844559501)) (node (lf 63225878454323) (lf 8264979098121896673304) (lf 63225878454323) (lf 63225878454323)) (node (lf 6510223433) (lf 109964048269376) (lf 6510223433) (lf 6510223433)) (node (lf 16577880243) (lf 1044928582776586282) (lf 16577880243) (lf 16577880243))) (node (node (lf 88520954929301) (lf 107214464319540) (lf 88520954929301) (lf 88520954929301)) (node (lf 864792845361676440) (lf 98964368424988) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 794713) (lf 864791192335286326) (lf 794713) (lf 794713)) (node (lf 3293443) (lf 1062963873617641552) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13745036271621) (lf 3260741) (lf 13745036271621) (lf 13745036271621)) (node (lf 8412490009117514285188) (lf 6862963493724590800912) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 112713432342661) (lf 7600923336363444011038) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 950367284923760682) (lf 1990891) (lf 1990891))) (node (node (lf 918828891447050372) (lf 3441021) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 59926672416811) (lf 83571205439512) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871693) (lf 123156845821996) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 936849886958714892) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013756563) (lf 1008898686447255592) (lf 12013756563) (lf 12013756563)) (node (lf 8929043885775664726162) (lf 954846692208443416) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1008921229322190992) (lf 123159127523406) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974903) (lf 1062953976402378814) (lf 974903) (lf 974903))) (node (node (lf 3959676955) (lf 1008913531800387648) (lf 3959676955) (lf 3959676955)) (node (lf 12953542837) (lf 900825483422728220) (lf 12953542837) (lf 12953542837)) (node (lf 680011) (lf 8265042167208377647162) (lf 680011) (lf 680011)) (lf 3408145))))) (node (node (node (node (node (lf 90117) (lf 3277077) (lf 90117) (lf 90117)) (node (lf 12550627467) (lf 109964250021960) (lf 12550627467) (lf 12550627467)) (node (lf 12886425780) (lf 927851479636181020) (lf 12886425780) (lf 12886425780)) (node (lf 104576584825608356753915930) (lf 7822347331036307374138) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 79790579942186610048679940) (lf 3408201) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10847144912192706764834) (lf 9371720687753653223440) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8412670172896167502018) (lf 7600959365160463040542) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 950373882396278832) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 43432789794823) (lf 3383707) (lf 43432789794823) (lf 43432789794823)) (node (lf 59926672416805) (lf 7379409281792660979736) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323533) (lf 7527082324569524437036) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501035) (lf 738678309348737038) (lf 8389501035) (lf 8389501035))) (node (node (lf 29139004497941) (lf 11543273516) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187621) (lf 774706000279355420) (lf 3557187621) (lf 3557187621)) (node (lf 1745107) (lf 15033401440) (lf 1745107) (lf 1745107)) (node (lf 17114783927) (lf 1071986464424575084) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1597579) (lf 3440927) (lf 1597579) (lf 1597579)) (node (lf 105014166282383) (lf 5829855753602429288464) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691405471) (lf 7379454321087469649950) (lf 106115691405471) (lf 106115691405471)) (node (lf 8389402717) (lf 8265069196502723313736) (lf 8389402717) (lf 8389402717))) (node (node (lf 110512261243017) (lf 3359063) (lf 110512261243017) (lf 110512261243017)) (node (lf 57727112241161) (lf 7822230214356251344912) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259970569) (lf 11275305000) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 6125057697579801018376) (lf 15906676901) (lf 15906676901))) (node (node (lf 9346855575561) (lf 774702701744513048) (lf 9346855575561) (lf 9346855575561)) (node (lf 130303739076749) (lf 98966247473176) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858267791) (lf 9371900847131911159852) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449927759) (lf 8707601874500905631764) (lf 7449927759) (lf 7449927759))) (node (node (lf 954862087250813074) (lf 13826023502) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11437512780695877238806) (lf 954855485616750620) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 680007) (lf 7600923348458071916596) (lf 680007) (lf 680007)) (node (lf 8389615725) (lf 828759099599880230) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 10000343173) (lf 3244331) (lf 10000343173) (lf 10000343173)) (node (lf 123708011454609) (lf 756683904920027152) (lf 123708011454609) (lf 123708011454609)) (node (lf 175926223028272) (lf 113260301500446) (lf 175926223028272) (lf 175926223028272)) (node (lf 1827023) (lf 1144030862041382996) (lf 1827023) (lf 1827023))) (node (node (lf 10403045515) (lf 3228003) (lf 10403045515) (lf 10403045515)) (node (lf 128104984289445) (lf 7527136352371890192400) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560226109437932765320) (lf 8264979106917989695528) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274569) (lf 8560226073697495678984) (lf 7047274569) (lf 7047274569))) (node (node (lf 114908697059469) (lf 98966985670684) (lf 114908697059469) (lf 114908697059469)) (node (lf 106114751766673) (lf 6863008534118911098904) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750412361) (lf 116560447045686) (lf 53331750412361) (lf 53331750412361)) (node (lf 7315726417) (lf 1044925284241702948) (lf 7315726417) (lf 7315726417))) (node (node (lf 10671546515) (lf 918833290969448500) (lf 10671546515) (lf 10671546515)) (node (lf 106115288719529) (lf 13825064988) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826967) (lf 954862085371232308) (lf 1826967) (lf 1826967)) (node (lf 2080992) (lf 8560145030894435418160) (lf 2080992) (lf 2080992)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 11208302727) (lf 11208302727)) (node (lf 88253503491431971867082756) (lf 7526983229984559317008) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 614467) (lf 7379517371482252951582) (lf 614467) (lf 614467)) (node (lf 942187) (lf 116011228725310) (lf 942187) (lf 942187))) (node (node (lf 80999653353768227677749252) (lf 3408249) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10994736873683535806474) (lf 756688302966538264) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 59928820162629) (lf 9371900844932887904296) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 6493992581253686394892) (lf 7449976939) (lf 7449976939))) (node (node (lf 6493974569610265067656) (lf 864780749256523806) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 92487031319405306755432466) (lf 7822284261949826400280) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709085573325) (lf 12885917760) (lf 123709085573325) (lf 123709085573325)) (node (lf 1024101) (lf 1044931881311469616) (lf 1024101) (lf 1024101))) (node (node (lf 119309428007061) (lf 107214598537270) (lf 119309428007061) (lf 119309428007061)) (node (lf 11585104751532957843482) (lf 918834384642424860) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101272277) (lf 7822347328837284118582) (lf 15101272277) (lf 15101272277)) (node (lf 3547567) (lf 8707908142365311565886) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10478164980977407000588) (lf 112163273277516) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564735) (lf 112158508154908) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 1008908579434659898) (lf 2056413) (lf 2056413))) (node (node (lf 92918464454791) (lf 3539273) (lf 92918464454791) (lf 92918464454791)) (node (lf 127005875314855) (lf 105562780467216) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 7822347315643144585246) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 720652915320127496) (lf 7047258181) (lf 7047258181))) (node (node (lf 87420906365063) (lf 3506559) (lf 87420906365063) (lf 87420906365063)) (node (lf 11611234469) (lf 6862945483724127797272) (lf 11611234469) (lf 11611234469)) (node (lf 8707854109071898132676) (lf 9371756731943835041836) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 1071944681774759950) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 83418980840614172431630340) (lf 878304193461829676) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 837756396002066460) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 7379517383576880857140) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 6494019616045590200356) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1089541) (lf 3178789) (lf 1089541) (lf 1089541)) (node (lf 8191210140627843104910) (lf 6641512492847125954576) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200686117023) (lf 9371702681051725103134) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389369933) (lf 9371900862525073948744) (lf 8389369933) (lf 8389369933))) (node (node (lf 7379454317793297612932) (lf 3391835) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57727649128457) (lf 7527091316375616405520) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527523827993837576) (lf 7379508369780556333096) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047274535) (lf 6494001586253917896712) (lf 7047274535) (lf 7047274535))) (node (node (lf 44531361898505) (lf 837759151089598488) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416605737) (lf 112160387203096) (lf 35737416605737) (lf 35737416605737)) (node (lf 131405532717199) (lf 109963242962996) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773452495) (lf 828759098391920660) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1237015) (lf 14228676692) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 810742494416699420) (lf 101717107957911) (lf 101717107957911)) (node (lf 581655) (lf 7600959377255090946100) (lf 581655) (lf 581655)) (node (lf 14093884496544902398014) (lf 1062950678270148646) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074117765) (lf 3162419) (lf 11074117765) (lf 11074117765)) (node (lf 1008911880453079184) (lf 819734300642738192) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12953575609) (lf 139648580960286) (lf 12953575609) (lf 12953575609)) (node (lf 12986944728738600517712) (lf 950352989259120652) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 13624500363) (lf 3342701) (lf 13624500363) (lf 13624500363)) (node (lf 101716705222793) (lf 8265042144118633463824) (lf 101716705222793) (lf 101716705222793)) (node (lf 5302231115) (lf 8265006128515753967656) (lf 5302231115) (lf 5302231115)) (node (lf 860201) (lf 720654015100207116) (lf 860201) (lf 860201))) (node (node (lf 97317584773263) (lf 116559171977244) (lf 97317584773263) (lf 97317584773263)) (node (lf 97318323159184) (lf 7822239225953552613400) (lf 97318323159184) (lf 97318323159184)) (node (lf 5436465169) (lf 105565599039546) (lf 5436465169) (lf 5436465169)) (node (lf 1657385143260479568) (lf 101166211137574) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 12282159239) (lf 954862087988478004) (lf 12282159239) (lf 12282159239)) (node (lf 106115288703129) (lf 819754091852234780) (lf 106115288703129) (lf 106115288703129)) (node (lf 9076798002143725928598) (lf 7084387493895012302902) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1835200) (lf 8707908134668730171440) (lf 1835200) (lf 1835200)))) (node (node (node (lf 13355835527) (lf 3473729) (lf 13355835527) (lf 13355835527)) (node (lf 88255274414894044026257412) (lf 92368640737296) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 7379535385880762466334) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 950352990869733412) (lf 1990885) (lf 1990885))) (node (node (lf 112709673787531) (lf 3506553) (lf 112709673787531) (lf 112709673787531)) (node (lf 1053944578930204834) (lf 819738698689249304) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 100344827939109294114947140) (lf 100067101294636) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7181262891) (lf 828755799320117260) (lf 7181262891) (lf 7181262891))) (node (node (lf 7674638256168252850312) (lf 954849988058832926) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 133603213615283) (lf 7822320290746845429784) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709085573265) (lf 116561655005256) (lf 123709085573265) (lf 123709085573265)) (node (lf 827445) (lf 1062947379332612146) (lf 827445) (lf 827445))) (node (node (lf 7969822190145161576596) (lf 1008908582051905594) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550824107) (lf 864793387331960860) (lf 12550824107) (lf 12550824107)) (node (lf 15101272217) (lf 1008906380411404342) (lf 15101272217) (lf 15101272217)) (lf 3326217)))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 1335429) (lf 1335429)) (node (lf 1279072873654419468) (lf 116559172304980) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 35738356211743) (lf 1144027563506122780) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056403) (lf 918839885421969472) (lf 2056403) (lf 2056403))) (node (node (lf 84122371432581) (lf 3440973) (lf 84122371432581) (lf 84122371432581)) (node (lf 8486322021408760414342) (lf 123154966773776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217785703672605851654) (lf 1008893186271871006) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693605) (lf 7674512142180183867400) (lf 7315693605) (lf 7315693605))) (node (node (lf 113810124955783) (lf 13087408144) (lf 113810124955783) (lf 113810124955783)) (node (lf 15906218155) (lf 756688308603781144) (lf 15906218155) (lf 15906218155)) (node (lf 8707854107422429315212) (lf 7822239236948668891180) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307833233612) (lf 101165808386068) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 117108257235091) (lf 954870334929666092) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416622757) (lf 927828389891653660) (lf 12416622757) (lf 12416622757)) (node (lf 990910679573217476) (lf 8264961099116549947444) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8523833451) (lf 8560081973902582349860) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 4630585349) (lf 4630585349)) (node (lf 106113677910169) (lf 7379382255796850196496) (lf 106113677910169) (lf 106113677910169)) (node (lf 140200551833759) (lf 7527046288075924013086) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305037) (lf 954875279510765644) (lf 15101305037) (lf 15101305037))) (node (node (lf 2885787659) (lf 3408225) (lf 2885787659) (lf 2885787659)) (node (lf 92919941079177) (lf 7084387473004291375120) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147973) (lf 8264952085320225423400) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 7674638242969750470664) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398537) (lf 954870333587488792) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288702993) (lf 139648178307096) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297806) (lf 123157382692916) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139654017663182) (lf 8707800032884510294036) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 3691192343) (lf 1335420) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 954857684640038940) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827033) (lf 7600977391653600460852) (lf 1827033) (lf 1827033)) (node (lf 17114816759) (lf 1062950678538584106) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 13221798021) (lf 3309875) (lf 13221798021) (lf 13221798021)) (node (lf 352291) (lf 927820693310242832) (lf 352291) (lf 352291)) (node (lf 12953526433) (lf 7379508364282998194206) (lf 12953526433) (lf 12953526433)) (node (lf 1585320401457315920) (lf 950349691261059092) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 24740957888523) (lf 3441009) (lf 24740957888523) (lf 24740957888523)) (node (lf 8560118009301034123428) (lf 8265060158517142978576) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99740291179273090748661770) (lf 900812292772921384) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108474212521) (lf 765699906978791436) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 97316510998665) (lf 13087244316) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466419) (lf 7379535382582227583000) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 116560715481146) (lf 6510223437) (lf 6510223437)) (node (lf 1657384043480219696) (lf 101166479573034) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1261056275853262868) (lf 1008913530995081268) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 864792845495992488) (lf 918833285130780700) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 729173) (lf 837769594571014198) (lf 729173) (lf 729173)) (node (lf 3252619) (lf 1062953978012991550) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 3178821) (lf 1122313) (lf 1122313)) (node (lf 125906229436549) (lf 94567664025616) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115943859833552900) (lf 837756400431480862) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 950357389318963242) (lf 1990887) (lf 1990887))) (node (node (lf 774698310208405636) (lf 3375485) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1417261) (lf 918817891967795224) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 112161729380396) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726059) (lf 8707655913298387664908) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403094675) (lf 954855490918711336) (lf 10403094675) (lf 10403094675)) (node (lf 133603213598867) (lf 7822347312344609701912) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709085524113) (lf 123158993305676) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023543) (lf 127555698163816) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 900827140743299136) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 954865381221548060) (lf 105015911211163) (lf 105015911211163)) (node (lf 1007709) (lf 864793391358541882) (lf 1007709) (lf 1007709)) (lf 3211535)))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 1335431) (lf 1335431)) (node (lf 10551960982613777399822) (lf 123158389555296) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823216705591) (lf 92369580261406) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056347) (lf 7822338331533634011208) (lf 2056347) (lf 2056347))) (node (node (lf 110512261111941) (lf 3440975) (lf 110512261111941) (lf 110512261111941)) (node (lf 22542605918217) (lf 7084360451406527102992) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486430125394151096454) (lf 100066832859176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 792721504474628104) (lf 15906709733) (lf 15906709733))) (node (node (lf 927828394321764490) (lf 864780748316999696) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 15906250925) (lf 7527046284777389129752) (lf 15906250925) (lf 15906250925)) (node (lf 100949364644900102929465358) (lf 7822320301741961707564) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1067481769849749676) (lf 1071944682177413140) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136316053) (lf 12886237248) (lf 117110136316053) (lf 117110136316053)) (node (lf 828761849185206420) (lf 11274616860) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 990909030104334484) (lf 7600896326860307644468) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114816699) (lf 936849888569327652) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2483200005) (lf 3309863) (lf 2483200005) (lf 2483200005)) (node (lf 123708011454623) (lf 8264825971336519286800) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 102265185058846) (lf 1581121) (lf 1581121)) (node (lf 778319) (lf 9371900865823608832078) (lf 778319) (lf 778319))) (node (node (lf 9597722763) (lf 3514795) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160359) (lf 8264979093723850162192) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906181) (lf 819747499480105000) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 936849886690279432) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090457605734408) (lf 107212987154460) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4362477585) (lf 7527082313574408159256) (lf 4362477585) (lf 4362477585)) (node (lf 44535523156041) (lf 105565330604086) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449976881) (lf 792723705108496420) (lf 7449976881) (lf 7449976881))) (node (node (lf 10268893331) (lf 837768497676632116) (lf 10268893331) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 12482723868) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728711) (lf 7822347327737772490804) (lf 1728711) (lf 1728711)) (node (lf 17114783935) (lf 936849889374634032) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 4764803079) (lf 4764803079)) (node (lf 1400995) (lf 6715326490739862650896) (lf 1400995) (lf 1400995)) (node (lf 106115288670369) (lf 8264952079822667284510) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101272225) (lf 122606956314666) (lf 15101272225) (lf 15101272225))) (node (node (lf 42333143965709) (lf 3539313) (lf 42333143965709) (lf 42333143965709)) (node (lf 8560118009301034107016) (lf 954842294161932304) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13893197963) (lf 927833890537193512) (lf 13893197963) (lf 13893197963)) (node (lf 1049465172316979368) (lf 936836692819181580) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 97317584773257) (lf 819741997224189982) (lf 97317584773257) (lf 97317584773257)) (node (lf 32439284424723) (lf 837753101896597528) (lf 32439284424723) (lf 32439284424723)) (node (lf 53331750363153) (lf 112163071557696) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315699) (lf 1062942981286101034) (lf 16846315699) (lf 16846315699))) (node (node (lf 101715094462613) (lf 900827140072210486) (lf 101715094462613) (lf 101715094462613)) (node (lf 1531963) (lf 1144013269854748700) (lf 1531963) (lf 1531963)) (node (lf 6510288921) (lf 7822320307239519846454) (lf 6510288921) (lf 6510288921)) (node (lf 3318163) (lf 1062977067757174888) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541666230281) (lf 3293509) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412526037914533249156) (lf 7379472327789397770256) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377215173) (lf 7822284265248361283614) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925315) (lf 950373881993625642) (lf 1925315) (lf 1925315))) (node (node (lf 918828891648401540) (lf 3473789) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 24741897609229) (lf 86871619387416) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 11543740460) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846250155) (lf 1044936278015803404) (lf 16846250155) (lf 16846250155))) (node (node (lf 7748434236364146507923) (lf 1008898681950724136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8929061900174174208146) (lf 9371900836136794882072) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1008921229322158224) (lf 13825441870) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800631) (lf 1044949473497514064) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579283) (lf 105564056027200) (lf 10671579283) (lf 10671579283)) (node (lf 12953542829) (lf 918839882200645660) (lf 12953542829) (lf 12953542829)) (node (lf 1007699) (lf 900822188377571386) (lf 1007699) (lf 1007699)) (lf 3457297))))) (node (node (node (node (node (lf 90119) (lf 3293461) (lf 90119) (lf 90119)) (node (lf 837756402512576650) (lf 1144024269602144328) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12886425772) (lf 954873077803057180) (lf 12886425772) (lf 12886425772)) (node (lf 1827037) (lf 8265069188806141919290) (lf 1827037) (lf 1827037))) (node (node (lf 79791760605864921497911300) (lf 3424585) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10847144904496058220550) (lf 98965710602256) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7822338331541218279556) (lf 7822320294045380313118) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 129756533555308) (lf 1876069) (lf 1876069))) (node (node (lf 9961593089371192508422) (lf 3408255) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 59926672416781) (lf 7526983234382605828120) (lf 59926672416781) (lf 59926672416781)) (node (lf 121509793800333) (lf 7600869300864496861228) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501005) (lf 792721504877281294) (lf 8389501005) (lf 8389501005))) (node (node (lf 46731190542357) (lf 13087637548) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187605) (lf 10603446300) (lf 3557187605) (lf 3557187605)) (node (lf 1728707) (lf 139653010145376) (lf 1728707) (lf 1728707)) (node (lf 16577781943) (lf 6494001601647080685604) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335443) (lf 3473695) (lf 1335443) (lf 1335443)) (node (lf 105014032031887) (lf 6198790635077291409424) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200686117051) (lf 7822176178857304195102) (lf 140200686117051) (lf 140200686117051)) (node (lf 6510321693) (lf 927851482723237960) (lf 6510321693) (lf 6510321693))) (node (node (lf 6198790635083801870468) (lf 3424599) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 810727106085814288) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874249) (lf 6715425583125804515368) (lf 57729796874249) (lf 57729796874249)) (node (lf 15369543845) (lf 6493992579054663139336) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854093) (lf 878296495538143256) (lf 26939175854093) (lf 26939175854093)) (node (lf 15906218125) (lf 100065759117336) (lf 15906218125) (lf 15906218125)) (node (lf 131405666967695) (lf 100067638165556) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735119) (lf 6494019607249497178132) (lf 8523735119) (lf 8523735119))) (node (node (lf 7822230218758660702340) (lf 14227767331) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512784544503480342) (lf 1008898681950502940) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 974931) (lf 7822284277342989189172) (lf 974931) (lf 974931)) (node (lf 1711436586065690716) (lf 8560081975002093977638) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 11074084997) (lf 3309867) (lf 11074084997) (lf 11074084997)) (node (lf 864779649745617040) (lf 774698303697944592) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 21475369008) (lf 116558836432926) (lf 21475369008) (lf 21475369008)) (node (lf 2089183) (lf 950352988990685192) (lf 2089183) (lf 2089183))) (node (node (lf 11476787339) (lf 3309923) (lf 11476787339) (lf 11476787339)) (node (lf 101716168319113) (lf 864770301614358544) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262138234951729288) (lf 837761897989619752) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 860261) (lf 8707800026287440527368) (lf 860261) (lf 860261))) (node (node (lf 88520417992841) (lf 100066497314844) (lf 88520417992841) (lf 88520417992841)) (node (lf 106114751733905) (lf 7084369463003828371480) (lf 106114751733905) (lf 106114751733905)) (node (lf 5436465225) (lf 123157516910646) (lf 5436465225) (lf 5436465225)) (node (lf 7315726385) (lf 1062939682751217700) (lf 7315726385) (lf 7315726385))) (node (node (lf 12282159251) (lf 918841538447507508) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719513) (lf 14227767324) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023623) (lf 9371900851529957670964) (lf 2023623) (lf 2023623)) (node (lf 2080960) (lf 8707718983484380266544) (lf 2080960) (lf 2080960)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 13355786375) (lf 13355786375)) (node (lf 88255274414894044227608610) (lf 7600770206279531741200) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1614019) (lf 7822239229252087496734) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 107762877620292) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884532266470469812234) (lf 774702701744455704) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535388872717) (lf 1008898683830009896) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742795) (lf 828752500785184780) (lf 7315742795) (lf 7315742795))) (node (node (lf 7674566190327676371080) (lf 900806791724818462) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 102816619602099) (lf 864774699660869656) (lf 102816619602099) (lf 102816619602099)) (node (lf 114912858316945) (lf 139650862661696) (lf 114912858316945) (lf 114912858316945)) (node (lf 1024085) (lf 1062946279820984368) (lf 1024085) (lf 1024085))) (node (node (lf 101715631349897) (lf 900822190994817082) (lf 101715631349897) (lf 101715631349897)) (node (lf 11585104749883086422042) (lf 954863182198259740) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564368585) (lf 927841587118587958) (lf 14564368585) (lf 14564368585)) (node (lf 3178761) (lf 8707800059272789360708) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1106053) (lf 3473689) (lf 1106053) (lf 1106053)) (node (lf 1279072873654468628) (lf 1008922875703066708) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 35738356244535) (lf 1144026463994478620) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810587) (lf 1144016568390221882) (lf 1810587) (lf 1810587))) (node (node (lf 92919001325703) (lf 3244363) (lf 92919001325703) (lf 92919001325703)) (node (lf 819747502366670982) (lf 109960827043856) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1630279) (lf 927828392979054622) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 7674476113383164837896) (lf 7047258149) (lf 7047258149))) (node (node (lf 113809185431687) (lf 3539327) (lf 113809185431687) (lf 113809185431687)) (node (lf 95119232770189) (lf 7379454317788934766616) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117504253868195217548) (lf 6863008545114027376684) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016824868412175078228012) (lf 828759097989267470) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 83418980840616371454885892) (lf 918828892922937388) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101716973740181) (lf 864777994168942620) (lf 101716973740181) (lf 101716973740181)) (node (lf 5704818709) (lf 7527091336166825705524) (lf 5704818709) (lf 5704818709)) (node (lf 8523849851) (lf 828755800930730020) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 872488965) (lf 3195173) (lf 872488965) (lf 872488965)) (node (lf 8191210140627843072142) (lf 6715299469142098378768) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105015911309471) (lf 94568603549726) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241755165) (lf 1144024264971616328) (lf 6241755165) (lf 6241755165))) (node (node (lf 7379454317793767399558) (lf 3490139) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10920940892388331929608) (lf 7822239221555506102288) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 99135754527527676485877768) (lf 7527082322370501181480) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927719) (lf 7674593206973476683784) (lf 7449927719) (lf 7449927719))) (node (node (lf 26939175837705) (lf 878304192119652376) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288703017) (lf 116558433779736) (lf 3288703017) (lf 3288703017)) (node (lf 131405532684431) (lf 112162266251316) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144045712696983758) (lf 8707655917696434176020) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1677910035) (lf 15033720928) (lf 1677910035) (lf 1677910035)) (node (lf 135802102669491) (lf 819749693805658140) (lf 135802102669491) (lf 135802102669491)) (node (lf 974871) (lf 7822320306140008218676) (lf 974871) (lf 974871)) (node (lf 14093884496544365527102) (lf 828759099868315690) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221601413) (lf 3195187) (lf 13221601413) (lf 13221601413)) (node (lf 1008911880453030032) (lf 837748699420655632) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 106115691323553) (lf 6715425577628246376478) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600517712) (lf 1062926485121818636) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 128105521225897) (lf 900799098633388048) (lf 128105521225897) (lf 128105521225897)) (node (lf 7181279307) (lf 7527172394363048755240) (lf 7181279307) (lf 7181279307)) (node (lf 7047028777) (lf 828743704692031500) (lf 7047028777) (lf 7047028777))) (node (node (lf 114909770817679) (lf 116561319460892) (lf 114909770817679) (lf 114909770817679)) (node (lf 105564995944592) (lf 819738703387082776) (lf 105564995944592) (lf 105564995944592)) (node (lf 53331750395977) (lf 109963645616186) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657385143260479536) (lf 1062940782262845478) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1253401) (lf 954862082686738484) (lf 1253401) (lf 1253401)) (node (lf 101716973658265) (lf 837768490630152220) (lf 101716973658265) (lf 101716973658265)) (node (lf 1777753) (lf 7379535399074901999670) (lf 1777753) (lf 1777753)) (node (lf 3162371) (lf 1062950679075455026) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 11208417415) (lf 11208417415)) (node (lf 99517413531813) (lf 6641584550441164013584) (lf 99517413531813) (lf 99517413531813)) (node (lf 46734412161093) (lf 7527109338470707314718) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876163) (lf 950367284521107492) (lf 1876163) (lf 1876163))) (node (node (lf 95117487743109) (lf 3539321) (lf 95117487743109) (lf 95117487743109)) (node (lf 1053936882281627786) (lf 837753097467166744) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344237589254090412032012) (lf 102266124582956) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 8707628891700623392780) (lf 16040960235) (lf 16040960235))) (node (node (lf 7674638256168252833928) (lf 1008913529518686238) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 102816619585683) (lf 900803496679899160) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085556937) (lf 123158724870216) (lf 123709085556937) (lf 123709085556937)) (node (lf 696373) (lf 104465953980478) (lf 696373) (lf 696373))) (node (node (lf 7969822186296669536392) (lf 1008913531397734458) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12550824091) (lf 900822184887795740) (lf 12550824091) (lf 12550824091)) (node (lf 14564270233) (lf 1144014369366966326) (lf 14564270233) (lf 14564270233)) (lf 3178765)))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 1597573) (lf 1597573)) (node (lf 1302559) (lf 116556554731587) (lf 1302559) (lf 1302559)) (node (lf 69823350956087) (lf 116556554731548) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728667) (lf 927847084676726848) (lf 1728667) (lf 1728667))) (node (node (lf 92918464454789) (lf 3457357) (lf 92918464454789) (lf 92918464454789)) (node (lf 1035927981061849222) (lf 9664692240) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893181639) (lf 1144001175227432990) (lf 13893181639) (lf 13893181639)) (node (lf 827461) (lf 738678308946083848) (lf 827461) (lf 827461))) (node (node (lf 711647915559436422) (lf 810727101253836816) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 130303739125901) (lf 94568200896536) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898083468) (lf 8264961094718503436332) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307833233580) (lf 882793497827508244) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 117110136283283) (lf 13087703092) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416622741) (lf 954849988058529820) (lf 12416622741) (lf 12416622741)) (node (lf 8117540287063797563540) (lf 819754096549871668) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523833403) (lf 8707655926492527198244) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 1409392645) (lf 1409392645)) (node (lf 123705863954585) (lf 7526956208386795044880) (lf 123705863954585) (lf 123705863954585)) (node (lf 864796144299327646) (lf 8264916051025648255006) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 14832804045) (lf 1008918475039309900) (lf 14832804045) (lf 14832804045))) (node (node (lf 5033271307) (lf 3440993) (lf 5033271307) (lf 5033271307)) (node (lf 101716705222823) (lf 7379535378184181071888) (lf 101716705222823) (lf 101716705222823)) (node (lf 110514274869385) (lf 810740300225347624) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 8560081958509419560968) (lf 15638257831) (lf 15638257831))) (node (node (lf 10035389073414974177288) (lf 89620399226904) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 35737416572945) (lf 6715425574329711493144) (lf 35737416572945) (lf 35737416572945)) (node (lf 8781650092566125265038) (lf 12080611380) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139654017630414) (lf 8781587009179482718228) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 2080563219) (lf 1597564) (lf 2080563219) (lf 2080563219)) (node (lf 9076653869361651925142) (lf 1144008871808172060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777863) (lf 7822338320538517733428) (lf 1777863) (lf 1777863)) (node (lf 17114816751) (lf 828760199782613040) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 7231862348606289805445) (lf 3359031) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 417827) (lf 79173158928400) (lf 417827) (lf 417827)) (node (lf 1581241) (lf 7527082316872943042590) (lf 1581241) (lf 1581241)) (node (lf 15101305041) (lf 950352989795991572) (lf 15101305041) (lf 15101305041))) (node (node (lf 42333143932939) (lf 3457393) (lf 42333143932939) (lf 42333143932939)) (node (lf 8560081976655523119240) (lf 918813497142902800) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893214411) (lf 9371846801737359360040) (lf 13893214411) (lf 13893214411)) (node (lf 128108541542600) (lf 792721504743063564) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114908697043081) (lf 139651063988252) (lf 114908697043081) (lf 114908697043081)) (node (lf 32439284441139) (lf 7527109335172172431384) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750395921) (lf 123157785346106) (lf 53331750395921) (lf 53331750395921)) (node (lf 1990771) (lf 882798996190953514) (lf 1990771) (lf 1990771))) (node (node (lf 1261056275853262856) (lf 98964368424995) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 864792845495992472) (lf 927840484519739420) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973385241) (lf 7379562420672666271798) (lf 5973385241) (lf 5973385241)) (node (lf 3260675) (lf 1062957276547874884) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13745036271623) (lf 3195205) (lf 13745036271623) (lf 13745036271623)) (node (lf 6641602578041397330052) (lf 6641602564839673528336) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111747322053) (lf 7379562407478526738462) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 116010826154026) (lf 1892547) (lf 1892547))) (node (node (lf 918813498284261508) (lf 3391869) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055131685) (lf 927825091356753944) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 113261241024556) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846282987) (lf 828760197366693900) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013707411) (lf 954870334661230632) (lf 12013707411) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 927825094444171288) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1008921229322191048) (lf 13691224140) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1040503) (lf 129754721419372) (lf 1040503) (lf 1040503))) (node (node (lf 2080612379) (lf 918841539252813888) (lf 2080612379) (lf 2080612379)) (node (lf 138001528610987) (lf 102262903357468) (lf 138001528610987) (lf 138001528610987)) (node (lf 761883) (lf 7600959380553625829434) (lf 761883) (lf 761883)) (lf 3244303)))) (node (node (node (node (lf 1597575) (lf 3522845) (lf 1597575) (lf 1597575)) (node (lf 10551960982613777367054) (lf 139648916504700) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216705567) (lf 6641584558137745408030) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956932425629850) (lf 8265060189303468556360) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 92919001391241) (lf 3457359) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727112241189) (lf 7379508356586416799760) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 102265856147496) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 101165808287752) (lf 15638241477) (lf 15638241477))) (node (node (lf 927828394321764486) (lf 918841536031588368) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 130304007577741) (lf 7822194189957278826520) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929432590) (lf 8265042159511796252716) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307430383788) (lf 6272631656766815633428) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 117110136283269) (lf 13087801408) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 810740295393411100) (lf 1499191) (lf 1499191)) (node (lf 729171) (lf 837768495059386420) (lf 729171) (lf 729171)) (node (lf 16846315707) (lf 1044936279626416164) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630683653) (lf 3522857) (lf 4630683653) (lf 4630683653)) (node (lf 106113677861009) (lf 684626316519211024) (lf 106113677861009) (lf 106113677861009)) (node (lf 175926223028272) (lf 105563719991326) (lf 175926223028272) (lf 175926223028272)) (node (lf 1040479) (lf 1144027563506499662) (lf 1040479) (lf 1040479))) (node (node (lf 10403029131) (lf 3539297) (lf 10403029131) (lf 10403029131)) (node (lf 128104447402121) (lf 837748703850086416) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595131529) (lf 9371765736944066543656) (lf 128106595131529) (lf 128106595131529)) (node (lf 15503777959) (lf 1044936277747367944) (lf 15503777959) (lf 15503777959))) (node (node (lf 79724190736521) (lf 92369915805724) (lf 79724190736521) (lf 79724190736521)) (node (lf 11215908654132547092496) (lf 7822230218754297856024) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750412365) (lf 109963377180726) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449944145) (lf 101166076919844) (lf 7449944145) (lf 7449944145))) (node (node (lf 10671562903) (lf 864790088797028387) (lf 10671562903) (lf 10671562903)) (node (lf 106115288719541) (lf 12885426204) (lf 106115288719541) (lf 106115288719541)) (node (lf 2023635) (lf 927840487606960180) (lf 2023635) (lf 2023635)) (node (lf 17114718399) (lf 1044936280431722544) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 2617368583) (lf 3522871) (lf 2617368583) (lf 2617368583)) (node (lf 1466531) (lf 6862900443329807499280) (lf 1466531) (lf 1466531)) (node (lf 12953526449) (lf 810734802667208734) (lf 12953526449) (lf 12953526449)) (node (lf 15101206689) (lf 122607358967856) (lf 15101206689) (lf 15101206689))) (node (node (lf 42334217707533) (lf 3309941) (lf 42334217707533) (lf 42334217707533)) (node (lf 1400875) (lf 1008885489690476560) (lf 1400875) (lf 1400875)) (node (lf 8634004080183119200394) (lf 9371873823335123632168) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108541313192) (lf 1044923083876270092) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 114909770817673) (lf 819744752982736926) (lf 114909770817673) (lf 114909770817673)) (node (lf 63225878470707) (lf 7379562404179991855128) (lf 63225878470707) (lf 63225878470707)) (node (lf 5436416017) (lf 113262583201856) (lf 5436416017) (lf 5436416017)) (node (lf 1126035163082014898) (lf 101166882226224) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 88520954912905) (lf 954870335600754742) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576115755) (lf 837769590141796380) (lf 34638576115755) (lf 34638576115755)) (node (lf 729161) (lf 900819989354315830) (lf 729161) (lf 729161)) (node (lf 3326211) (lf 1071984267011932264) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40133852274697) (lf 3342661) (lf 40133852274697) (lf 40133852274697)) (node (lf 8412526040113556504708) (lf 7527046280379342618640) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 864777998195752990) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 1044951123436044330) (lf 1925283) (lf 1925283))) (node (node (lf 1171471) (lf 3506557) (lf 1171471) (lf 1171471)) (node (lf 59926403964965) (lf 6641539518842936737816) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724033677) (lf 139649520484396) (lf 114912724033677) (lf 114912724033677)) (node (lf 15772246187) (lf 1062950676525318156) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220629) (lf 92369916493864) (lf 1220629) (lf 1220629)) (node (lf 8929061901273685835922) (lf 1008889887736987672) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1008921229187940496) (lf 123159530176596) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17114783987) (lf 1062963872007028816) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671579275) (lf 107215269625920) (lf 10671579275) (lf 10671579275)) (node (lf 12550840493) (lf 954868679756480540) (lf 12550840493) (lf 12550840493)) (node (lf 1007691) (lf 7822338323837052616762) (lf 1007691) (lf 1007691)) (lf 3522833))))) (node (node (node (node (node (lf 155655) (lf 3375385) (lf 155655) (lf 155655)) (node (lf 15944730714125) (lf 954875284275494988) (lf 15944730714125) (lf 15944730714125)) (node (lf 12483723436) (lf 109959484866588) (lf 12483723436) (lf 12483723436)) (node (lf 1810643) (lf 927843786141843514) (lf 1810643) (lf 1810643))) (node (node (lf 79791760605869319544422404) (lf 3457353) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88859811120682653817520134) (lf 100065222246416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 900806795214782494) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 1062963868517163088) (lf 7315726437) (lf 7315726437))) (node (node (lf 87420906365067) (lf 3441023) (lf 87420906365067) (lf 87420906365067)) (node (lf 59926403915789) (lf 7822131139562495524888) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 7822230229749414133804) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389500973) (lf 101165808336910) (lf 8389500973) (lf 8389500973))) (node (node (lf 29139004465157) (lf 819749693805658147) (lf 29139004465157) (lf 29139004465157)) (node (lf 3557072917) (lf 810734797835190300) (lf 3557072917) (lf 3557072917)) (node (lf 1990867) (lf 17046683772) (lf 1990867) (lf 1990867)) (node (lf 1144050111280365750) (lf 828753601907441700) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1597587) (lf 3490079) (lf 1597587) (lf 1597587)) (node (lf 8191075032088930599054) (lf 6346364587667236257808) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691372703) (lf 8264898036627138740254) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 8265096218100487585864) (lf 6241820749) (lf 6241820749))) (node (node (lf 7379382255801213173892) (lf 3490135) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128485) (lf 9371756716550672252944) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877828) (lf 6862999535715749363752) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892455) (lf 7674584199774221926408) (lf 1892455) (lf 1892455))) (node (node (lf 44531361898509) (lf 13087473688) (lf 44531361898509) (lf 44531361898509)) (node (lf 8707655931444491223180) (lf 102264782405656) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405532717255) (lf 102266661453876) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826438291535) (lf 828755799856988180) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 954862087049461892) (lf 14228414548) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091763) (lf 92367298560028) (lf 105015777091763) (lf 105015777091763)) (node (lf 679959) (lf 864790092823658548) (lf 679959) (lf 679959)) (node (lf 2089087) (lf 8707655927592038826022) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221568645) (lf 3326251) (lf 13221568645) (lf 13221568645)) (node (lf 1008894837821472912) (lf 9663905808) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12953575609) (lf 123155906297886) (lf 12953575609) (lf 12953575609)) (node (lf 1826975) (lf 950373879711924232) (lf 1826975) (lf 1826975))) (node (node (lf 13624270987) (lf 3342691) (lf 13624270987) (lf 13624270987)) (node (lf 128105521160357) (lf 7527172381168909221904) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262142083443769480) (lf 7379562412976084877352) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047258185) (lf 8781587002582412951560) (lf 7047258185) (lf 7047258185))) (node (node (lf 97316511015049) (lf 107214597963804) (lf 97316511015049) (lf 97316511015049)) (node (lf 864788446778294416) (lf 7379517368183718068248) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 44535523123217) (lf 12214829110) (lf 44535523123217) (lf 44535523123217)) (node (lf 7315529777) (lf 765703206855852070) (lf 7315529777) (lf 7315529777))) (node (node (lf 10671546503) (lf 927840490224205876) (lf 10671546503) (lf 10671546503)) (node (lf 101717107875993) (lf 15033171996) (lf 101717107875993) (lf 101717107875993)) (node (lf 1630359) (lf 1008905280899776564) (lf 1630359) (lf 1630359)) (node (lf 17047486656) (lf 8560226095687728234544) (lf 17047486656) (lf 17047486656)))) (node (node (node (lf 10134610055) (lf 3408193) (lf 10134610055) (lf 10134610055)) (node (lf 88255274378863047984037892) (lf 8264852992934283558928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 819742001921966110) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 127554087092307) (lf 1892581) (lf 1892581))) (node (node (lf 81000834017453136196747268) (lf 3449251) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 102815948431499) (lf 10200776728) (lf 102815948431499) (lf 102815948431499)) (node (lf 59928820162573) (lf 1144006672785571880) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 8707601870102859120652) (lf 7315742763) (lf 7315742763))) (node (node (lf 7674638247921714299016) (lf 900806791725080606) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 100617462112403) (lf 9371810764144247308312) (lf 100617462112403) (lf 100617462112403)) (node (lf 123709085573321) (lf 112163608428616) (lf 123709085573321) (lf 123709085573321)) (node (lf 1024053) (lf 1071953479075741744) (lf 1024053) (lf 1024053))) (node (node (lf 6789122479188201341064) (lf 900827140340645946) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12819325099) (lf 100063880069148) (lf 12819325099) (lf 12819325099)) (node (lf 14564368537) (lf 954863184882860086) (lf 14564368537) (lf 14564368537)) (node (lf 3211529) (lf 8707908145663846449220) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138821) (lf 3490073) (lf 1138821) (lf 1138821)) (node (lf 1279072873654468620) (lf 1008922877850550356) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 35738356244511) (lf 954876376337989660) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827019) (lf 7527172407557188288576) (lf 1827019) (lf 1827019))) (node (node (lf 110511187370119) (lf 3375437) (lf 110511187370119) (lf 110511187370119)) (node (lf 1035927981128999074) (lf 112159850332176) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5302198343) (lf 954849990743326750) (lf 5302198343) (lf 5302198343)) (node (lf 893029) (lf 720654014831771656) (lf 893029) (lf 893029))) (node (node (lf 113810124972175) (lf 878285499884830736) (lf 113810124972175) (lf 113810124972175)) (node (lf 130303739125925) (lf 7822176175558769311768) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707800064226900869260) (lf 7379517379178834346028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 130307900154029) (lf 1062950676659535886) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 83418980840616371656237060) (lf 918841537910636588) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12148170917) (lf 900806791724777500) (lf 12148170917) (lf 12148170917)) (node (lf 102762089264516544363790356) (lf 7600878312461798129716) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389615723) (lf 8707628904894762926116) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 1409359877) (lf 1409359877)) (node (lf 8191210140077751713934) (lf 6862873421732043227152) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866551) (lf 6862963501421172195358) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389369885) (lf 8265069198701746569292) (lf 8389369885) (lf 8389369885))) (node (node (lf 7379454317793767399556) (lf 3318163) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318121824421) (lf 8264961079325340647440) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485861384) (lf 7600869298665473605672) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 8560036922513145774088) (lf 16040927463) (lf 16040927463))) (node (node (lf 44531361882121) (lf 864780748853870616) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416605713) (lf 123155503644696) (lf 35737416605713) (lf 35737416605713)) (node (lf 8781650092566125297862) (lf 113261777895476) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139654017663206) (lf 828760197903564820) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 2080579607) (lf 15033983072) (lf 2080579607) (lf 2080579607)) (node (lf 105015642841255) (lf 900814488306286620) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038938879508502) (lf 900818889842688052) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 14093884494345342271550) (lf 8707655929791062081578) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 11074183301) (lf 3227955) (lf 11074183301) (lf 11074183301)) (node (lf 303139) (lf 864770297587531792) (lf 303139) (lf 303139)) (node (lf 12953575585) (lf 6862999530218191224862) (lf 12953575585) (lf 12953575585)) (node (lf 1585320401457348696) (lf 1062965519932293132) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (node (lf 128105521160329) (lf 9371846788543219826704) (lf 128105521160329) (lf 128105521160329)) (node (lf 5167996939) (lf 7822320299542938452008) (lf 5167996939) (lf 5167996939)) (node (lf 7047028777) (lf 738678309214519308) (lf 7047028777) (lf 7047028777))) (node (node (lf 114910844559503) (lf 123158389325852) (lf 114910844559503) (lf 114910844559503)) (node (lf 105564995911824) (lf 9371765728147973521432) (lf 105564995911824) (lf 105564995911824)) (node (lf 5436448841) (lf 112162668904506) (lf 5436448841) (lf 5436448841)) (node (lf 1657385143260282928) (lf 792727003643379754) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1261021641035644936) (lf 954870335466537012) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 106115288604825) (lf 864790088797028380) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510288981) (lf 7527109351664846848054) (lf 6510288981) (lf 6510288981)) (node (lf 3187075) (lf 936853188446388286) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3522881) (lf 13356032135) (lf 13356032135)) (node (lf 95119098552453) (lf 7822176171160722800656) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681079912863791333380) (lf 7600896314765679738910) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 950352991003951142) (lf 1876131) (lf 1876131))) (node (node (lf 112709673787525) (lf 3187075) (lf 112709673787525) (lf 112709673787525)) (node (lf 8633913990596238000266) (lf 864774695634042904) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827939109294114947084) (lf 105564659515436) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846266603) (lf 828759097855049740) (lf 16846266603) (lf 16846266603))) (node (node (lf 3422724115) (lf 13087604776) (lf 3422724115) (lf 3422724115)) (node (lf 133603213631667) (lf 7600977376260437671960) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912724066449) (lf 13422788680) (lf 114912724066449) (lf 114912724066449)) (node (lf 8389304373) (lf 107764488863812) (lf 8389304373) (lf 8389304373))) (node (node (lf 7969822190145161576584) (lf 102265521143866) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550758555) (lf 918836583665713180) (lf 12550758555) (lf 12550758555)) (node (lf 1008925627771322520) (lf 7379562422871689527354) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3244301)))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 1138823) (lf 1138823)) (node (lf 10551960965571011592206) (lf 116561319788628) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956063) (lf 1144030862041055260) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056395) (lf 954868682440998976) (lf 2056395) (lf 2056395))) (node (node (lf 110510650499205) (lf 3490125) (lf 110510650499205) (lf 110510650499205)) (node (lf 1384489) (lf 6715425569931664982032) (lf 1384489) (lf 1384489)) (node (lf 13490512007) (lf 94569274638376) (lf 13490512007) (lf 13490512007)) (node (lf 827429) (lf 747685508200841224) (lf 827429) (lf 827429))) (node (node (lf 7600770206283894702214) (lf 810737552788455440) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879686309) (lf 6862963498122637312024) (lf 11879686309) (lf 11879686309)) (node (lf 100949364644900102929465414) (lf 8264979109117012951084) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1067481769849749676) (lf 1044923084413141012) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516071190661) (lf 13087719478) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 86869740339228) (lf 101716973625493) (lf 101716973625493)) (node (lf 990910679573217428) (lf 7379535397975390371892) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 17114816755) (lf 828760198977306660) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 2483134469) (lf 2483134469)) (node (lf 106113677910161) (lf 7600743184681767469072) (lf 106113677910161) (lf 106113677910161)) (node (lf 1144019871287689398) (lf 98966650126366) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 123160135106764) (lf 1144026463994871884) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 2885804043) (lf 3473761) (lf 2885804043) (lf 2885804043)) (node (lf 97318121824393) (lf 7527109330774125920272) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107132035269) (lf 9371756729744811786280) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 8707655911099364409352) (lf 16040911047) (lf 16040911047))) (node (node (lf 10035389090457605750796) (lf 107212585271320) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362477609) (lf 6862999526919656341528) (lf 4362477609) (lf 4362477609)) (node (lf 8781650092016033906830) (lf 139650057355316) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449976937) (lf 747687708834709540) (lf 7449976937) (lf 7449976937))) (node (node (lf 2080563207) (lf 17047249022) (lf 2080563207) (lf 2080563207)) (node (lf 9076626847213796245654) (lf 12080021532) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023641) (lf 918833288352202804) (lf 2023641) (lf 2023641)) (node (lf 17114816703) (lf 8707664940288851722288) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 1006706695) (lf 3408183) (lf 1006706695) (lf 1006706695)) (node (lf 1351843) (lf 86871082516496) (lf 1351843) (lf 1351843)) (node (lf 1581233) (lf 7600869293167915466782) (lf 1581233) (lf 1581233)) (node (lf 15101304993) (lf 122606553661476) (lf 15101304993) (lf 15101304993))) (node (node (lf 15944059559941) (lf 3482023) (lf 15944059559941) (lf 15944059559941)) (node (lf 8560118005452542083208) (lf 9371864802941729341456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 15772262603) (lf 7822338313941447966760) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542568) (lf 101165808320524) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 97317584773261) (lf 756694358199435294) (lf 97317584773261) (lf 97317584773261)) (node (lf 63225610018867) (lf 7600896311467144855576) (lf 63225610018867) (lf 63225610018867)) (node (lf 5436448785) (lf 12483264570) (lf 5436448785) (lf 5436448785)) (node (lf 942131) (lf 936842191719497770) (lf 942131) (lf 942131))) (node (node (lf 1261056275853246472) (lf 98966986260532) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 864792845495894168) (lf 954862082686615580) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 6510288969) (lf 7527136373262611120182) (lf 6510288969) (lf 6510288969)) (node (lf 3285391) (lf 1044949475108126800) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852209159) (lf 3227973) (lf 40133852209159) (lf 40133852209159)) (node (lf 8412526040113757855906) (lf 6715389541134645952528) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125907840344261) (lf 7527136360068471586846) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 950363986388828202) (lf 1892515) (lf 1892515))) (node (node (lf 918828891648401546) (lf 3416479) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941055131661) (lf 954846689523630104) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 116559775957036) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 855785093665898508) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 1008898681950502947) (lf 12013723795) (lf 12013723795)) (node (lf 8929061901273753084066) (lf 8265096191712208519192) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 941365585509941392) (lf 116562057658446) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974951) (lf 130854233047150) (lf 974951) (lf 974951))) (node (node (lf 3959660571) (lf 954870336271843392) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 1144016568389681180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778315) (lf 7822320309438543102010) (lf 778315) (lf 778315)) (lf 3375377)))) (node (node (node (node (lf 1204363) (lf 3359007) (lf 1204363) (lf 1204363)) (node (lf 86441664369572064459407374) (lf 139651063988348) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216672799) (lf 6862945487022662680606) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321749) (lf 918844283468480584) (lf 6510321749) (lf 6510321749))) (node (node (lf 110511187435657) (lf 3490127) (lf 110511187435657) (lf 110511187435657)) (node (lf 26940786663433) (lf 7527082309176361648144) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874309) (lf 109962437656616) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 936836692550746120) (lf 15638241445) (lf 15638241445))) (node (node (lf 927828394254614662) (lf 107212048400400) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11611185293) (lf 8264916047727113371672) (lf 11611185293) (lf 11611185293)) (node (lf 100949364644899552838074382) (lf 8265060173910305767468) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 6493992585651732906004) (lf 1957999) (lf 1957999))) (node (node (lf 810731505810817156) (lf 13423370312) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307680295) (lf 837761893560287260) (lf 34638307680295) (lf 34638307680295)) (node (lf 974937) (lf 7379562419573154644020) (lf 974937) (lf 974937)) (node (lf 16846250171) (lf 1062950678135930916) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630814725) (lf 3162411) (lf 4630814725) (lf 4630814725)) (node (lf 123705863905425) (lf 9371630615761105649680) (lf 123705863905425) (lf 123705863905425)) (node (lf 21475369022) (lf 109961766567966) (lf 21475369022) (lf 21475369022)) (node (lf 778271) (lf 1008922873085821012) (lf 778271) (lf 778271))) (node (node (lf 11476770955) (lf 3162467) (lf 11476770955) (lf 11476770955)) (node (lf 101716705222821) (lf 9371783738148436525072) (lf 101716705222821) (lf 101716705222821)) (node (lf 8560262142083443769540) (lf 7084387486198430908456) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 7674701293364533772296) (lf 1908841) (lf 1908841))) (node (node (lf 88520417992845) (lf 1335324) (lf 88520417992845) (lf 88520417992845)) (node (lf 106114751766697) (lf 810731504132325400) (lf 106114751766697) (lf 106114751766697)) (node (lf 5436465229) (lf 112162400469046) (lf 5436465229) (lf 5436465229)) (node (lf 7449944113) (lf 882795697656070180) (lf 7449944113) (lf 7449944113))) (node (node (lf 10268893319) (lf 900818886352863267) (lf 10268893319) (lf 10268893319)) (node (lf 101717107974313) (lf 13422362652) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728663) (lf 9371873829932193398836) (lf 1728663) (lf 1728663)) (node (lf 9408965512754617893054) (lf 1062950678941237296) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 9597689991) (lf 9597689991)) (node (lf 1351717) (lf 7084261372214724771856) (lf 1351717) (lf 1351717)) (node (lf 12953526433) (lf 9371756724247253647390) (lf 12953526433) (lf 12953526433)) (node (lf 8302034753247350751392) (lf 12349341779) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 42333143932933) (lf 3252619) (lf 42333143932933) (lf 42333143932933)) (node (lf 10994520700901422022666) (lf 1143993478646038544) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1679437) (lf 8265096200508301541416) (lf 1679437) (lf 1679437)) (node (lf 128108407095464) (lf 1062937482385784844) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 114910844559497) (lf 819741998096760862) (lf 114910844559497) (lf 114910844559497)) (node (lf 92484965266054652776169490) (lf 7527136356769936703512) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6510223377) (lf 116561118134336) (lf 6510223377) (lf 6510223377)) (node (lf 1024115) (lf 882802294725836848) (lf 1024115) (lf 1024115))) (node (node (lf 101715631349909) (lf 1008913531129298998) (lf 101715631349909) (lf 101715631349909)) (node (lf 67624193450035) (lf 864791188308672540) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973286937) (lf 7822338321638029361206) (lf 5973286937) (lf 5973286937)) (node (lf 3350935) (lf 1071986466035187820) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926016521) (lf 3293511) (lf 40134926016521) (lf 40134926016521)) (node (lf 1368103) (lf 8264916043329066860560) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 9371810767442782191646) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990851) (lf 1062965521945559082) (lf 1990851) (lf 1990851))) (node (node (lf 43432789811215) (lf 3539325) (lf 43432789811215) (lf 43432789811215)) (node (lf 59926403964941) (lf 6862900447727854010392) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306960662733) (lf 6862999537914772619308) (lf 130306960662733) (lf 130306960662733)) (node (lf 9224444023324234301610) (lf 8707800028486463782924) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 15944596496403) (lf 11543085091) (lf 15944596496403) (lf 15944596496403)) (node (lf 1482805) (lf 1143997876692549656) (lf 1482805) (lf 1482805)) (node (lf 696403) (lf 14228095060) (lf 696403) (lf 696403)) (node (lf 16577880247) (lf 1062977066146562152) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550660251) (lf 954873085252239432) (lf 12550660251) (lf 12550660251)) (node (lf 12953493677) (lf 105561438289948) (lf 12953493677) (lf 12953493677)) (node (lf 614427) (lf 8265060181606887161914) (lf 614427) (lf 614427)) (lf 3178773))))))
set_option maxRecDepth 524288 in
private def p31383 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b0a004c37f0012095c200827b009e3a4c0258e8d00560d64179870d1d821184420869506160c847588ec50dc602cc27482e320c6039a200c6a30fa10d66004837f04e63acc12b827704ea1a8c0258ec5118e1c6a004cebb0012100475c4009858e3b0c34482b11d5a1aac83b8297108200241bf825706b20d541c28e93009e09f435186a51d8a3b04230898d1d621b9c1418665107223c4460498d86fe3fbc027884100120f6c12b82ef017e421c4c64401a0ee210400483db06fe401c1bf9077108200241ed83c30801401e12b90489d7f23bc41b484184a63ac418582551d72094c83c8eb080130dfc1398eb304ae002442082f304ee09d4351804b1d8a231e1828e8c90830dfc004825710821a8c190827690830dfc004870d1d82118412b8ec50d1e1b8c38d830b1d621f4413d802b0096013c7468e93016613a4073906305c91f4676282731d661a7c83e470d84ae014c352827a80731a3c230803909d211cc3b7870c8e373b141bf825720b209d4760804b208e3a32371cec506fe095c37086e71d620c2c803827486af1abc36b40099d763afc1858ebf0dc60b1c76182b11d5a1aac38d8eb9052e3ac4839906f06ae21043e88839050a00248268ec50d0e231a826c3211d7f1c6c75c908b1d7d411e28784e919e53afe1638ec306fe09cc7598257209a09f24c6c25704fa1a9476086a31d8a09cc7598e8d0a1e13a44c69046918f230c37388470fbf19943ef88c68dc70dfc1398eb304ae0bcc37190531d611b8e17982c71d860ac475686ab0e363ae414b837f04ae421c8448ec7211a09f433486850d461a941778ec51d821b8c23087570cca0f9c4608ebf0fa20e7c835508d8e363ae4845c04f070a3a4a844c37f210e0bcc12b904ea10f0bcc1398eb304ae003c05f827d1d1a1a8c1828ec4a10b077c74f47d388ce01ac29686b709351c6e1bf82731d66095c38d8e93009e1f4c13e904b8d3e1a8c8258ec2a1070fac75848c38dce0b823e9c71b1d260a5c1bf825706163ac475d82b1058e41cc7568ec3073a41bc3558fed1082210c3aa87d10fa620e44618689050a002433286e706423b12840c7130de31bbc378861ca0ff1e9c3e2506f85e609cc8378eb2a0fb1d1476150739d620bcc14b827320e63aca83dc1cb07711c6e38d8eb1061641e61bf825720f219a433583eb06f6007c177507986fe41c612b827d001e00441f5837b0cf20bba832c04b1d1a003c1398eb304ae0c1476283eb20c91c6e1bf82731d66095c83b871b20a70bdc17c8e8d1d8a012c351827c8e3741c41ce90771d760b1c761827305623ab414b8eb3209a0dfc34486ab04ae09f4008802b0096014c1bc8e8d1d8219e4230905309be13a438d8ec4a0ef09cc7598ebb058e3b0c83ac321209541c614b82731d6641c41798ebb20e70ac41638ead1d861aac14188390fa22104837d06f05c23a3437383231d8941c61bf8ebb052e09cc759825705620b1c7568ec30d560a0c41c87d1108241bc746804b04fa1a8c76286e705f20b82837c0b305ee0b7a139c31704e63aea836c8f11081214637982ec86bf05bc1af47d78fae2142835c83905051fb683187eca0d3119402986a5090d419e23280530d4a1222832c6f305dd20160c587db8fb62012831c8ef107d213641c88f11099418605f82eca0bf005c17645158b720ee2287c5150c12143a82ec8af0fe1416e3f788df10ed09ce15f825720b23b0482d8273072609da139c04f1d26012c746802b001e118412b86690d0a1a8c1398ec509d2163423988730f9e20fc1768eb104a61b9c05982ff05ca0f6c203505b857e095c1c98274a0b3095c02986a504f1415e46f882ea0ab1bf406582ee931b03144c6827d0cd20bb2829c0b301ce1f3c41b883f05060b7c1ce835507b60dd475c40e78fda21cc073818908e541463e988c30cc9413e37c82eca09b1a8c825c7451d8941261ba8377002219ac13e50479d1a0ca47488167024a29f2822c6310bc6197a821c3250e331c64334871ca083094c02e8284a07f240c40f503d8d3a1b5208ec6190a19046e08d801702393fa62a786c91fd140ee02c86ab050940e63c48443206f23944738868a06b1b243658c22a067235c44350318c8217a42b9865e8dbf1b2462946dd8dbe199c36e502f8c82160c2f185ca9d530a8414c8ea8897719042b184d50a6112ce25d84b30b9540b637c8730a05740ac3a487471fb540ae7de87431f7d1e7e3cf879d0d051bde802822f099307f401444c3899216d426146f58dee1bd430e50298bda07b2813c5ed03dd409647b88a0a0471894105864d2043205480fc8f71165407626584ec9e7f3cfc15f8f5ea0373b3c15f8ed4913f19142e587b30c391f863f0889ea0330f340cd81eca02f190c24a84d50ac214c229ac6410ace125429a5015892a19042b385308e6b1be417847338e6a19c4399501383aa207c4818806a0231eac807c8271176242a806c1f707c1402e37e861c83e3402417783f10c39079e0f885b903cd40261f780c905dd401e00782eca00b070c0fd822ea0071ca408c50018676155c06d81369ff718fc0fa8ffa9fff07fc1144ffd86aa0e827fdc4131fe93fe631c85cf0c3e193a7fbc22903f6067a7fac1b904313fce310855509d93fc631c855f0bb6194a060c0bd018218727f7c67d0cd2013c13e4fed82ea0de27f5c24f04cd) (ReplayFast.packedGroup 6 0x23d447b89049193228447b8808918708642d687aa90f7407c47a4877838207aa423c3650811211607f8138907f22ec4134837a042083240ac8f7102920be45c88bb11d51fc62098ffb0f9f10fc3e6c81f0e3b240c43246e983821e0c1da46e1841a1b6e40f86bd9206204a35dc64120891a160fe822884cf00fc13346618c6a11d42ca45918bc2075227cc4db202913de05f904e8967021441b88ef0fc911c635e86bb0b9505e633c867d02f20dea1e9c04901f10f4647583ad9176203a1d5c81110550e9e0a080f281f7032430e40f781ee003c07d42e18d721be482f829483c71bcc175400180023aea0bbc0c70a52045403385ca81cf18c42cb4039818a0bb2004c2cd069d000617083a901ce0eb41d5836507b6000438e83eb08a23ac41d381e31d8a00247468319081100260048ea7049e3ab4461884710c6232c42288af0fe2210c46f8877105e20fc47786e708a2391c724803701660f4c0bb8267053a3b0c1c380391d263b041a6846500a212cc34e8121090e137c07243a785c2039c000845106ca0dce179840885c3039c0048ea705c23b141b982fd21050dce1708ec500123a9c34b80e707b6000412783731d1a00dc1c483eb08a23ac437380b305ca05dc421838711be3a4c4178267052e42141e8437380020c6400080091d4e0dcc01d8e93071a0e9a1b9c00106e60dfc1d3c45108110dce0048ea70d2e039c127826b210620ac477883f05c23b140048ea701ce0f6c12788c286d7418c41542e180020e240f142df915e21ea141cebf10550a0627c85090c39078e228831b081105de0048ea7049e09ac41588ef107e230c762831b19d1039e000838908a2100a015c4970051000e230858d08e1000675980091d4e000414c8ead052e0ea412e82a701cd0006759800100060f6c1d4825d00123a9c0158177051a0a5415d86b91d863b1c346908304ba0024753824f05ea1ba4170884311be20bc132826706fe00ec7f68e9282ef0ea412e801907120de2015c3db075209747238e490ce60dcc3ac836b052a0034037806d00d2172c748908300123a9c34b824f05ea02dc16f884311be20bc13283871d26078c0cf400380020ea412e80030ce60a5400c838906e9000e12e83a907120dda000cead1d6609740048ea7049e391c724817711de20ac1c486850e3a099c0158001000600fc01d80371d823a4c746846502ea067c0d381e303b6077c2c882810cd61d6c3ac80c10b9600a424b806b090e13dc30e83ed040a0dd41d3822c850305d412e80091d4e093c7f6837b073a0f6c1f582811d6220e483682de82ef3ab47598283071205da141c83f106e09740048ea7049e0e7414182810cc21ab4002805d1d8e3a4434282e31d621be406283eb05e11a1612e80091d4e0bcc18082f51d1a3ac405f83eb05d105de7568eb304ba0024753817706ea1b6c0048ea707b6093c841883f106e0b8416f8661000a0a120bbc83f1d6605dc342845508051a160048ea70d0a1b6e17a90828d0b0f6c0048ea7049e0b84841417780123a9c41f88371d5a3acc1278661050a001402e8e9102ee0f6c841824f05ea0b7a0bbc0091d4e05d47498177003e09741bb866b0ce61d641c3868505aa3262342c0091d4e0e1c3708e471c920bc475886e91d8e1cc429685cb0daa12cc2f28ec10b1a34c2141c0091d4e093c1ce83a91d5a0a6414143d3905600247538037049e1a1475683d304d6098c34982990f9a3b121e9c6851d5a2324439882b05ba00247538037019e391c724837f0f9e3b1419386e70d263fac14b829d1d763b0c2288383070e00e475c8e931d821a741e983d907560eb40f184b30b961acc36d498d8bca172a3e7c0091d4e1a5c7f582990f9b0c6c75946859056002475380370f9a3b0c3428eb90e3a3fac14b87ce91bb1a6c36b47cf8d6a096475d83a9051d1c7600486971d4d1a163e68ec30d6a20ac0048ea7006e093c38e826b04c61a1414b86d68f9b096441580091d4e00dc127868d1fd609ac14b82a71d663aec18d8ec50e6e3b1c35c828f07523ae438ec00907063a9a200c6ed0e2909ce10182010051002600482731d7500260048eba84e710041638ec304e641d475941f18f9a002a004c1f100120e4c674471b8d461c520f8c2731d66095c17981f10cd21a8c762830505f23a348308eb083e30bcc1398eb30ffe3a4c38d802b006a00f47468ec10e3a3b1417c81f11d611c76283871c83e3095c7238e49017e07c407c471b85e609cc75982570f9e3b14182871a8a0b1bec30e41f18a0a13dc0f886fb0c3a0fbc17447cf85e6095c3e7871b9d1a012c38d448b88ca141c245484b88c21a542c684728f9f0bcc3ff87cf1d251ffe12b804f073209f23e7c2f304e63acc17b8eb104ae1bcc3e7871b8e3609f23e7c2731d660bdc75882f30012095c007805320ca0bbc7608eb907b6118434a858d04aa1d5c0b7836310961f3c3ff8873031a0384239440184ae100417988dd0e3609da46ec40104e63acc3518ec5060a3a3438d86e2918f1ffc408c8ef10951f8e3f1881091831f6c46e484188ca122a3e8c06f0b951006200871b87263aea200c2731d66412c20046e384ae012c18f827488031c34760869508c2095c13b827b06160c7c190802b009e3ac47468ec51d26094c05986e709d216341718473107e23bc439435980d20a42073c28f0d6a)) (q (ReplayFast.packedGroup 6 0x95c13b427984ae09e213ac25704e90a4e12c8292852b096414a42e984b60ba232fc6410cbd0a4612c8290851f0964147428d84b20a322cdc5830b3516562c185948b33160c2cc44dd88d21372242c4650909121e23284868a63190c298449b88ce126a178c25b05e10bae12d82ea85df096c17742ed84b60bb2299c6430a6514be321852e8a6f190c29b47bf8c8a1efa1bdc25d06f50df612e837c86f309741bc437584ba0dd21bbc25d06ed3fb612e8fec845b191c11642278c8e089a114c647045108ae323822aa14f17a485350ed885a43b282ac25b20a940163239004a2cb06ec0f4422f8c8e08ba8b1c2170bfe14628b0c4d50a211b3e21986048b271b3c2c9515f8c8612542e5514183d607bc0c990d2a0c3191c83050a78c8218cc2b6865e9d8f18bc83e4e4783ea426a45cc8fd112f22ec44b48879c8e2242407c8a1094d202e31c8ec7117222d445d88e711d6202c8a0480d8c72429a2c9c5830102178440785ad0b52075440688d7110e12ac2358592a2bb041c0858028a283178404086cf2281456e0de8ffe8c9f18e43275159a0f2073a87dc1af21f5203e2c185e10d9e45643c485ab11d223ac46b88bb110e203c25581cf08d605f42ca51598bc2020436781d522af0f443c45155846a07aa8a9c6330ac6142a8a8c235200d453e1e0819b21c5453631f81af0431452e314818520f9230e12b88c2a29305f40e7514782fa423240fc40f208a168440f511b8c72446a442c8e711094516434843ea28722f483e881d90e220728a0d13103a944fe0de8231013e07a286fc63d0f2a437a480c78911c2240c31e89010f5544f631c841120be193a427c8df109d20be4178788a0cb1e5431e841b0ef61eaa2cfc1f7083a41942d0859f202142ee3ca841b217544ee06d8edaa123191c24a8569212144e63bc8788a26f03bc014458f8afe163a89ac0db041d44ce0c19107a20e111286ec63f21b9207e31f844310ca21a448188e7103e239410c91318b5a1e22897c81510cd44b61a48f62a257123c25650e78c5a439a894c75311ca239c4695127847e40c2892c3370885448e0c4820ca2430e1410647d9801622bc3ec50f7885e43da88fc62503ea429631f90a4a09f096c827511d835e074a88dd0bf117222ec4369119866e111288bc4d90c39059e06781669a2301ec0ea4a7794ee036c688511582fa08327fac63f083e3fd2889c5ed013e05b40b580bb01f2013402484c10b8e07a2888c8150ff1443e819880c8ffb21c43fe510d80d6046244cc9031131442e03d807f1631214602080f283af096c42841cf83ae16840e751098c0217cc106510783a6441684e8868a117160c84546618b061982881c86f0889440620a843ea1ff18e482f90bea1fb0cd453948d591ae235287bc36521ed431e2ea90c6a1f71e443ba90eea1f3061410650458c7e411287bc3c10dd1165e2c185968f9b103c0d7843f0f9a3a4a87acea710cd43ce3178183216241dc0e950f18f2a43be20e90118c7a4042761c63d1d8506560ce8195005143b632381c903fe08ba875c6c9095943a60fb90b08b8b171c2e283b4a1cf036c10543b389aa18721d8c3b10b920eca872c81b117623f2808d0110431438e0e090e18bce07aa803c647200d437e3ba84111d8543764138218a1b71b243828f7ea1b3149408d471d8e3a1102835c5e7211d1816306860520d5435e2179046a1ab027c81350d381260224014485787420f8442b886191ee218242ac90310a9434682488e09147240c45185aea1131df43c086828f9f104c3e79088a03f180480f50cf8d923dca866c73f0f1121be438886ea197242444ec8d71139432603e81d4a18f06140e9509b8c7e107c84d50c581b63b7a861c3cb03cd43063bc8ffca17f1764312864ea17b103421f50bb86aa40327ffc64708623ffa2cbc19b0b2d42e62ee90b78d921e22325c5d70ab2192a85ac5870c3942ce0608028a163060c10648c38d3e09da35ec1f50f1a107410686bd118542a632390a8a15f191c21390ad00be08b2856c647084e41bc34281fb0051426e3c6909b1fe942ae2eb855b0c9917062e085c92153108c7ff50a78c4a3b1a073c58301cd429676381af117a0864414c8711051428e31985710cbd21664738858a14318942ed8ec703a6427e45a909d91ce202a84dd00f203d41163e7821891eb23dc47a87a49d83105476090448e3b1c74480509990ca10f2839d073103d425e29287308f331e643cb8682a12b01240cf904d803e03e2413c827209a1102849c6450f3610c43df5091821e14c2847c5830c6a165a846c5830b2d422e23a8592a11306e474950878d361c52842c5830b25420e45d88b8a0fb07dc1065079841a41de40a88088dc307d40d786e1043141d60d78e92815f071c24b85ca815b02b400680aea0cb18f48325073920622c2461c63d118541be323842720d7072411450658c9e22c448188c3903e2404461506183fa041c113485d90e2217282fc43f20a722e4826c8bb10d9412e458904992062402823c3650769411631e877b082a1eaa80fc63d0ef6107c3d55007885a07247ff4ec78bb6193a761c7ab1d8324044818eb990ca10fa759c1f90f223ac631f81b906aa10641f0886111ee208410c4ead892a131a753c8f711e93a4e31f840f03f20862748c8b31ff1392625788a19142391e47b88829197) (ReplayFast.packedGroup 6 0x419292dc7651b2949660fb862f041d3b2e7658e8f025a3c1292bc55f0ca1495631285d924314836312920ca4a7189445490212419494605183c70382409a927c18303a543c63ba81af03ea43c2748d07903a106a640a8e90834706a400881a2a49b0614462524b8d6a0a52924cea71041491e00780a6a48b060c46247218fb21c823efc0db01a211bc005c8630015134e82884d280eb1f7c03a800aa4871c1427752418a4a15ea390c72111491c6e379871a906f061431481f5106e203291fd021101948f62aa855b1a3148ee234861ca473123c07f851ca46f187c326523580fa1b241e8516b883207e4458903f22d50ab6365833900f60ab2919c6fd05d9411e37e80cb05d91b4e2dc85b70842411a04dc04b04f90246048809b00511b4636886d30d0548c6376868288ef1b4c23b84bea45f13ec38c51e581fe479428d522d8bfe13ba09ac0ff026948ae07f821697631c145d8483590c620d2243c6a1090d04460fe8111044d489e36485dd0eea132c2478725244e145a7fac1f51fe948a62ee848f01fe1474913d21f11354786392878d209247843d680fd081608b2912c49b0b9545d60dc9174a447225c48552218f2221f290fc8910f111f763ee88eaa43b204c81f889923d747ac10b521ba41a4866810864ea42f02ec07952158f361efa909c1c103dd484624a852ea41f17f4277520d83ea0832905c8fd21061942904c4cb10f9481e0268484a40b17240f55203891e42c2900c4890d421442372c6e510f947fe839864ca3fb02740f351fb8e02144a8fcc09d03dd47de1b7875ca3eb16d42e381eca3031dec8c051f38d4a21028f8c5c903dd47be44e88b6a3db06f40f751eb8b5614628f4c53d2161479e20c81f922d547962ff8216a3c712542bc51e1a09222643c687250f5216a428e47178dda1c5a8efc06305a547762359084a3b706cc86351d9886608a28ebc89d12121eba724c46d0c4e39242c7519f80fa467a8eac04d090d474e28b90cb0f51474675482daa39f06bc07f81d1239b427447251cb891e03fc4728885095912a644284a8a39307243c184330769471e235817d0b2947162ef859b08d646868d084a8a387033c28951c18f0610cc3df51bf89de225440c517583f245d28dec05f014d46ee3c691b38eea46ca8dcc0a7236f00640cf51b58a4a1efa8d9c7250f5113b62ff84eca363012407951af8bfa1ea280fd03f2092407c7fa51ad8f1a46ae3ba87a887a346541e89138a35307fc11751a7803e067a8c8c90323214696020850ca2f307148bc51a3818a413a472c823113623928d0c5ab03a9467e36484af095a11ac2d581d102fa166a8cec7010e9d466e3ca91998eea1eaa295c6f50a5613728cbc4950a6146560d981d4a327011c24251919d52029a8c7c0bb01f1239e0e588e689f3042427c518d835e07d410b518b8c4a193c0fa88b1231340fc10b46db8db6085a8c3c8b30c99203e313846d101e163a8c2c5170e961f863f088d8910f129c44384eaa1d7123c8755183838600a28c0c78d0f5545fe11381ff086d45f6382874ea2f70334014517986ce05ea8bbc4d50a5d45d63ca8419202145ce3648fd6a2e317fc28c48a1914212a28b7c6f50e61458e3ec88a487570eac1b051418d3a121a898d09d1122178489890c6a1fb0f6c202507b851241ea85fd0bf08d6166a87dc0530d4a09f285fc88511221b2425385a90f1142c62658516a15f205445650ad86ca0ec2855d085211a067424350a180a2121a81dc4d50a61408e3928516a033125425f4ff782fa423a754c043008e1652481c1cb11ef01942e548f182fa1662477c04f0b31239e0e2802891cb18ec8b148df8bce450246bc1c9215923360e490ae8d7b18bc35e48c58c724282370c63f0dc11bde32386f6917f18e481148bb8c8e3fda457c1f921f522b631790b0915718e4855432b865643f2133c69904cd22a631c90be815f191c05741e384b6078a170c25b05c10d7e14f8ea884ab09541af48a7854640ea438c5e72031086e31f821a8ca718e4329436184aa0d821b1c25506c50a16128828485c7094c17142e584a60b92237c46108dd11ce230847284cb093c132426b849e09aa28cc63b0a31194631c86508f5718f43d5421f8c7e087a10bc63f042d087631f821c8f5b18f43d647a98c7a1ea23d8c63d0f61147e31d851e8a3b18ec28e45178c76145a28dc63b0a3509a6127826884c7093c131483d90e220f2301c8bb0c051f7645d87dc903722ec40d488991762222400c8df100121d64788874905b23c4416489591ae22523fdc8d70ff516be47385ae9123239c472487f91ee21fa446c8f7112121f6481888c90bf240c42f486390c621f2249c8af09251fa645787e890072334401466591de19920f8c8ef03e1199645f8664914b23143324603915a180a446c8a90c0521fe45586028b5f22942d747dd914e16ba269c88d09a5124e43f849280171f7400547d58faa002a877c79503f243ba8b6c6ab050f0944143464b8c72192a8b5c1b9043318fc10c464d8c7219328b4c01f06f5422e2f2863521151ebe31e87aea1471904851513f8bda44fa342c6470d09212e01e884a8073096c01c435984b20d6227bc25b09ed459e35c902c8e6b096c39a427d84ae09f213dc25704f5120e232848289131194244475d8b0e1d72804c25b201105ee2c4817a84ef))) (q (q (ReplayFast.packedGroup 6 0x8cc854498d8b0626329b5c5270e614da681f863f0f223a4c0fc85a710f94d9e30e852b818e14aa86bc78321ad4d960ff8226a6c308c40de81ef20c2434a90dc61f0b9e486a4e7d361139e1d944ec53638cea19b436b53618eda1d9c50b52238a7e488a8a9c46508d2454a9afc5e30c62421275ac4690cf6119c33a856b1d694d7623284690c6615c4285535b88ca119c33a866d0bd215cc25f84c101421b5a9acc56f268d4d5e23293558bce42127c4c0a326a53ad6397852e9d5f1cbc29b4ea38e4a26da1afcea31d6a0d7c7c482a51d5d4d4e23284670bda13129a8d2a1204d1eae20e87ab269f16b410c43f387e618729a6d34b1f660c0c7d6534b85ea0bf47df53498c8a161423393438f064d0a9a3c46508ce027c2f684c09f4b3bbc77e82f91dd53ad67518eb51f260a6c7d253458c3e4b8c91b53438382172a9a0c1c907710cfe136833f05b5042608484db0a6145f62ab917ca67f18c42ca533d81b2036c619533b801a067a99cc333266f1c1c3a752f18ca241cc10d50d18bc2434489c448b809a1a8424548a7936626d43414315817e0c52128c251114d397603180a49cb7012c9784e579cae397417a8e5a84f31a7c02582789cd3395c73483031cb94cd60a5811aa6671d5c1b148019002210a998c1f922994cbe34f82c92647011413c42bd857a4c8a995d32b04c54cb6042932b8fd220ca989c43b262534662748d18a653107420d8c6681c7038c13553278d6a0a4a992c75702de0d82991c6b52643018c149531f8dce0b8a98ec6b9051d357661e8d5d01fe2a2a98dc06305214c6603186b50521020e0918057010545d63bd9174a62f0efc1da40e38fde038a2cfc62f0f22167a356c0590d594c5635c8290a627191432087c880bb01741425311878207ba356c6ad0509327e2528c9e8e1f1c3c3414735818a1cd2987c1f50c4a082a986c5d90ca548de2e79236a6171ae41ac4263806e098a227d005089e089a84bc6ed0d72425a984c0371fd54c1e2f5823f21454c162f5824103d54c0e7cf83811f9938662a98e18a60314fc2a28e1c9c3315242ac8e18a5ff1bb438944bd897a1a740238488826b150409a52fd8bae150c32652fb82e6030c01452bf8bae4afa97cc5d70ca54bde5ae908b16bd354603492b49a8335048328d50a3af072421382370459408e39290230ef6475a82fc5e7012606640f44fd78c4a417c3274f859fb23eec3a28fd699a31b2c3648cd09ecf3e0c7b387451f010c36186804b01f13aae46a88b69d4b1b2c5d04cab8d9232aa751cea5054e0a841558ea29d4b3a94154829d1d553a967c28ea4a5eb1b2c64b52f3853a0992110c22101860452500c6c91401422600d801d21114bc6351827894ef29dc5d652ef8ffa22f2976c23304514bae092813123ff47fc10b52e9883230da973c0c123614b96404881504114b8e810820ea30f20548c346f98df20baa046c099011a00a27c2c2a31f094b862ec86cb105e193a91fd23f21d14b7e1608274a5bb007c0d352db818249bc0794f2f9e5e0e1c7cb52d9821e1cc296bc6a304ed084e02481a6841308242fa8212969f1e9c5a752d58ece2d6a969c6210c994b46215915ca59f18842a9864ca59b013405d80f4a597176c2ad807d0ca6427c8ca52c9809e166a626c77918994b1e02780530b294b1633a867b0e614b0e417864ca583004c0cf908ca56b0a543c086b90f7d49c684e92b49a13342438387051a0534266db87091a1117e693888b28a2f17e428b52bf8c46193295ec825113a208c31f92bca21f1784364807d03aa443c25752bd81fe123c2d785f90a314aee2f081d2a46b178491a52b58bc24ad2959c62b25654ae62fe8516a56f224485c52b5a28e074a959c7050bc618c435d8539099646ec482888d23ba13aa911c4cb0e4a13bc91187a8a563178c31892aca5574214955908ca55f18d42cd52ada11a42140ba92ab80a2067a954c57b0cc215e2953d005254e08bc37b8619093214c2953c5c7038e14c426d80288cc3179433052a58c1a08a2937c049009a16528aed27d22ba132693e822d0456071c2644095812a022c01448a5809649ba266c0bb0231124e2fc84cb099a228c452805b09254a8e0ff822aa54316e42e384c4a53f12640868530a4c3419442e9260a4fb07ec0e18228906b20d4237485b883206e493e81f910b620fc10f529d884608aa94dc1af24891f7e06b87dea53322cc40652978a4a15e294ac04101e94a4e29e92918996146a93fd27d24fe479a8c1c1c72305408e2a784cb091e408a85dd0bb10c22414832528f8ba617745b5528d8ef21dd45f447dd8fba1e22945c5e90ae6131a944c6c91b614a1e0fa914ca50b1c14941c7910f4949f60dc927ca503137430e527f907e216a93ec4192181180e30188fca0af1c14265918496ef123c5bb47efa0ae1fba93dc70b0f4949e63bc87751bd949de3b392758eca3702939d2731872107469c52738836107c61d51cf8142130a359c5d90d652dde03e91ce8d67174c2f08b768d631acc35885ca9c93153c7245271911a13ba937c6a3064609f221cc6470c8a10e2936c1b303a549ae6f38c8f083e390a934c46d0b1d499e3b68aa4a4cb1dd43bc8de8969f1dd43bc8b4ea4c71784448909d0f1216b40e94315862a075a42ec85d1219498620d90c0a4bf1db43b38b78a4bb16e411450d1a1a2) (ReplayFast.packedGroup 6 0x2cfc0c281f5035e4aec789880710120f6481f8815042e439c10580fd154a033c2b980a102c9139e273944d0a6a2f5c3f88d9124a232c49d48dc5085e1e0c90a87050d960cdc38f944fa75e1d329d4c775082e1c9e3c68ec28a6b1d9c273d44d1c7e370c60a81f50c5a1fc46f3925119c214d4721842f0f06485438f86cb066e1114433886b102a2354107874d09ce1d4229ac1f5142228543ba8417275210fc76187610ed606d40db886510ce1e4c8248535274220543d78e39041a1c9c080818722c551363b29446a89710eca24c6490f95511e3b68d34a88b103c21f4e899d121f72444c7050bba1b2444451298bba44a281cce291bce177436487792071209e20981b901fe209a444c88925094dbe364936e998f1b2c3648cc6a887104c0dc8826a86b123c3ee5277a86a49dc6e354418f0610bc90a543f8c8a07043c183c1131a12d4814543d8d42120aa1dc1c1078e07b2a16c0fd285950e60e080a3078e40a2a1bc3c723f949ee315927aa86b0dfc93b94338eda38fa81cc41320711bf619d86c9103d14d63ba9049274214d43d744dd8dfa1372a18c33b08894eb620793aca85f123c4435249a492479a278d41309e1222624784cb0a9e23cc47e88fb1132225c44488d50a3213bc895875301fa033c039942d8652058aa15cd470ece3492a14c6c925d92a0638287091501509e3b394258eca34c2a11c6670e614ff643484448057119c01552698ece4ff21e4c6270d9249a41e490250b52508647190b8a75f4ebc222541f8eea4ea2a0ec88523bb4774253541b86762b32a0ccf7b1ee20efc36e51cd80fa03fc24791cd0b2114d607e871f0a69505e2d1887ea82b15ac94f510fa21e504e235935ea82311ac27551298d9244a2a07c69b0da9252e19b86cb103d21360dc90448743132c4a543639122427442c92ed257616441d083a50eae05bc1b144b384a20164259436386c62134128540d887e4114a05c8670c0223d2045c08b005150263c087bea80f104c0d7843f280b1de42f0886510d2215484e83a1070a074a8e7c6c90a9e1d42086c569239d022e47382890116043424c8070a80705b429281628f0f19d433f87872729500633786770da94ffe33686750da91ac635886d4a7fb1d946e24eaf8cea119c33d84691d5d4fee337867704b2095c36a82d2961f0ee41d8877f06f528e6587807f147147ce02991f292031dd43ca841d12014fe61cb804f04f54fde05082d8a79f013c9e747a18cd219ac3d053f582ea0dea9f9cfbf1f3e0c0477e53f1a0d24d7a9f7c28d051e01b423844b7896e4d7a9f6c5e301cd4fae24b898ca7d3415430e53e786721b2c3a9536f8d96333a8a0d36f11f532ae3658caa896f12dc8a053e58e0a3f629f1c6a304f54f862db85b907694f1e2dc85b7076e4e2c9e353df80be02929eec7790eea32f29edc3b1077207141bd4fdf9f7e3f6c39f8fdea7b30ccc7df53b985a64ee416d53d7865a3f2a9eac1af24554f4e350859aa44318fc91053d19d66330a9e7c6a304f905ae086816aa79b1dd487753cb83aa12947b853c98c8612544c653c7851200a29e2c6a50135477e8ef82daa787018c05353c18eca1d9c6c845158b6e14528efd1df014d466e20e919aa77f199c14a53bd821e08aa8f1c4c523c6130a9ddc07d23894ee60318294a76f17840ea878900e61afc16c53b59d5207a29d9c33b15294ec619b833b14e14ebe46a886aa1df06bc87753ad8c564a1487a84409d5b17a42b38eac904f209c10e4a25866e0cec512481f83f2207a894d1290f114e8e9d18f5ca29b0cdc1988c969d73105c75c903f209245329d5c32f08894ea620b90450c023b0a9d3c1f9081e43727e4cf650cba3f22799cf330b1a3f929d2d20f0f493f667ec8f74a41f17cc907519986f60eea8a6c417233218048a6471d88221c749bd53a38cba3eea7ecc65d1fb14e8681f9049043618048cc539f8bc21e229cec1f92737103c9b953998996123c9c14da5a7321d9c3b28da4a733369c3b68e16a72f0efc13682d0a72b119c2c285caa7271884325539181d203b401451658bce064c8b2436986d205ee0dd817aa71f16c42df81eaa40b16dc902538d837e01c29c5c25d04b20eda9a9c09f26c64d4a9c4c4c709821a7442043e1920a21841f0494b8afe189c43f4947929625340144945928e25140144ea58d923a929c3c19b12c14c460e09310a44307e49105385838202741e381ee92c30f348fe495d92ba2584014408f837e023c0f451978ad2465a9c1c7750f2a1c948e9443d866210f29c0c7050d92153c265848f23094dfe2f485670cbd4df6116822b0b72183432f53018b6a197a927c56b0cbe16d42dc85310c32089a586c6cb0d922c32815c77925c13e168158f84a26b18ac9424eb183f23ac285bc62d226939260d9924e9a23178468845d18ba23922407c5d7216d0f462f083d08a57182429543c98ba2203a19fc3c9067d113e2a493008387070c22752f38d1a4bca976c5e1227146562f09194a5bf06f4976430d817e0c32947c04525bd47662f0928e8eb7031417446d3877a1b4a133c1c923b1093e12782668eb31d6433c86730e621d6c3df536d837a4db299fc5e3267d4dee3ca841123314de61a983e505ba0e3c1935377878a070498253758e4a4ae43d6521b8312486a9b9c82704354dc63258559116e4dbe46a8752a6db)) (q (ReplayFast.packedGroup 6 0x2a4227cc1f5035e411420587650f9a1fc403b870511b2354c3cd88db0ae640c466686090c1a14fc6bb921109f21ca46a18365280f0ff417683f691b7236c2b58ccd0a9e35aa666d4071ef9236e46d854f0a7e388246dcd430f06485438f874b0d9235aa46cc1af0c5e233c46888d911b640fc40a83ad1999480e29d9202999b21bc2c8807319994f960c588c706c14c062708b698eca2cb2508c7651695138627085e327ca1aec2f1862f03ea284451a8a25867611144338815283e209a508c5390ad615cc5b444e18bc64f9435d853909c2103c50887f103ea01dca1693010e0a2a8c3c98a2d10ce0efc5128444a85b2a8c517540787fa1c62508c6bb0a72178c2708a1127cb17843d1d41f223a41dc41344e18c5e07d431f9045087e169c4328867102a3a9c3c9820f0f461382508c1f50c5e1aec29c856b0ae601dc20793e516ae28445a953e58d7614e491c930187fa1c649f25239872a4fb2873c5d90df9209e0fa8826999b07d41078217088a033ca16407780ee2852279c6cb0d92333224dc0f102d901de24d8d35284e13cc3e680770936439c69686351a662c8c2f38bb7211a45de0be925289e713cc24d8d26a1cf126c8739424a22f18cc2b1930122ed439e35d8077093613cc8738d2d0ae2158c6938a851a5e07e419d80ff26e5439e2078d2689e713cc06a503991ce398e139911689e7126c2798d250fe22eda730c5630cbd38ce2b986ba89e738cc3cd849b0c8a01dc2178d2d1eda10eca1386331cc61aec2f180e726be15c402884f309fa13ec30e8201033e0f1c20483ef069e1c341934e3381aa104c24d8d2508161e0c90a871f093601dca138d2d0d76178c318908b0a7215c42b18d2b13922a14697889b24712b6e23f935e895312a445a48278c5e083237ec6230c9d126e06a80770ece126c41390a70c662b6c2f593070cbe158c7198e6128d21bf43b68e089cc31d9c24d8077104e429c56d93070c6617ac32f85631c6614e44e48869288a50c455e4e339bf6506c5668e2501fe4e7256dcadb0eda497c3e68e0895b7429c56d86330d76178c29c8571139221a4a228abd28ce2d6a56dcdfb0f9a2db2413ce01104e07e4207927f288a1db46f0904510d238cc3c181c10b5a224435d935f205e42e42588e1e904f38043e68b7089371d9ca0385eb21ce429c98386330cbe14e42b1849b1cc2209c36490390bba18fc56d8ab115b215fc3bc81b9286940e619d876d207139862178783242a1c7ca3286c90eda2b6c71c833b091e03fc3f0449b8936209c4e488691cc2102c9d984429cc31b24730833b08864ec62098d469cc3177431f8ab115b21de420981b9091e39843ee4827a8362b3471288271bb9126e2c18645085e1e0c0e092150b961c7c3e986b7093601bc1dc83c72762510c36489c928b5510e36e8acd1c4a334c07f86cb1e11439ea03876700ee51842f585830d7618c429c90e70ae6159c56a8e31067603fca3194431bc1518e322842f0f06070492892150b96336438f848d0d961f863a887e10a39439e29c85831c3e1b244e488d328c637848738c0aa8c714e421787830a4248542bb871f270a1d4419b8cd8a80f1d9ca3194070eda35faa34c76d15b551963b68e28a80f18cc85386bb0a7215c42b1946528d2501c51e8b6d28be2dd2a34cddd15622d34a33c1af221d519635d85390bc610bc3c192150e3e35bc36489c911a64ecc3a854638ece01dc6ba54618eda38caa2fc0ff0bba1de420981b9257a08728e6c1af2399440e88188eca8bb1cc490a545b91a61d4299bc331266d51664e493fd86764ff2290c6450f06070490a85210b95515e35d8539146a429c2b18a33142228da5b4cb6914222dba270c62b10fa13843d2544b881e355a907c70b01ba483c93d4077a89601dc5db4793911a3a9ca09945280ef1e4c03b80d503ea18ac35d85e30a72039c9af817d08d6083440c881d112a23fca2ac70528a718ac3d285fd09d5507646a88fa9423123c36485dd0c62178ca0e8a10a8a311f4014521d81fe132c90e820ea89b0cec543544b8ece1e4aa0fc17d01cd2e6e5cd8335148d4ea60fa81af0bc243ca3c9d44b0f2546fe27484a6a1cf3fec4e488228f27360c3c98bc8954718b43544a1588761f123c9c0770d761e4c31681f50a7218c42f18d6f1392284640b89cda28e08324e4c6c90bba2244a0e85a921711e4e3189031152a18b40fa86a981b6083c313c81510ce50c20b2c17d03d101de03b80df8876100a03bd44b00ed035621d87ca80ef51340b286270c561dac0fa87f10f2636b44e489cd1b224ea46e2842f0f0648542a787050d921c7c3a586a911a2236446988db1546205475383ad112221bc106820f0f4a05f406f80d50ebe1d8c3c78a11286e2cf40d7817f273e16443bb807722c5284688c8cb08f271d9c313476b8ece2f5a313d44d02ca38fc7148a151422370c60a86270bd617740fa87f11bce061c721842f0f06485438f86a915b64e146708337275e473a354c62d01b60cec10791cf11aa20620c3c62d03ea1dd420b941f087e3b0c3b0876b036a06dc432886710d21e4c824881511221ebc106820f0f121aa40c380d522c5139e3b68bd882cb05942738d309b8f036c8df90b689cf139c0b287670c4f2de46e18c15035e060c0fa85358c5a082e83c92ba82cb139c0d187650c4e10ec3b68bd91b8e) (ReplayFast.packedGroup 6 0x4c1c3e5547182fa3b1aa37c8b328db205490640e78eca039aa35c26d21ad039e03b80e71abd519e34e86d6a85f1e0c21792150776459c1fb4219a06644aa073c7cb043201dca178b5f0bc61d9c073819b1b4150be03b82190f961aec29c85730ad618ac2f1876701ce4d7c23594670336367ca178da2a8cf18ac5ae8b61285f1c142ee86c9099650baa2dc17d286d20be3658779105d50b63509084a83f0864a1651478092068210cc0771ac601dca2d82190eca428c2f18d5e9ab3503c34d867084331d9410c48d387fa33ba10cd41f28b601dc8a38d5f283e516c03b87c50d7615cc29c86310bc607d42f081af28ce356436489c91046234c10c874b08161c7c90a87730f1223ac1d681d328d305f49f654678e0a356a8a3cd5f0bc2178c3188d4b228e51967639463a0ee4472a30c5452255517e35087148fbb17843bc87dca8af18bca2b545b80ee51246b054578e162ab4a21d0e50f4940ee2b2903aa86b01dc6b1542d80ee2ca2a0fc0771779506e07e8168a14b106485246718ce21c526fac5590a9237d29cec6f320114c4e47e908321cd4bce3808fa505fe0c147d650138902143210bc1af2026085a852c6232149480638c8f74a21f23543a643c98a9e0f22866c05f00513dde3648af09bbf1c7c88b4845888244bc107481f81b63b5a21ac1af03722d321b4c03104d10a0e60a8c0708da302a12ac20106d101de1b38a150506211403b910f04aa0f3420783db0876085421a8f6c84ab3ddc141884503f2095440f8ddf0d9632ea7bbd10f108a103c0fc807724020f347b687bd1eee10fc82288690b4216b444890cca4030a0c422840f03f2095482281b9066e32ea5f9d2010a190a0e1ce8845081e07e406a807706fe10ec88785eb0782070443b931102fa2fcc40f93a708863d740db8867102a4c4c14b809d056e0b041a68f4b1e7a0bcc979828322d94c4e21d834f260e43542798ea5250b18b41064bf3881e07e412a8bf324a20274a0d843f208a21a42d692b6a21f211412a87cd1661435e04e834103de0b6c16881bf2495289604c8889832e079a422c845111228926fec4fd240d289612a8a249bbf104c0dc90dc944b1fc46a3488984aa22245128d8697e70cdc65148899112211406a807703ea095459881af17e62b44222886710d2205484e8aad218e35d46bf90a70c661aec2f18d6f0a7227225f9c33115a30ff467d4ab98ae21aea556c62d01c2083a512c07721ee222246ccd7b01fe2a52444c2551aad211612a8bc8900b05bc402482788fe166a12ac25501a90ede0be926284ab0d9c3b2807704aa0edc41388450f9e2da45f24845876e443c86b8bf2904f453c5e243b7a21e095403b83b70eca17ac319865f0ac614e498387f103ea209c422819b211d21165568dd1144a378a413d14f262221dc039817d104e206440a87fb10ce511455c8e03067621121dbc7650fe207d412a8077076e22245b48ddf199a2ab2444c62f0fe2222435d8dd111b2377a444c5730ad62da46e88ddf1bb622246f143b784aa17ac03b843b229e0f0443b817d104e205440e886711fe2b4432f86070f8a0edc0fa92851ae10ede98993110f06240c43b81c107824e141c883b708e20a42568c1f51bfa15cc5684dfd83ea4e74568d2851bfa2b44207941986761102942c62f250a333455c539d8bd64e1436e936f1ee5443e3b2910e9cc7398c01451cd8e0e3b7a43bc3c110ed443e86b8bc521ae443a896c413037218ac382940ca21f095403b87f11b0243dc6a150d784aa01dc5b4c19b0c6217ac8464805900a214a508cae504da2b8a1b3c7a71429095612a843b06ce1f1229dc76517e50d9e1b3853b118f1d945e247e1877e435a1b3c53b214e01dc98982150fe21f8446387cd0eca37446fb86c906ce2ae42ae91cd2832158c7014367a14e37dc2b883672832151470148c78a762da21b3d0a30b7216dc2da85b10ae218cc26a91170e56505408487bd0f6a18741028367118e0ed23f0c53b00ee1f845084af5a20a11123f0c7e103ea06bc3b2862f15220cec222886510ce21a481f8815213a085c10781230b211f863b287f1214e428c6a185b921ae0efc1fe86dd08764dbc3f04a118fe214ec31990a700ee2bd48878a110cbd443e3f890a70a722c943c1842f242a1c7c514833b088a21ac46a875126721b241fe8b18961b03641074af58fe214ec85380772146284650885b90876435c1df86dd07fa2c343f0d14d225914ee29d87e10d76429c2b881af0a72443a3f0c53b0f4717842f187a28a771aec2b185710a72429c29d87e115ea288457680ff06764e723f0caf515e2288407f848f06761b24a2f87e115d64e6e38f9440944b0cec07f939a8a7707d435d862f09be15c4a2b85e31449095612a8a1489c30cc4222425584aa13845e044f9980a14ec607425589f2138412a93ad8f9a2eea12ac4e109f2095438281af0c5650342098bb884ab1f343828254918f0eec1df829084ab01dc1b2839d07fa0dfc38c8f6b1eea0e4c1ca8f451e3200ec0b782550eca231c0c653a5a4de03d2980d41309d5443e523910f177d015623e8ea924de4b1c02a44f995ce138627084f90eca35c2666c7050c5e036c2ab820f11b7206440e889511fe4e9246cc62f03ea103c9d69285065223cc47e903f1036086c10780fd019e05a227cc4e1260207d43b284f91546)))) (q (q (q (ReplayFast.packedGroup 6 0x53840d581c102fa066c1fd92f129ee53ec42d94fd97ea1d9c5e6485b90b62edaa7dd4f928df1764a3754f99aaa34cc7598d82a9ef35145dc94e38bb2462a978cc4925df1d9c61b520583ea4bc2861c23d013e430a2fcc7050bf219424ebc23920612746a6f92ef026d271ea718f3c922f34d43d394f7176e245c22a85d90c5e08cc902817d0c9e270e8108ec692871d945eb4917a9f208cc0de842b0452186c3df86150c1a1a1493e87c10c8e179c9da85cb0a5a1f4c35b802b0cfa27444a189d7138e4b642ec85492116245c40589c2a9f3509469a54f79a661f0469b54f583de07ac02f804325f553ce022827b8d3e09eaa67d1fd013a1ffc16854cd8b12160c0d354518a1a144c84b87bf0f85235e119906f03fa07ec0de8427045a4db41e28b0f00d2096446b9413005248140f383b501320dec3398358a82719fc00a837b034e48141da48d7837a08cc213822d20de07ec9b683c5161e01a412c860d276a4d5c46b53b58bce06649da5179a1961472880c0ef02d9087e0fc81b90832087a405c62b01b6461c92c47c780ae00b409180848d171a2c128846f10ea20e22d0c19527d90cae2d085ab0959041e67581b319de17843f88c2d0656427495d91db1c9205f467b8ce9020e4fb467c432b99d633bc3f88c2d03fe21a445a843f088a4404454840b065233f467c879b1aa21f1c1958337192d1f1e0be818527da33da195cceb03664aec3f188ed25da1afc19594cd19d10cae19593ed28250cae1cc839505a5041e3e381ff19de203445e886f116a42744488625130a260464b880b19e21794222832b299e33ac8768107021606548bc94510b31533e97682ab23291f1e677880d117a21bc2228329087e102c0ff88b5213a22443e38ceb082a06cc3bc92ed232a33f435f80730f3635449db839305a9354695a8d51038e08ba3e3c64903921f843e345978bce165a02ac5e500a94dee67c8ceb299e30b2825d30d20964deaa78d0f7048953be40a94eaa9db204ca75d4691d8d14ce297853309320452a74d04f002e0a42a73c0b101c953967c88f9d05423e1a790c3851e41538e7ae82a71ee5489623892248df71bec17554e1837a08cc8134543913240fc2a150198ac24062a6fc6210aaa1942a6ec63b0c424822a6dc173033d45fe11a81bd22fe536209cc55b027147de21d80e6a35f1e0c3df451b8a3a146c2d491ae8a3f043c8fb82390c12183429885c7044d08761e290d48437087410d85ab0b5a17fc300851f21961ec2a6cc1bd046a08b2343c02d0d0e13a4251846ea9af115c7ae54d5882606e40fa90dca827530c67b4cf599f633cc31587050eca33dc35d85390ad615cc67a8cf1091e132c2ee86c92826221aa69c43b19e629cc38c834d0e0a0cec7b25233a00e43b432385830c3a031c91983f706ca116420454d18de600e2a67d4cd19f633a483983f919d953363b38cfaa99708f49c25073a3ce41cc87354c98f825306a608cfca98f189432754c5a97e1d9c674819b27da1f2aa60ccfb0eea530c67b86bb2982429c2b18cf119ea1b248dd921f120d530667d94c319ee5304679870517521c6467994bd14e5530e3b28cfaa9831aec55c856b19e64acc67a54bf8eca33daa5ec0f721893c2e3928f0aa977061437054b983f2103c10d53a1882e4e82a5bc899207e4792a5ac8b31d4e52ce3119492a49f11541ea51f78472493a295c6190a5505ee100817a8bef1dfc8fb408f8bda023a0e1c1fb0385124e2fb8492a453151c914521f8bba487a913c53f244d4b6e2c192daa583009496052bd8a8e4af2a2fd45f0a191bfe26b86fea94b188ca4a47ab83f2412481f87950f5542d632290b4a69f06e4a5247afa07e41243d687af0c024d3a760c78d1d8129be537807d199d52c634f94af809e09f2a56c82704f952ae23484650a2552a63c687a4a6eb1ebc2d49374a94f0d0416d54a58ef64042a51c01d0046119c08a8530a2e3226481f80ff043a086c2d59170a0a7414c3295029879a40a2a50c3bf05b5110e2098442a477161491d53a7835e4e9aa4fc55f0ca55276364874aa937144c28784d50af505ee1b6817aa93313542995497835e4aeaa4ac87b0f494f069e08de70eda365243cc80310f150d62079434a9271e4419ac7070f490cbe1978335192d40a605190288767190c1d951eb913240fc30085fd23d516562408594a17f1d9c69343b78bb21b24a3e8559116a0edc85f51e581fe47928b5d16b15615246039833ea91f1d7c3b19162a33b1c7c8ce51e5a3ca16ac28e47538e0e0ccc3a9548d89aa158490850b589aa1cac85a413980fa04e285ac6830f3e42d297ec4cb0a8703fc8f544a98a8612a497e546f8c4a51bc326548b9ef61444357940ea61f1b249b852198c4a48649874a25879a2892859c5bf037e42ca807d00f043d4e262e3938900a213028f8c5b723e152263659138a8e7033ca395487818203e2a42d08d0b36179483454838902166aa40c073095951fe1838f64a5f3156497c547d8ab2194a97cc8b125f151ee0be907ca3d3123c97c88b1113247a2a3cc40f08262f7212ac19104a951ae1e6946a823f058c0b68569023d05960d58164a8ef06e4209821ca8eb097412c83baa8e7058c0b680fd0a721462a1ac4131a713aae75587508d5b0a7c356541f8d960cdc3a8449b8ade126a6a6c7cd1a99039ea1a80e7283e) (ReplayFast.packedGroup 6 0x8ec11c8cef14e6041c67e8775065e060c19d9133088a06c40d6886510ce21a4824881524c6442410486c10d8a1ea406880d70ec21c82083ccf51d7230b411d8cef047229cc5d4865719f60cec22288670eca33dca778ced03fe1e6c2189233020d0cbe6748cf51d7230b411d8cef047229cc3ba90df065e33ac0d9841506c621a4a0c432f9d7230b467a823b19de2ea486f8ced03fe08e4539865b0cae19740e68985130210b467d876519ee48cc19783bf215a0a2c144879f211a421456d819d08f633cc07b8cf1014e036c03e85511d190cbe64b832f00f61114434909d22924fb275cccf521e633f475c845919dd43ce5d481f5035e08542f08cf50cae19740e68641130a26043e08cef048a33ec3e687f10eca43cc6768ceb19ee33a4a20842f0b064bf4222914d0fc20efc2e381cb215a0a2c2d08203021245ba97ec62f03ea219c969c81528d2083267accf5214e33c431992d3162a1b2467d94c10f8233bc3b28cf70d762ae42f1853914e60d3403e833b0b263a6c9d18f63059e325a67accfb19ea534ca648ceea5a75324a628cfaa58717ac11f9384a53b043c8eb52438586230a891c629224548b62a594b68a5b14b408d52198462456a8eac223266945e615d9326927b0afc49e513d862e4a3a86bc693060e4c22864c23b2539420e39291792375414e31780db295223f440d8897245a083a811c899209242c42d487a89cc318cc730500d8c5e0cd2465c8cb226921ee43d92d29b271e5420d835507c241926bcc791201931960be83530735310e2b19498984b4d9c3df4b9f846a17ac5cf94d88a4708d42f581c90c821e0c21982670d9e536434286150cbe172c291910c92fb1f844be4c0980de0a425cfd4f504512dae2ec913c95931dd47614a6f8bb6414c21f47af882e1ebc84c4a39a10622a2254c5d7091e12a24efc53d25a65374458497da35e1e0c98583ba92e34f4c2cd908d0a0e17948ea496d8d6a0d62040c96d14de020403d8ac892db28e45b549578d3a1222271c4e3094211ba49ec317072609da172c6e705c9230635a86d6917f11741a74879802e003c054485b802e003c052418b82de062a420c75706c11dc62ef90c88bf3107c81144cd80be133228fc1bd03de4d840a481fb044d126e44c903f03ea4bf2223c56b0a3d087e0b7858d0eae062c4608770823f062c43c847281d3006400f8118811f11541a1823d013e409c0dd80e9037e087c9a9939129c2079c047811f001e0ffc0d3421f847a027c0f39027038206ec04785ed28d6126c86b40ed811e08f404f85ed043e1154a65902703ce06ec22380ed28d6069a223c21f047a027c1a1808f088d126e13781a6888f115481381bf037653840f385ed299651ac08f800f034d087e11e809f0686126c04780e926a6111c0df81bb272217e40e081bd0356087a2fcc61f0c421894604421f8bb20d0c0b685390c9a22d4448821f0bf219de6339489185117e60b685390bb2193445a88910bf252243b28c648bf31d94612421f8bb20d0c0b180fd29c622d444885f90686058c07e821f0eca2f9210fc8b5112222c481f821f29120fec5cf45f9974e52245f34447847a115486a416b8c4220ba074c08f047a027c1a1849b0bda19bc33b8013004a0d7c42080e9079605ac0d381e882d7027c36b92a081d3027c36b9350811f027c1a1808f06be08f471980e902d50d7e12b8259079e0b420b5c25704b219dc33789790dae0d7a074c08f04ae096433b866f013e0d0c074816b29c103a6047825704b219dc337823d013e0d0c074816b87960f3c36b835f12e21d9c4be40e984ae096433b866f0bda409c0f382d10b8e05f436b84c706be14e44ab946f1279023e11e8e33013e17b40479353270e0f3ca6594e107f603a44f689df1436274c759896c81d30fec4cc8997136a41cc4ac408f813e08f41a19165088e4e440df90d5078a0f3c047819b02fa033c719849b01d217e442d8bc7047a0d0c04f849b22ca111c0679391011e05f40cd81bf21aa0f3c1e280e90bf2216c719816b0c5a18bc71a416b847a027c22380cf22ca4e44047817d01d207d41088819112a08f404f8343093638cc22380cf22ca4e44047817d033606fc86a83c50bf20f3c074885b1b0608f41a1809f0936459422380cf2722023c0be819b037e43541e783c502d603a42fc885b1c6635cc6bc84cb2485216e2ec885b03ea22fa42dd501177120be2ec92c28bf303a404f823d06864594223939102d6023c0cd81bf21aa0f140be80cf1c66126c2fc85d924322f0c29e8bc08bf3360c2fc87671b2517e61fd94f881d3027c11e834322ca111c9c8816b0bda023c0cd80ed01d200ac0df90d5079e0f140678e330b06126c42d85f9188e310c29e8c408bf3027c2fc816b8ad205aa2fcc5f918b61d9c64945f98bf218843128623181517e62fc8c550ece32222fcc82f0bf2132c3b38c56905f1764633882f1851216e323810b27de4e32223c23d013e0d0c24d816302da14e42b9885b29ee111c8ae85ed07960f3c1e280fd25e253eca7f95032a0f360ca82c7671a65540e8ff95018bb254046058ba7105f20bc96955018bb2188c3268767116a2e744489488a9ff35148ff8bb8a9f706ac0dc81e902fa3514a378bb8a9ef17b423e81990b3147fe0fa85d90c4a47fa42dc09f047a0d0c0b685730a72058c07e902703ce)) (q (ReplayFast.packedGroup 6 0x54e2f29085211a11f445d41418476401a08fc23704cd030e31494ba80a718b48a6403d844a030c299811a8017002c02993a28017014c0058f6f00a600f417c8f5d05e60bfc0a08f71023e3b5a0a0c2f320b20b0c3a18f72823f05640a04053801600f417f82f9271a0bcc029811f1db2406c82c411f8726026c37186a51e7d014e0298f3b023e3b3a0a0c4fd01ed047e1438451069902de75f825080a702dc1c9811f1ebe4f1476a400b807a0bfc17c938d05e6002c02980b70726047c76a946b1ec5047e1c982bf24861b8c76e40b79e763d0c228834880a74e8c00580531ee500ce2c686910065014e01e82ff05f23b5c179827905863d72019c16f043e1c2c08f400b807a0bfc17c938d05e6002c251849f00a600cc1c980b70dc609d40228e8a816f0afc1628e9a80673cec7678e9508a200cc1a34053a71a00f4029800b093e128c17f8ecf05e60be479d8033074d014e00584a3093a00f417f82f905e63a747ae8ed7058201149f7403382a6056474f400b807a0bfc17c938d04fa002c79d8ed50dc60e4c7ae400b84fa00f415182ff05e6002c0198275227a09dc0068e8b0cce0a440298ed080670e4c76b400b8d22118412986e307320e3c1c982b702a605040ac8f07016e3a747b88f131ed200cc02b800a856f0bcc9e9400b89c605bc00542a3807a4e3417f8ecf05460a1e0ac828685470bcc9e9827d807a4e3413e803305460adc74a82cb27450ade15182bf05823a72151c2f91e763a6c1628f5c84fb00f417c938d04fa1aac343827d0d560adc9c6827d0d563cdc15a93a2850f1d0c7a0427d807a0be49c6828704fa1a1c143827d056e4e34143803d05fe0bcc7678f0302820e9a143c297050e00f417c938d20821a44179870908de218c3f582a30d0f3cec7a482b11eb90a8e14b82a300ae021409083a788ae0d3215bc2bf055e3d2a151c2a31d2e0abc74a42a3856e0b0479b42878d2221d441c427d80a600f417f82f9271a0bcc13e828705823b3c781804102a6485a143c2f31e763b547828045286909f61798e951d363a2c747804b074d014e25180330e121a2a01ecf5300a63d54343938d1e720bcc01e82bf288e3d3a01ec3930d22127413a86e304ee0034008804f008a3b4c333866b0d3e3c4474c84e91eb2163400188731d7e2044143803d05463d1c149839d07524c947a8403d995a422c6584003807a000a029cf53271a3ce402982f30d4a0e4c13e4687a71a3ce4a378687057e3d4a343d46f271a3ce417986871eb250149214687a71a3ce417986872813013c1cc82748d0f509c74c938d1e720bcc82c8f5509463c44a398ed309d21a1c4398ebf28120044a0282770cd616347a99499050f0e147a88379073a0ea47a380590d560a8c14354999b5a36a431a92c8a8e7012ca04546fa71a3ce438082f3264e4b8c0259409271a3ce47a794471ea551ae34f809aa88f0b1c3a28f58a84f4e3479c9427058a3d4aa1ac13d242d509e1798045281309d4a02c3931ea54fbe0a993ee868f0b2c1a353ef90f203ca9c6c25f271a4e8a9e9c45706a14e3618182fd1e9e1144179938d06930b341a4538d8e024e3418182fd1e9e11441838ed305e61d0c7ab815906994cce0b79332874f02ec1d353a39e7a0bf47a9487590ea1c24237538d9eb20bf47bf4487808e121a9b2c3ed02f128d651a80dd01c2288251aca3501b22bca9b0c0dd15212926524876714a94d0e9a18ed305ea3b3a9a1c30105ee3ce299ad33505e61c6299ac2f3264e03dc9715327a64e0c1417f8f4ea64f3d6c17b8f64a5c73b5476f82f91da50d8e3bc92e306c54c7611f80e6a5fb21a4442909d06570cac3b852e383665012966d0590b3149c611c9006921b06cc938489da9de219a414c62503ee209606c92e30ca1146e414890d104a227407f87250a3501e6034811880eb01e403a52c980a64b2293dc75906f54706133861b2381499e126824b037a46a2919d1830b9547161e287830771407624784cb28e64072612c345013a058a45cc48f0a8e14722c7c1850b1d20667ff84310f361724612822a89e322e43d2449b9032207444a88ff0f4a17f42784473955a180493d4131830604c41048817102a427443381cf02661112098c131025e111488281ce826b036c24d87f7026907c606881f110e611ca02ac17d00a945268a491c4a43b06f41189364a2df02640f6514d83ea036c2a0921ca2671864306856f08f203bc28650f389fa4b325cfc1bd173d437e12e8259076135a62a7853f1ad142ce0fa80ff042d0a3e147931d281142b634d8712a04f0f34051902699fb15e4845857a817b02f407a40218036008408c4ceb99fa33aa7c5c25d04b60fda761c58706f513ae2758737094d3ae603b8a5a99d733ac62e4e8d818e046267ec7670eda323a67cced502463a6a67ad4351872103461d4ceb8eca31624c1c645268525fe3c185ca91ef06fc47b47278e4e3cea071c3070d26038a3b0c2ff1f1519c633386708e4f3d3c17d8ed4865f0cbc54843698d2e0da2390d427288e35fa2a8cd4b187a106469d43dd87ba0e7c69c41bb837642ca197c76524cd041e67c8107162a0cbc67e8cf5175208d4616824119de08fc3f88ceb080a53c4204442d882e07d43c68ec30b5a4112197ccf5048233bc11a8c2d082e1dd43938cfa820f33e467a898312fe17845d48eb9185a) (ReplayFast.packedGroup 6 0x524c4c689310f4a2494487870101e252aa076c9470c4a268c0b585d90a92193445988150af2247473286250bb2152432688b308ca03b44a28f1a81db18942ec85490c9a22cc40a81f71416285c2758aad140603b4494491da3a64d6431285d90a92193445a888511663a9c40a81f7041a247478ad4931e2924765018a17091e1b242c684a68af3251c31289a302d617642a4864d116620540fb8649123a15e48e9820d02fa47e44148f159e2a24a248ec6250bb219344598ea7102a07dc48e91d31e6b19b4232867b041e033c28787151e2b0ffc4e7491d83ee3c549ab891d216e282c78dc765140d247648f913512393c5632486371ccb179c31281f708ca3936478820c96d717b42328467097e1304051936293bf1e548d9498d901a25344594947935e00540138023003a26344ef92b9128d277e4c689df2572285a4efc9a3131a277c3e0816a93bf1e440fb846526be277a537c81b1d8d277e317863b143246ec7698905140e18cc4a649b9934619ec33a872d143e1c9478d865d1e6926363b2867b0cfe19d433688a692bb1d9450749558a1614344a7c0f10e292536317846508d22054753820f1e8e1e924a4c17d030a198450b49459d4e205431281f70f2249644ef87a509d2116473249318c4a176432688b31d4e205423284690f22202c92c89310f4a033c31a91fa925333ec3b28992924310ac96f4135929a2a444ff807d0269187e0c28f14864b28643b28a1e82d748f44ce89a3002a1614013846700460074192861f125215240b58945129224842f68983209625524a4c015004e268c4ce923d064a187c4948023003a15240b589450bb2119c329904b1162255481f86450f0641d449d81c9131a2dac4a3416b881a05ac537892082d71de423284670bda027c9ac84c512921afc0b54929802a009c011801d03ee22a431288b1116622f481f881510de083485e817d246e1db48a5894f125226e49a9913f205225740d58e92929f18940fb88a911662054106817d124e17b404f943b26a5187e91e832526b626ba192d23d133a268c30f894f064a189e3b2891e864b0c943b28a1a864b17a45b581f70c52005433d80230cda0cec192862723d24c9406d8e4d108a10344f153258eca282a8f4c33b0e3a005433d80230cda47a472687c5269224c2313c62722954c0e2068844929f187c981894d2572253a981c61f247a268c00a867b004619b49818a91141e0c945038e4d142d0c96232801508d2008c319856d0a1a142c19280f29c9b18bc0fb84df01b61c1430180f50e263932981c7cb257311949af491190ce42f230fd23d0c3e244491bc625115222cc40a907d02fa26ac23285e50b3124462ec894d1222527c4598ea712a644d484589488c3f267491e861f16d71d944a9461f8c3e22a45b58765116620548a588a9117a21bc85e89e323d316142338a1f126e17b44c144eb8a9248dc45a88851166223430f85d7091e132c23684eb23d148f691e87caa4870d04202523d88ca48f49af9243257224cc3b28936a5734ae43649224a573484c50b914b249744c440b524392a61d944a647dd83661f7291ed10b242d180e3c8863b0996180a912ca030eca27fa90bc9b524271d944d551f988ca247c3b292af1521474e31a9356a397161423385e71305470e11c8ab8a37304641174f2f926e01f45014f219e5e0e0c79047ed8f2218bc92c8ec70f4a00d405980e50fda4c7a3d6c7950e4a1eb28d5c5e1217a4414936514d83ea41e488e4249849201da89ec64703fe48ea889c015004e4ddc1fc81a6a21718c49ab4f398bce3ce2164c2c929e5438632381c927293bae7728eeb05fa3bf284cd26f242d41dea318208917706bc45d505387f61c6256bc0e101b22b5a826c6890946000a822c55f1051134e247849109a541061ff8106a03742dc6b8500b8d920f42745c1251d153ff60cd90e09f47060c7894f738c921f0a7b7d3031e613d667ac8c969ebf19e41bc4f5999f6041c311902a8eb31d641bc4f5585a2492c16d485d88361dec42e906486c70d8c4344f118676105478890989ea31de419d90b9206e110a015c4c7098611e40154f4f92063aa405248eb891e151439292b923550eb603e86c90aba42e447488eb20660eb41954f499392226a423d0ed03fe51043cd884690bb21740d98ffc9e8f1c048e146878d0e537a79fc0db29be40841044f398336166279bc3c524253c0e2a58f029e23412444c87250a964dd2782c1f52089211e8d1884707ed04d62a081349e07105c10d4ed38f1a1dd429f84cb23761c9476991d29dbb38cc76e46038c0644d276ed0a70bd615cc889809f08ba07bc9c481e69db34e0c769d4171209086e392851b01fe086a768c7050aae414a74cc049209a0682450c6290bbe22842c74e9781b63be2028c0512326079a747c54723951c5e37694230e2d29f68e891de9177177c43ac07d2395218e3248106907318a487c47eb8fa24892348c12129791a2e91e8a7d0a9a29ea343d021216d0a1e7fa8287104114ce80583f684f306e413c41d1a0ee0742271c6730f0a0dec1da446f808646e21d3d14b20ee431a1aac34527ed0d1e11e91f8858751c484642c188520ee215bc7051fa50a8e7d482a71f450a1e40a90b6834b010c0d2405180a2121213ec5db1c9109e61aa81f910ad08960118027040a48ea10fd10b1d41))) (q (q (ReplayFast.packedGroup 6 0x26844a080150046244c07a855701b63bfa4fac0ed0aca1c144d049f38a72178407687051342158431a919f133d27a623284690e0a26842858635242502f638f8913135e157c31189e9116e235499c898511663a9c2328015004e119c3da874f0e96278c19c86bf12de27cca4e899f1f1202f425f85e51356068479940bd81da19142b080bd0c6e17941ff89d8817b2684489801508d2161430e913d128202f412390c493e726bc3119283133127a632889ae93c726744eec33b122501e605d81430a4a01e22a8ccf50aa1038e01b80e293b708dc968480b8aaa202a127c03f049d020e016808293a7178493649d18382471238dc23d1849163e2ea858e861f0c3c38d49cf870a4cca34ac14321e5000e34a8002925311a449449c59d5e03b24dcceb501d914ae308852a89bb0c4c9ce43238646396a065c0cb09b9268e8a980ec8927118c24947298e5242d23efc5df2795118623087de92bb1e6ca174521885e14821e4c5d30791253e29f9398926f18d4a564933833650fa494d4a301d922e62eb947c8fa30e64027819e8f531ea486588b888730b4c0f282d480db10e414a806d0fa1247e2aa89d0912b18b444a85ff0bfa510c85b48958c5a036c2778dc7112a180447d87a4923b036c487c81528d2082241ac1f516191e760de905f22b917de3ce85f6849f1a6441a824e872f013c1cb827491bf4d9437a48a186060c1476745958c6a165243acfcd073e3f4a151c2a310ea5392151c2a31f0d21d614c829d1f79189e323861d0b7e08a22d5c75b0b55187e7b3861f0e761cfc7bf461f9eca1cdc7b145ab845607f4174454187023da228dc1c9161d0f767bc8f6b1eb60f747a6442d8c4a4812211cfff0b92424a192c423021e4a8a124c2390ae24df208bc1a7005206fc46f40ed822e512433d867f0cea19b445380ed022e2672076c0ed1282045c28d82491346247410a80770fe215042d5861f085a0c9230fc2452882197445085470e3e1d944ff9381140d150607681170a364ae4124c215049227e228dc4650a36286c3b385411e72274a28dc9a301da250408b910b1e364c74885851b0c4e2a4228dc51b0fe2442c2f585ab26921f122d5c76513b9146e2f5858508ce3c0c19d8a1f29aa260c4f14347878a07042f38346822f24741fc851b1282045c45488b3102a189407681f508ca273c2f38e4c822f045c4d7451b923a146c864454192ba286a28dc91d07f2247428d8425022e27642db8f148a37045c3e1413581fe420c28d85ab2455045e232935f01da08544d1867b004619d400e813526b6045c2a0891f01fe1f044dc8a1f0e5a09047854541934603b448e8941026a1d949ad846526be07d450b8a910a9615044ee87c122262864499851b27a915060fa861e826b11949af80ed128207d448e89a3026a444c2a08a1713ba187e84d87c114311506232935f128224744d180ed026a444c31d857f0ba61504247876513c61de40dc85af10463fd43e08a1e8a8307d450189db0f82426c502413588ca4d7c912846526be04d48ec8015004e06849ff86c90a8a15045038933035e151c43a8a908a8f19ec336890e8a831d9449b81850a8e3c5c121891e826b11949af84df002a009c0d08465026a1d942368541126e090c30f413589be19ec3368a17126604d4121871327fe436a2a3c54716ed22869ad8b6b0489170606c813681db03b445085c113da11944f8876526be27a2450d02912b2008c00e8929200e412c8764541926e247c4a98a171416280c7978541091e11b4450492992b207fc011801d125242bc4a749b9802a009c0d089a3126e247c4a98a170a9606144dc494f9d8227da494cec1134625644a789c5125217242dc90a326b64b148498ea31cca27f44fa938113e5399673290c987f2273a857c11921913b0650a8959138a172433d867508625172494c239215e24a43cd8657227924a623289291d824d7c1924ec188ca3b043b2935f13b924a648f8929143d42be11d89f788ca27f43b2935f13ed27164ac8023003a27142188fff2352412e11c8118938b256432387870bc6271482590a91e35412e11d8f1b93fa1d944fb49c592b2191c3c385e3087627124a7c9590c8e06f478d894f205217ac8a88786a05317044d7494f92b2253c78dc5c101da3c6c4f64f479136241c4754f1b93e2442c3b289e88b832564a2480ed0b822662451c7790366228a2e0c6490046007421185c1046e04648d485c91e29170621185c10c923c5633d867528ba1f0a732d0a90b720fe44ecc465002a009c0cf8598938b0c9433d867f0cea19b4453899d1d82265a4c7d26725452636478926c929f10c40ff8023003a06f490c91b8929310bc3cd83650cf6008ca034947879e0d1a487d35d129e243a4a2c54b043524c657a926c92533c444f144a980e612a2492c7250ef61ea248ec0ed1331243e23284690ae218cc2864579a15e22ca275c1ff219103b6076894082d7189487c40ed81da251c31289a302d617642a4864d11663a9c40a84eb1e2a18940fb893721f2285a275c9a3128e05ac07686250bb2152432688b31d4e13ac2bc94930ece44d44c783ff138915e627586250bb2152432688b3102a07dc49b8a0b21d2276455683ff19f513ae31285d90a921934459881503ee13ac49b820d0c6a25241db8a0289d718d431285d90c9a22cc75381f70f22) (ReplayFast.packedGroup 6 0x394414c83491cfa4a2c64f43498dba0f6424e837f26561f1a14cce450b7616c4154829b1cfa39bc36e86b50c8500de2dd85b1006e0a641d58349052e0da472282a9053639f473786dd0d6a0d442b98643a8ce13021b4c349052e0eac14c803706a2181c2d8815b02be197a1a4c299006e0d341a4886307550d2601b83ab02b2392c73a8299069239f42d883071cfe1c64851857102b6052c2048e7b1c8a39441bf84a506d21f1a2b0c69d0981056630385b102b2055c32f44538b0615820d2c5830b120e540f081a487570a643e542bd8296396214cc03704d339d4132c45b1cb102de05b8e6e83cb079472c40379ce2099418083031c9639fc01b8297054e0a641528e7d1cde4c64722403784d239d401b84531cb109a61bf838707ea395201bc0370d2e39d4134882b102210241c483951ce6194c72a42659ce233ec34b8e750b061d9c321826507120e541538299054a39cc72a8e7d1cde39143ab803b02de0af4135839d0755099634b8e750b06099441588110c8619b433ac3891ce519b673a85830c860e5472a84550ca743f44e746438eca341a245c5870b0a1a6c91840378b0600fc01b8e790916392a2e0c1611cb10da63f3882d06d115a639b8e7e8acb1d1473f4561893a128c2528e791bfa39ea294c05702520212287c73b1cfd113625c87491cf510b639f8e8087eb0124a6643f382a2396201ec123025a394472c803d1ce10f763a18e7e86fb0df472c40bb808216142c480bb21990df62c1858903ba068214ad2f31f4a0bdc7d9424ba5e63efa111c22306020c1417b8f8e8447088c77382f51dd9088e17c83031dc1019e8349084807b11343e2844d0296088c125865d0cae09142f591d50f76019c01e417789aa2fca033c6430c2205da01ec14b0f7a00f48ea87b700fe1ef40a582230cba14bc3088066822b04542ab855315950456563855f1c3901fe32185bb0a521872000c07f0001019e03384db0229019e033806b0cb60a5219ccdc308da36ba14ac6430f76172a09bc3f507e50436016812f010903d6a528652817b4d0c393402386360d3200ac0ed08ca11a433d86750cda02f408680151342158c4d186330a1a008c853899f0daa1f0436485470e2a278c18e8f62804703b405e80151342158c23284690c661434233852f097604343218585003a04fc11087b50c3900564da87050cda19ec26f8713017a03b400a80230cea25044fb856b0ace244c07a899f0daa036c3648f00821b02f44dc89b701da119c234867b0cea1cbc29785631342244c33f866d12823b4445340bd81da11a433d84670cea26bc05e8137133a043439789c5136e14bc07e810f0ad225644cf93a125f104364da80bd135e03b42348467021a256408790910a6e14c44cf871f0a7215944fa85d7257e268445988b5116e2234753909d11aa44d43a5899903fe48742189455045e249c25181ab03a9043609b899d017a26bc076846908ce0a544cf8559021a26842b289490a6225044cc80fd081e10b2086c66d0cf626bc4da80bd026e267414a899f0ab24afc45b88d511663a9c458903f01da11a423384df226a1c14389899906720df429b871f02190df607680fd0a4a51dca208996867303b4232846908ce14c42978f7d1fca1c7c0a2874b09463b1214ac0ed08d20ce209bc0bd135e03b4234813712b20a5419cc569232e4d1c07e89270bb606bc8c58940852b19d433d89af133e03b405e846708d20a54397852f0aca26849c988b31d4e18844db89b50e0a52a214ac9af133e175c2ac813712b202f4076846908ce0a542b28531128203f431281f523fe531c0d781b91166249c4cb881523963cd214ac99f017a19b433d80ed08d2119c38982950a5e14dc0a7814d27fe187a14ac71f135e26849c988b711aa15644da8705293904de05e80ed08d219ec33f802708ce008c33a866d003a043c11b91d7089214dc29892a3052a0df42b282f1136a4bfc4fa83dc817b03b4234867b08ce19d4336850f026e26842be852f017a1cba09bc1370f8504e619985c0826f15843a789b50cea19b448989af0abe143c4cf88b9116a22dc46a89290d921b543a98985133e1b244d789b50c4619d448988b9116e23542af8015003a04dc3a5930f0e3e0ca419c896f0272029c3b3833f132904e611983cf0c3e470419093b8826f26d407e8449135e244c4cf88b9117a1ff42af80ed08ca11a438089550a4a26ac39d81370272033c49385130c1a4b7a4d5c99f0d923e0422f8fdc92ab1c044f44929933e03b423484670a6e1c7ca4e89b508ce03b42348531213a22144aa4561935e244c287899f117222d484e8885125215f44da856112ab485c4f991d3124d15864d789131172119c0768469003a008c08a85370e3e22dc46a855f293902f64da92ff0e0a02f2287c74f1226143c1998985136a1d9c1ff89948a1f26bc489855f01da119498688bd116e1ff446a8941136a255407e8137019e036c4d08561291a4674287495581da11a42338537202e1c7c8be89a08e9f26bc489855f261a22f443789e3088a2672086d41f12de03b4232874b0e9e527435f89dd021a267a4a4c0ed08d2119c298810f12b219d4336867b135e14bc39780fd08ca26d44aa89410c1a18d44d585cf0ede462c4ca81b91292265a4fbc0ed08ce11a429786750cda4bfc4d089f726b61b547f4899e93ef)) (q (ReplayFast.packedGroup 6 0x39ac3528033063e00c404d40338b06000c7359067000e12e48f986110c0e144419090fb00630e4c73a4007800a39c40018e6b0062000c7358e75072639140028e710c22160c303869f058e001c37188c30e1a4fe40068e4b064239e42898e551cfe13a42c68cd71b6a0a7c1c28e6f1ce60ea48bc40319cfa00c473e8033000639ac73a83931c8a16ec2d890fb1cf21314251803b279e00dc72a403b9cf2392c0028e710c22181c73f8513060a346201bce45000639ac73a839321f639e425180051ce20aac2c1858d209a333c43982b1016d00ce0028e71000639ac73a8393114a1592018c3210ac9001e163827a800b000c7358317000639ac0028007057e39d2003c0031cd60e5c73a4005800639ac73a80051cfa1a7c49e40059caa000c7358e75057e416473c858d000a391401785830b7616fc2d886bf0946131468d8007039a07a422d80311c96012c19182751cfe0dfc1c580331ce500c62c18d1b0c22181c06780311c3614340b083508063038460240078b7616c400286bf098a391473c84a30c22160c30380811cb2055c0b08e4b1cf614342728e1a800b39d40018e6b000a0e4c947400580060c5c7354003800601e472a4003800a001c00181451cb1000e003803705e600ec01e8e7d0d1a0e1c135883305be0014018803f1cf2000c24f8e7b02ba396201fc005006e185430885850b12011c0268e6f04b2018c9c8917a8063001c0188004800f00dc179803b007a39f4346838704d620ac75f80051cea001c73c803f1cde01341658040809b00f473e86ab053a0014023882b1d7e00dc12f85831ce20174728804d089a1222026c66f0d4202ec1934041807a39f4355829d008201747284041800a011c0268e74807f00140238e750572018c0f280a4800f00dc179803b007a39f4346838704d620cc16f8831100620ac75f80051cea161c2c185890b1a212c0018a91093a00fc14b82b91cde1aac02e8e51010646f40208e4b01b60634003816f22da39cc1ce838906f1020e73a800505720b2c01e825f0872396201fc4df0b06020c548403d800a00dc1798e750b060b3c25e8e79007e1a6401e80791caa1634548838704d620cc16f87db1096000c26f849d010702b443c81cd031e036c94a8e4a80f30014021837c809b07949ef403d800a00f42c184bd1cf2396473a8037000a069472a8e4b024200fc179815d028a39ec72884e50162039482d884a807b0fcc002403182b63962004c15f02aa0c9a002c03d1cf639140048e510256015c0188079093a00149968368800b001401e804d1ce239d4166829880f301347388e75000a0b3436e4009809a39c415e8005009a39c403c80091ce901e602682691ce100f60268e711cea0994002804d1ce239d4166834f009a17047384005809a39c40028e45006239d473e82a906d220cc3f480790242021c24e84a508a601f473d8e4b010600f472884510c2616f43e491b50af5021e73e80791c8a01347388005006e39d430985bd021a39ec0438e810e6e39fc22e831d0f92392c01e87be821b01e4722804d1ce200dc0978e4b063a0f72043ce7d00f20484722803105520da441987e9009a39c40028e75021a394402b80871cb2073422d824c821b01347388e7d00f20484722803105520da441987e910563afc0028e75252e093c725803d1cee11441a782b51cde01648b68087073a0e7c0e6867507a901e6722803105520da441987e920ba01347388005006e0bcc73a80791cf604347408133010a015c02c8e511cde0ad498541339c8a12742298e4b0266137c07280b11ca2053c9204133893a17042be410d9cea3914018804d1ce20aa41b488330fd201e473d810d075615a2086c0791cf6021402b80591ca239bc0a782b5117d01e6252808500ae01647288e6f056a4c2c39e8e80809b013473d80790e823a0203cc04d1cf601e43a48e7c80f339140268e7b026600c4152836910661fa42c186af00f2122c12c80131cde0164042849d0942255c73c4079809a39ec3a38e7e809b391401882a506d220b44248005009a3944094803705e6035419e404d80f2013424e80050a4a04342bd404d9c8a0ca403c814d1cfa12740268e8080f3391401882a506d220cc3f48329006e39d412f85291ca201e47258327025a021402c8e6f050a39f434d82bb118101e672282a500620da441987e90a523944002814300f2093c94b8e7d1c8a00c4152836910563afc73a8e810d5a0562127c03705e6093a03cc2a500620da441987e90a5239444158ebf0e7e3a0403c82511cdd0a16738803704be0c9c84b842c829b00dc12f845307560c9a086c14d1cb1001608680051c89093e26f84fd049e39e2002ce7106920012026c031054a0da44158ebf1cea1ab473782bb0d6a143c34d86d8800b00c41528369106641744158ebf006e0bcc30885830c0e39ec09987491cfa15cc24e84a11cf21a744ab8483009a137c2888e4b281e039435386b5000a0a1473745739cea04cc01882a506d220cc3f48529010a394402c81599cde0aec4b6410d9c8a00c401b8e7508ba056414b82cd056a0da473e8e6f106601643f483491cf612943a1810d1cfe0c7472543ab8b0612742518e7909f650f20acc159069d0da601b82f30d2e3faa0acc1590693197472c415982b2392c01b8e4505e639d42dd86070b6239ec32f823f0296) (ReplayFast.packedGroup 6 0x11344708807102623cc3d291e71042208c43088591af20f8c1a9835b0dce10b4588919525da060492c83a501660164228c6ab22c5113681f885f266235e45888353085b0f2c2f3842c887341cc64d442d87360ffc96643f3887210b41f9443988722e7465a8ca5183a329c0fc844d213632da226cca5183a1fc43e08ca887e70fcc659442d885a10e63b38cc5185249fc65d442d983a32d4653907319490fce65c8ce527a2309a1eec23d013a0d14a6782d10d3e0b621d5c52f0a621c7c07e900f0f610ea689a89c911f100fe1ee83ab25864c1c04e85eb07e610b41e78947075200fc0d581bf1eaa0e6421c8d491b0e312c7598d36887349cca159065120a241c7538859218234b489a8d34885b0f7411f842d23ee31249788765270e31121f9c3ab258608fc04e85eb07e60f344b081ef037e0e647aa442d81ce30f21f9c3dd0f824c7497843dd847e02742f581bd23da251c1e6840287570d1492143a9a58617ac04e83cf128e0d1401f81bf1aae3d541cc90be8177155c38280ba811b0f3c04681e6872f1e3c37287a4872708e4544438b8eea4adc7a34387910a42748a4437d84862ae2105c62f04150de63cd83f686d3088c7ca8faf05f63bca1a4c0db1036225c27690b6867b18bc2ab80db0e0a02ec85b43238c4a450c7fc4321a2061e2218fc2ed208e0bac101861c863b40249f44313a64e4b8a16fceeb05fe0c1c7c642d59f220e0c7da42cf879a45ba166d35f21424fb2162caf503a90a7e2ef8885213a4682062c0c502310a767b08e9f025a3b6a134c7f50fe6213c83683610cc60b8a127c5250aed00b601684b283cb18d41d941e38c6a45820d2c1a50ab2359a0d2c54d0aaa2a320acc6ed2159039635183210ffd02ee2ff860109e213ba043c1f7199901e621582372779001e0d280bb0f8209a40f2807903c6001c93a80870eca2cf2043c1f7101a22cc40a816b1a61001e05d87c11a66182c1348007017610ac0f1807903ca07dc30d808701ca093c2dc85e5045208dc08fc3b71539039613480bb085628ac11b811e810f07dc317860b010e157c2e685e50c9a22cc45a8815110a42741068b2302fa4eec695400784d22c8c14e80bb03c601e40f2829f04860b1409081f70c5e1e2c0d782cd02b2176c135880d231622c4459885f102a3a9c106820f29261fb40c0817f01620f94072800710810b361218d3285971fb41f242c58c160b2a14fc29d058a02ec0f1807903ca182c3da87c1053e0b2e62d85e10eca09ac62c8c5521160b261db8c52853f07dc31786170c1606bca128d33053e093ca71820d041e16d42f280fd02fa033c2cd85371a56058c23584a91a5d0a76305807903c609a414e862f186e2c8c20586e10186447c0be8d33021a34c214ec2c90f061e5c3cd860b00f2078c0f281f7017609a41628c3716462a140d782cb27b61d942f08d31059a0a7408642cd83ee2c8c3b28d310bc206bc542862f0c16091c14f8d33041a083c85b918b049e05f406792eb1a5a33e42f2859b09024f0a165c62f0786326403d8d110eca456484e8d3102fa22d4086880d1a650b260f282c90176115416342c9a5d23492163c4591ed90b1622b80ba857f178c95542bd8ac21b7215dcafd23ce2cd215ad09d13a50ac695e922a854300348db429f902a22cc8738d32853b05f4a324299902a4452142c7ef01c909a603c876704d1021e2af808684d301e40f181e504d207dc317860b21ce1d944598815041a05f405b8d3084f71b7430f426b8aa621ec89a426984d202ea043c62f0ca2021c45942698f8234ca132d4b3226a1fb212fc28b0771093e0439298843b003c8d341db813a0b5416d81db0fd507b623883ba83cb1e6c0d28d2683c72edc0d2c76700f105660fc90a4823f186c305822924fa16e495540799792186c08f80791242069203cc15900f234d408f8d630f2e1e6c3c5860b0f661edc3e081e303820f141da93f5016e50ca0acc1591891063e34e908482b3047c69a87970f36182c0ac87b703ca1e0c0e083c5076a4fd405b85d9298e22cc40a81f5031d079692a879b0f16182c0fa920d224605f405b8e091d62379a0acc0791a6a047c305921b1c2e45dc05b411f82b2047c5988d350f3618940c1880d118a22cc0d7881521d231ca0acc1590349047e03c8d6300f234d4598811f02b31f046c1411f83061e5c3cd861b0c16189494c881521d237cc215876d1c12203445a909d04fa4aec0e78dd303561e0c133811f08be2af41da807d27ea05646fd41e39c16324c7588dea834b01e46b1418fa24635fa0c6c625247d058611e81c1043905662f2908c829f176c2068fd6829b103487f414382de00d440288408267123c366905682570cec542410d8bc6423205dc79b080502de2f3908c814b06f411a8228810f18bc30588151399020ea2f87188103219c22040798f36037a02ec5891d8501363828c3280831c148a09134807f08fc8fe403d9a421c94691403b878207b201bc5bd0b7e4c5a019c31303c500c65d68bb5083e2e0a003d05d10a500164159063263d000e0018e6b000e001401882c8800b000c7358007008a001473886110b0e160c2c486071cfa00cc73c80371c9639d40d28393058a39549f1858d1cfe144c2748cd71b6a0a841c28e6f1ce60ea41bc4037806e000c73580070dc60b1473a4037800600c473540338006))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdf619980d91de50da611a85eb1e6e23340219376828707dc6bc862f1d8e4964890814282df05bc9f242eb8f1a2b2213dc07d25fa11120f0c1cd152201f42ae8e9f1ef646f425e91a4826f07dc3c894568013115c0044067819604da008c42722b900262f182430d7615ac3e0863106fa38cc16686670cd21cb4a1682431c6609ec31882430d760df42f18e33068a002403382cd0cd2063c24f815507f20ffc324871905d6088c0834009848638cc1a2845506fa09841b482431c660df42f18631002211541a282610c364fb4286844b0d7615ac2c1864102aa117410e94db03c20fec00480cb0a0a0bc20f0c6310a1a1aec29c87c1044e340c6858cfb03c2341222ec2431c660df49f8444b86fa090c719826108960d1422a848a8897090c2f186bb0c621f044dc8e3306fa2da428f844b04c21434008856b00ce13cc22e83c50c2e12dc6e48db90e0a16ea25bc2610c62143425b8c5d1b6e36bc6de85f91b2912de2f1863100ce1aec29c84b7256646ec6d489c9120d12de6578db30e0a12da279c2431c660df43e086310d7615ac0088b690a1a0984336864309e636a46d987750ce7487c7a34643848638cc1be87c10c621aec2b5801116d21434130866d195619cc3218dbc8ce74acc9138dae8cdb4a246e48db90c871c147ed4219843223a230dd2c723a100463b380108b7712dc66a8cdd27ba32f461585dd0d92123c31d81b91d1112de3658fcb1d920a947d0448b813a0da69f882da86871c143648fda84c318c42f1818f05990786392878d0c561c142659023111e4c020edc41d0f59004612186bb0ad614e43e0837d0c62178c71980111c6e387c2dd8e308023090c3188e330bc60df43e086bb0a7215ac0f0861b06fe14340ed80110dba09841a187330c3d09861218e330c62178c3e086bb0a7215ac0f0861b03b6218c384824306fa0dfc13086311c66143435d856b08ae18c42c1864127da42541b483f107de032c30e401184860df413086311c66143435d856b068a0fec431870927da18c42c186410916004415f448ba12a067ca6d836902ea11241f885330915098671993f083b7090c71985e306fa1aec2b585830c8209844a3860b068a17240cc84b727e2076a130c2430d7615ac3e08e3304c2339c66d922719a509861218e330bc618c41be80670dba1f0435d85390ad6078430d850d0d960fec431870904c23e821acc70927ad07861ed82431c660df431887c10d7615ac32181e106b1190e12187c106fa38cc2f186310d7615ac1ed85390c860d620f0c2432062178c1be87c10d7614e42b5861b03ee19b412190310bc61aec3e089b906fa14e42b5861b0a3e177436486731c7a38dc5bf862d0996123c1bf82430d7614e41be85e320624fb484282cd08d641a43358887094e4fd43848881110633ec44c888d068642c480e873b03c20b52339c6c90bba2404339844b16e2253c5ba451f8cde0b32225c79d0896147a339cc89129e3232321c1f70c8619b67168e1f1c4a198e31e87950c5a194e4ef84cb1db1190e0c181f71392205c32192851c6d190e7a38d7a8c3738346fd8e070b7727247a3450d8bc650b416643599832301c5fa8c0b129e304217dc23720de186421386050392111c07690a30ae216dca3a915d01de1434023816d068a11741ac41e98bd608d40de81e885bf18cc1d9407f80d616ec30e807f1d19084e16f8fb31dd60bec7cf401f803e084a30bc5e703c24232309c58324de521a305c23d079e47f207cc00d002e03e21d0c63b0741007e00f801101f115962b28f1e86e31a043bf802906e21d72303c6730f0a4662259c013004a069a17cc2f90965177e02782228b833ed47cb83031f9916f619994d68b63002c7ba4589a1be4a742c3c0ed22b912ce2598f908b0b01240258f208af709d4a04842c8ae74f8484742ef801615cc1778f648ae7002c7ad42ef85ea3d12113c22711423d141808ede844f3ceca3f8ed48447088c2b940c985d21d6c0648226852b0bbc838424b852a092a2b9c3690ae60c1c3b045739dc60bf477445699a4e106c69242f9a69a3e3417c8f9e8acb12a417c8f22800b02cc00290d68ac30c0c7b7454d86063bf21c0cf911e560e047da452f803e00440794529801e4b721e9c0bf07a5143e0ee8043033d13c61828f9e85df19a4335916905dd13be34f87fe89db16fc2de83b489d303ec17444e59f723f4c1818f9889c7011413a44c585fa3cb2259d34b1f5912a67948f2506063c72252cf2b1e620be479344a18306178483b449f88aa0b6a245c21d29b64a02244ccfb06662a92212c45908ae3d921abc4250dae0d5c3c09214890710a44e8445f8f0607241dc845ba3824c2c11644538f2203d2226c19b03cd046e02f811b023207f496f885a88731b246694359a4fa0724116851b09c60d62216c23d0126079a1f9c8cb20c90e8e0de823307963ff4215822d124207ec0fe83a323da07ac3b2804300be25d44b98028874706f411983cb1ffa18bc2f68765199e192c4598ea729660ffc64b425184a2306a1adc623226a154c905425186b6327202bc77925da05fc8ca80570faa1f643eb883b139e09441d1435b9936085421c8ba507e61fc4665862f08321d9466f835b0dc22c440cd91e7085a20841a988611af10d6e4bd89770eca337c3f88ccb0ef218bc20c81f90f2206e40be875f0ec6) (ReplayFast.packedGroup 6 0x86c6bf433f99f6379c9769489232a1afca488ce0856307dc556421b9aa635f409a8d710d6609aa0f0c1f90f2a10741d541358cea18cc0f085f90f82429c09a821b0bd64db432f8c91190a158c36487750ce6322a10dc1350cea17e485381e10c661f0410d82b1215213ac2dc80fd2146197c54885630e4e0cfc932878d0c9e1d9c1fc8dac8c9f1b645b992351bc50cfe3978b7a856349948538c91190a323c85c88e1112241247a391ad1bbe322a10dc1350cea07840a08c44826b19d42fc90a703c218cc3e0864f260e17ac548865f0a72158c09a8c15182e301460786970f1a1dd407f87a8826b2a4409a873d03ea0854158833f24d6086c71c433f83ea391c19f8de2856317749328de91c7606e4158413595220fec36981f51afe04d46bb46d38e1a348a327c1e10c9e30543b383f917ad1a5e38f8725222e303a327c6750f821a5c39686970cea17e40f087c107f2068c327924f1f46370a34bcb2d03ea19d42fc90a703c218cc3e086d32146197c54885390ac61a5c7158e29067e388234bca91042a0fe435386c90d2d1b4e8ec86d30e6e1b4c0d786a71c86370c36487750306455c95d472d96f21cb45a5473d9c5638a47238dda8e6f38a43b38dac8e5f37a491a8e2a8e5b391c5bd464f83ea193c84d8b4b275236422fccbc50cea078411d83f90bf235fc12086ad965a1a9e9d48d308c9f1cb45bd433f8a9604d20f0cd530d4e0cfc33a863303c24c1c2f582411522115432f8449214e158c43186ad07fe03b4397864f21761d9c6f38e2906d217743648901191d193e3ba80ed1b5a272c6dd86c9173e1c949148c5883c32f1419f81e1163a0ffc17dd25f1679078633a8455067e1a9c22c886307fe068c397877505f643bc2fc8fa3089249f422a8675214e1a9c31983db0c9e36b40e4906f0a361b2411686850c3201a40f0856302310bee0d18fa30d4e0bec327472fa4d2390a396d3a91b890cfe5e286750d4e116419f8d7f201a23cc8248d81235a277c38f91171aed1c9e5bc8e29246a379a389d00d283a4ce2386c33301b209042f5813ba6ee3cdc0be80730412444409d4369878a109c86f83688dcb1f046c046d98e4a1ea2363c7910d8b18bc80690e516191ab660b8c050716303a353c7c10ce91a5e6478e29117638e233ac4df059635f2327c4df059637046c88dc5167a41943bd841b120e242c448883f2662316411d90a7217236b217dc3db09be0b2c6e08dc5167a0bec9e68c5885d71e0c214927b07690b2e5e2814f8c92053c3e542998c4a495a0a7c14f0cea07dc31283db1ae23dcc16581bd046610ac490927d0d0a08b430a82990f060f1437482c12382437c22d828b24a21f4c4c185cd05d62a4432788b3102a1044353869713260e8c76346a7878a437c1ff820d28260e8e0be808c85d70f140de8233045a162496c8a2502f10a660de8233085608b4490860d0d0a49f40fb862505320bac54886970f2222a43b388b3122e20544a684111d8e344c4c8817d205602341d14697a08a33ea175c1bd046610ac116862507b61d6c6bf88a90f220bac459800b11e90a660de8233085608b4342927d03ee0a643b383ff122d0a663128de71426285c81588a919c222cc14c808c85d706f4119842b045a043c0768d1313223d643b389db144a245a165c6750c4a0b2c54886ad1afe1d9c35342cb8cea053c7b9869708520f14374835303ee1894090823d02c21b1416588a9116222cc42f88151d4e083c106817d0c161b74363879105d61e92363cce126de0cb422b8f62859707dc67d88a90f220b2a362c14f0cea3dcc34b823d08520f140e08783058207dc31283ff000e46bc35c88a911662054106817d0c164c6c0f342cb916222cc42f88151d4e0b2a34bc8a9116240fc34b8d428d3328e447e8625115222c481f86990d2e524c68946ab87fe1aaa356c8a9116620542088cf68d5717e445488b1207e479c9e046a58d921a92353c3ff1a611a9683e878902fa16a4a4081e68d33379c8f38c8e882307dc58642eb85fe0f920a7c6250cea053c34c82eb0f062cb40c6880d116222cc45e903f1d4e21bc6af8d3120ea31140e484331afe524c67b8411076a0efc34ec445066e3282208c791101a22cc75386250f4a1c0440a81f7041e033c45e886f1162217c9bc832908890bae6af8d8108220bac6bf46998cea18945968d7f031a203469888b31d4e524c34c414390be20540a1469987fe33da19fc7950f22390a0a7c675067e350c0a78b2c867f350c596880d116a427444888b31d4e06343128d3125da465481586bf00e632846bf833f296652fa0a7c14f1abd1a5e8f38c448d1b08c480346758cea354a340cd8121fe105620a8d428ceb186ca24466d8dda0c9a321c55f1049186e1fc8d310ece35fa2fccc8f0ece31622ddc3650f3625f2282cd110b5a4b82279c8151166531a25ecc45101a22cc40a81f5115a35fa25bc459041a07cc837448b84e603bc28840eb81d644da22ec1b30ef24eda225cb0d0c024032192c237064909f66a1880d116a427413e8d30853f0ccc06c8eee84f70cb49b84075a86221a484e889110ce3a9c40a862f0f221d7c83e92590f4a06040bf80d10e0609ec3b1939f0b5a1ddc03a859084f71b14360916300ea06c42c841f1a86221ac3fd8869213a0cec03e827b0ee2073c09d829f0d8e06b40d8818103e1)) (q (ReplayFast.packedGroup 6 0x35e40c583e2840f1494886418b8f4a035c059931f1002062a0acc4e1225e2ab20abc1f71545052e40388092092205488491b282631e5431e8652812b154c364880f293a16a48df407584723ffc2dc90a2805b00b45964059a86244bc19e40378ef206cc31781f70f2242f420691ab10ae21944338869030205fc1ae885510be20547538891213a0e941f192590f4a4bb48ca805901661d8c3738450805b35fc15a8037007a04c40168a91011650c44338869102a224484e833d1ae2025403a8d4325da465435f80730f8a2a4491a81ff0c6619043cd8431227a3e2c6b585e90ada130c26384790b8e125c03f86f6827f18bc2254075805a2a4403a8d52805b1f14320802d0f36350c3f889a7002a311411c84471ffe07fc2188423254635dc2dc85bf0b8e457438f90a3020635c49b38d6b0e0a14fc32a80971efa0564263402d8242350c0168d52826b18ec3bc86c92172123c47187dd1d4e17ec3d2402d8ef206cc2f090bd081a2194433886910aa2054448909d074a496485c948925da00b42c84131807a1f2a081c63b0ef21b242a290b9091e23843ee88990a2d00de01b803d289100de01e907f006d04069388d7c81df15747a38885040d00de01e80ef056a00dc3e28d7f007a1f2c217808b02022c1c0e490ed0b760bea080c03d01162a4419d94410f0610bc3cd86452862219c43488151122427419e84bd1ae218cc04a81c903fe401c876913d07e616eca3a865b00fe211c2e5842d0aba152c0988dad1b7632c423b8728812b35c4548803d048a25a44b590a7190a15740f8408b842a091403b4037856a03bc6c08d7f007a1f2c9388c45006e1ab46b8870528821c7c0458ca1066e1b2ca27408b877e01dc6b8870501160ff467b408b8662022a01bc03d0f96151c596807703ea15c4a208783085e4ea469889a7134a26a41b2803719420cdc08084451aee219426a872b253e40fc148918d077603f42e384ba81170bcc07087191dfa055c7df403786ca15c43199441085e1e6c3f083bf006e171c0e281cb07620a2c08184d5021212ec1d9808b012a052c09f913304e21444a0782da8207459c398837909ae1bb424540ef9aa600f40778d5f03ee18b408186a91521040e01e80ef1abe36046bf803d020610cc0e487830c8a35f411c84470d9e40c413391c1045a18543e985cb0cb244d447f886f03ee18b426f84451aee35a4194821a8207040c09a8b0682071f3462240ef81de354a080c1af041606040bf863f0c5e0cdc365844510ca219c434903f1d4e22448c6939f0202040c3b1875f0b4a1ddc1cb916281df03bc6bf44bd8d9634442d6939e840f178403e90ea81df00f43e2820701de0ad45488075965a26944d48074885b18447418023063214421f9c43303921e0c322856d0cba099c8e0822d0c2a1f4c32c85ca856b00f46af40ef9ae235f41f985470ae218cc3c182b52146429c2dc8c450866099c8e0947522ba35ac30c80ef0d92522a1f9cd71056a429c62284471ad615146bb42b58472311213ec62f292643d42704207807a04d66af87cd165904ce22b8ef2807b2f1430d803c811b065c216403d9aa604d46b88133152200f415a808d026a35c4548803d04fa036c2ab83f30bd61e9c0de86470f0e081c5098de72176370c1e5841b88922e7a1f9d37706d205f450b81f70c5a1c14175c8db042109f63d387c2811b155c06d81f7037a18b404687c11c861c1446d821102fa1154982408d83ee1a1c2ab80db03ee08cc3168e411c7e283450789210e0a44d40fd81fd11b623ec10888d502fa02349f38cde826704cc01e82b5026a35c417582071afd04ce15a803d037a08cc09a8d7107e617ac1aa87c1088e251c7158e4304fa38ec671854f02650fce15a81351ae20fcc1ad8d7e87e700f41198e41141a283c4ed927701260f2c44442eb837a08cc1e28427253a162493e90df01da10b45cf819705d61f0a15acd53056a311409a8d711afe1e5431687050f4a1eac47942b5826a0ad45488d531ae2021c6bf42b59aa636043e0803d026a35c415a8d7d0d561a6215ac23d0c5a0f140b082b51afa194445988b5102a3a9c4488885226a17643528e2886ab023c76e433f878a1ba215ac5530a9e389a10dc4cb0e0a44d430188f30b463a1c44c90432836146201ecbc5043600f415a823b043604d46b883fb20a611547ba870910c50ad6596803d188a35fc1fc86a684fb36043928d76807b00f4596420787e6350a01ec21b04fa1f0409a8d710c5a00f41038e091bce390c93c85e121a206cc85d906508361afc36586c91b8624144838ce11c522054448909d10b211541d2827f06aa2a44208833e840f08ec09a8d710c5a1b943c682071522036c0438dd10eea1c142ab9223246a380c6fb856708aa3dc2103c78d0c7a04d46b8862d088e12f46e88e030eea1c144928ed32446241c10382b4897b04d46b881f70c7a18b41f98ed31bc500f66bf821b04fa1b946a9821b026a35c401e8087152100f611d906f03e635c43c694570f82111c399803d07fe44d447e881b115a34c201ecd710e321c1401e8f8284fb2cb413e84bd1aa622bc62244bd9c124f34647427d8dca086e5e28b2d097a086c13e8d7c87571c142ab88948437086c1d584eb88b2401a1d5c3ab165911ce753881508e50eae6be83ab043512f61fc821a875712f41fc8d308437) (ReplayFast.packedGroup 6 0x1a9c2d6843107aa4ac41bc840906120cec7dd8eef1f7e1ce40938fc126ce3c3232cc5830c8218c40ff879b0c3a10c40658675256209722d2c2450b0e1a720acc43b02b21f120b3d0fb26bd056621d8159048a059c2c38a95151e16941fe8a728b0f10c40ff879b0c62160c32c83b301d1059e21d8159048a10c40ff879b0c62178c32085830d3a16b435383d52562059c6a88587152a1d9c3828a9e8d4f07fc3cd90ed26ce510234ec24508621e6c0ff86310b060ecc07482be82cf2a5c3b38ab082b308e40ac816704721a72352c7f10c5e18c42f1890d102e23e462087050ca11a763f88afb0fe2178c318890d10d213841fe8c2c8a1f18c42f1890d0a1d059e31885e302ce143c48687f11611143e4118ffb1891059e3f892ee82b308e40b381590a1d1a6640a8ea70ca31e94a3491088a1f351c59287a31871082e31885e30a8a27220acc2390cba1944105850f03ea35d40ac8ad08a1f082c32085830bc6193c0d5850f03ea1944595870509360ff458a450f83ea143a105c6410b06178c328864f0396171c0d5842f0d02312457d879b0c6219049f6817d041607cc91d867502120652328c42f0d02151c3284681a472437a0b3c68102ce1a6459886990a6b06bc0fa8d351aea060c29a450fa8d2082a0b3c6810d32059c21a93b11e09059e2f18631258227643cd863b27da05f42878b310ae206bca4b8807101240fc40a918d01fa178488382090652059a287c21d0c62178c754850f29b6239c1b6895c8d3318bc0fa93ed02fa083440b909d292e1a5e3b38b228d0308e43408c488d1b14fc31885e31e92480a340c23925dd19d631885830c821874065866507ed19ce27d935e8ccb0e449f646598c8218c42c181ff0f36187426b84d908623e2c89e85e30692460c01491a900d640bc56d90888b2b07fc40c4349833a16520c9c0db0aae18b4a18886710da20541a491c7041105ee0c9817a893718bc070849b1559020620794ef0101194e03f902e89330b7c24c82728ca31e6c31885e30b06190432781cb26be120481c464f86ca10bc3c187e108e20eea31dc5710c62160c26a82df282a0804075901304e518de21981c90472275c8e087d3045912f681f84bd0b4e3a4a30dc22105bd18463cf85330d0517fe0cc859485cf09cc01482e706f117ee3a5918511a217f447a45f98b063d3a074c0e9200917a631785d11b7116462c88b308a033cfc28085a981b6537c34388b30bfe22347f9417982f21bd229ec53d0b524a4a2e8c0db017633322ddc60d03e627322d6c583285a42022d4d1ef0ca11696239886709c116460c68d348b1343d485e45178e0a145c3d245318a6203b22c3c8751f55146687d88ee8a2f514c884850188d623c227ac47b0b31130e3788714832f042c11f81bd20c2111c0768196897b18ec9044197a1a600a40cb81e887cf0f9c1f583b489773634a6a8c54892f381c7308e0080032c2c0568b530aba0002238c5cb08e23022245c79503ee419485d89051b6e0e846de447984b2095c1684477991230a464386cd0ba101c60e083c10f064e2c219835d046208b422d810f01da01c2080c81510c20402228c7110e1d10b611a915a859f065c167438d839210cc3c1835d071a0eea20ac4330829105e33287e4882b07242dd90ec875f043c2c343a78c52431c464858e828f056c0a392a2874b0e241dd435d8f0610cc9a0425d886207fc1fb402589ea140430e401384ba004c012825703420e6a19ec40d15110cde1288c2885ff06cc1d38d5685f70ff41a642cb9bea37e46fa85451c0909c6087903a83170bfc3f641438c6e4d9a09fc7050e9904460888113005104066bc8c651d8d025611a85eb0866181413391c129b2449c30a87d3130500b6016803d056a02542f581010286062c548813f188a08d48bf80fd1b02350c20a94191e2221ac6bb87fb1cc240046b8413f856a00f401680950202062c5488143039a311411a915b1a86354c09f8d7e8317050c3e2818b260e35c46bb8c451afe14fc90c803f1aa6328419b81918d9601020a1d31d15220ceca6a8d42820300b404a82b5007a050c0808a91067609c40c89151188909c62918c448203050c080818b888e3112080d2c3260e35c43248d7f194235dc62283370d9614fc08080411aa5050e98e8a9102860cec6c084171e06062c6bb41919aa61c746c04143839a050c87b872082870e74a188d531afe2194433840f0285062e0fa87af08824dcc38f886701fa2054621901a830f18cc1f9865e829b07d42078844812b0ad401680951afa00f40a688a9117a1ff443788b1207e0b2c6a18ffb188a061c54894192002102c07e898e830f4864340414d9a8605346a94095856a02540c38a91067635f416580db123e03f40c590ed1889062e454862501b622cc40a818b1aa5061e04a82b5005a35f40c3868d1889061e45488b3102a18940c3911b1941061e6228d530462516c83e407184624e142da9437078e02740e09061144a06448ae93c700520ebc0858070812b0ad401682711afa0b2c45488bd10de1a740fa88a91166205455688b711aa22d444288910bb218944d289a919ee0ff46989253030e083c0be8d81287251046b5871f012909c66be88a9117a21bca228d52843707dc981418b83ee083a09fd43110ce2054753813f10ca217c31781f7081a1e44763876724b2))) (q (q (ReplayFast.packedGroup 6 0x6c47b805f0f7613221a7c43b020a100a127c105000201dc127834f072718bc2e89431113a31b21a7c001020a093c03b86bb0a72429c03f424f820a000421d87c5073a04843188641049e4dfc1a781c90f0610cc116868527d604621a7c62f069e0e4c19d85d1088a22746e7434f86760204a77891d16a9093e09086bb0a720d3c0e491c10866093c116439d8d7614e42f18187214e0d3e1a783932862016443394ef1b990e4e31885e307250d3e19d844510ce53bc02c8b5285cf1f143c18207a382099c21985cb03fa081c11642e58ece1b7a082c631020a165c082800108761f148ad807706761aec29c844510ce247417290a718810b9602c81f18ece314a011cf5d00461022082c00100ee04842f186410b0610ec17287c506d607c41b2864f085e072c0e2868105ce04141df812107fa4cf407b8ed6820b0d9421786410b06178c32781cb038a1a0417386bb0242510486c87830f3618c41a785f926be11941ce937f08fa04121ced0350dba3c2475081291ec50b9e3cd86310bc619042c18e61069203b413982e706f20c7e299831e86d718c432085830b0e16520f8c43b00021f1403b86310bc619042c181f10b2a0dac1c98c3886d718bc2e88b0483e310ec00087c500ee048435d85390c62178c2c584df214e161c1b5839312b6257c0f88d3c872724349fe436b80b22c0a172c3db00020b94803836a871b1d9c62a436b80ee4bba172c00108760f54204802305c70cec7ae402385e604841a7802306320c5c18482971eea3b5c79e8f530d260344984836b05c90a1606093a484fb18c42f1890d10463fea134c70b0935098e0e4865321d9088631885e30c82160c95682bf0bee2b6c10081c503d903a610e80e9267604620f6c6110f0a07b20caca3d156200dc55e403b838200ea0acd4ef1221000621d80010f8901fea18805910ce53bc63540598c62178ca2c4001800208d411f807f00b2037c0abc33b189204aea6a8d4681bf29a43f88ab080b301fc0008235047e178c2c1898300b21234095819b07824cfc8fa846b126601cc9d98c491aae103c2208d6f10d2221406f412b8876000402c8402822742f4a18944514b5037e36485dd095501fe00086310b2e037c0008b690c5e01fc2e8833b0002016411a81130ece12ea089d08b00fe0cec0008059046a51a4317844510ce21a440a8891041a1d9c0fa8c4d2172314a082c2730ce902c655587f114c501fe0008059046a08fc54387f114ad01663cd910b0c62178c3208583288210bc3c1898303821adca3a908d0332077c1dc806f04e6187437a936a800310ec00087c4806f18c42f1812a80030164598811300b200dc31785d1020a2cac058843b024209140008b430ef250c443488912172422c5a94001925624b42f1834915b6048431886410b061e0c21981c907e640bc03f8471071a0eec3308000820b0564058c33b29de0206433844480b310ec01b8121048a18c42f180590102055ca1880b910d2243413186c9016235d4082908b1bb904162f1834915b618c432085830f0610cc0e490e1205e51d403f847119a60e3433040b1a86221a413186c90bc618c44868157024235d400386310b064d7c9f6908b057e1204a6d8ddd05be10cc0744081822601646ab407f83921e0c1df835d20f60a2c37b8799044201fa02cc0370676044c02c844510ce53bc6a780370676111443482630d92178c318890d10ce53bc05c87670876048412281130c82160c0408adb0692422c4f28cc11b9a279c1df8783086607241ae907b05161fac37b87990c3502068458d96806f020401b8239145100de0408b31010200dc058869706fe53bc43390bd29da217c81f879103ee18bc57d8b2b081e12f49b48e9329721c1424d8d7907c6133c0da81b704d20412058c113164d020601b808104722a540898037010208e405c80b1151253bc4338445217a5134a778867088a0ca413e82390c921e0c0e4902f14d6041c54783bf04da44d447e88f91036098c76386bf0d9205f416d8a8d096a4cfa093c7050c5e1a62040c113024e0202095c90d10d242f2093c43b048a044c093812b0f9a09f4a778867088a42f461c83290f9a02e460d8c2d18820efc136913511f2098c35f86c905b6028461f412b8f4630ea05cc6cb2232098c4344037806e08e4514803704722a5408980370472422c54686c904c6205ca75839281631d9c54c94ef10ce04ac2224037806e2cc408980819aae1f3462440378226065401b8081016253bc43390bd164902c65a187f115fd02061ce837f0c5e2c9c0fb879129da40fc42f8afb0102103c9b48e93066235e41f186eb017206d41718843109e210201bd08b01620a1401b87f10f9a373201bcc6b12ce259401b8c62850b1b24131886919ea10fa058d08b087609142b884df0162353461f40b18c5e1b24058826310d2205c47c84450e8e1942131d46924c502c631885e30b260dfc31786491392208c43488170b4a13840838c3b193a09b40fa918d077e3e6c106820f0162060414282628b4b205ca754195824e1a5a0acc767166d049e3b38c370f9a349a089ca1508760564090824503fe18c432085830f3610c430e913d1f16169432e865909b6049c089800d0b41044e32086310b06187426d85e3254e044c0ca908c824f178c31881210c82160c0ff879b0c3a196426d93a50876) (ReplayFast.packedGroup 6 0x454a8b311a8e037c62487790152476c3f188ed273e1afc0d983a708d61e6c06f8239086207fc03a84231ffe4a8c0f885b90b8e189c32a84bf285235ba05cc00101be2a52048c255032d000619d80df012202a40d6812b040e02bc69a81f5024218a400089b11aae02e4207814d16624dcc06780db0bd6070407e88d91aea0b3c80b86330ac605da103cd571296328a0d6c0df012202a405880af025626c469a80b921ee2cc2048c0a9142a037c0488c49067606b411a81bd065218a42e980af040e351c3bc832104361b2406d8d6f214e35d2103cdd31b3a1de419086c90d9637ec8138cc483630e941ae41ad966226c405c410385fe2cc2048cc4902424ecc21680af020610544ea80b9167d00ae368856d012200aa081c42d02061114434909d23b62cc2081cb4d13c202e206fc765015102e60c285d3220e11140d681b110ce21a440a9025213a44c43b48209049e073c2518460816302a43b28d86815f00043b6802c8153000401640598e4a1d444678899209223aa011c46f27d9000621d800101be02bc01187c50152039c04a8c48804702bc00080df08761f1401180e718921e0c2f186310b0619040e486370b95008e06f80010876008c02c86bb015e1f143c185e30b06190451e8abd0f9a29a40e48206815f000406f8059087602bc8a78402815f000403b862f0d7614e406f85e30c620b9c054856b2062428c05781f7020602c405c82c31902320c611820b0c050b0e4e488170585082e1df8e5e815f000435d80a90bc6428c31890310ad60b9c03b862f0a7201646378c6d18d6082c05740a985ce000405442e781be178c31885830c8210ec0e482e70f8a18dc4bf42e781be072400086bb0bc6160c320843b05cd08c6118879c832710640c94329812a148a17ec43308bd001617e800485cb502496642c18f060b0213ec429067d09763cd825c811b0f2c046427986220f4a127c6290b1d090e01e8bfc8457179c2ff41f18c1e14aa013c0272825072e2f0898c8377118c269419589be1a420c9c79104f105662e181ba82af178445141358c5e20d2082c24306a9037e06f8059087618c42cb840282072c0c1d48b0481bf037c0818d4700b200dc6ab41039662037e00080df00b21aec7198ab90a7218c42f18103020a34e469e83a91a7d049e47c9134820b18bc35d8ab90a7218c42f18037121a205c44988f90a2e353a081c6310bc6040c5a18b4907522d1a081c77902b22d540818b5281bf0164011819500b2008c06f86310bc62a1c19e890d2289037e5178159145901660008059200e1aec21d8127157238cc2b580e70f8a510438f80df1912321c3468c8c81bf000402c9007024e2ae471986bb0ad610ec07387c5085e1e6c07685e30c82160c05886750d02193c10181cb0b4102c600086310a1a09841c6870505ca3dfa054c0230209016621d80a900b202c406f931d1891037e01180de816302a402c8001087602c40738c670a1e2c22058c023156229a413e8a3c815302a409380011c66008c02c80b10c62165c00080770d7614e431885e303e201dc31789c9102e224c47c85170719049e000802300b2041603b8a56816301dc35d85390c62178c98390a71cc23ae45308a650ef2177436490b9091e23a481991dc8153000435d802300ee01642f180a9016238cc61c87790d4a2c145818103824e5082058c0010d76008c03b85e3015218bc29c8631144602c475c890d015f205c44988f90a2d02a603b862f214e39842b88a6114ca288c75c85dd0d9204d408187790e760c8202cc001087601648ad87c480b3000431886410b0610ec02c85950f89016635d85e31cc215c43e285870209008e000843b004601648a780af080501fe365843880b301640c980af0046442c21d80010f8a0484054840280b30004853807f0d7614e402c8d6e815f10ec00087c50046048435d86310bc6160c05781570a42260c2bb84b12109055e21d80010f8a008c8ad807f02ad064e11587f1069d02be2f180011cc2429c21d87c50046456c03f86bb0a720ca43f880af28821c7c02c94311c4a52dc43240af80fe000435d853900b23772011c43b00021f141c9878306d6093c011807f02421aec29c86310bc6160c19d80590326380470f93a726fe08ac0e48433015e08b4342811887270dac127802300fe18c42f1834f032600dc700436b849e01fc31885e303262dc2127c023087600043e285e3214e093c1b5818700fe000435d853906521f3402c8dfa86d701fc00086bb0a7218c42f1943100b221a44868ddc869f01fc31885e303263782127c07f00021aec29c805916d9008e011807f0c62178c0c98d74804701fc09093b30bc600047308023214e10ec09087c506d601fc35d85390c6211144328869207e093c19488d923190ca603f80010d7614e402c8c86849f27245b64023887600043e2807f0c6219042c180230b2a08ac29a8b30845701fc31885e303263222011c6310bc64b044ec843b00021f14011822b049d0b8e7658cf902523a2a127c43b07aa0b8a011c43b00021f142f18631258227641ed8023045710bc1104023865210ec1ea8022820b1e6c0ff8fff086208ac95881c7018a0fda03fc12100021aec29c843b00ee0414127910b0f8a0d3c054807f214e0e4a054c19b267e1aec31885e30c82160c0de81e9276a3ff425c83cd0152)) (q (ReplayFast.packedGroup 6 0x93e3b38b7483871d9c51e4059838601641278cea80b30bcc004805901ee1c6412782c314b2342409942c385e6002402c80f70e32093c3b382bf94d23224143c709026703641998132849f0bcc9b6840680b3090400485eb05e6429c73082bf049e12246d780591b79093e15f82410bd6398485386bb0a720024127828714b10afe12085eb1cc2429c15f82c3190e0e2c64642c3848217ac73090a722164db41b482c30716379485d8e068587377485d8dfa857f002412086bb0a72429c2f58e610f1a40344799049049e0a1c8d98a64850f1e3480688fb11aa1c4c3a987250d92320a127c2410d7614e43c6900d11e606f48f0910b06d24db482485eb1cc235020e1c1c3049d0a16383870916e1093e01e925f0eca2cfa0e1c00903860ccc51441c38012070c1798a3501ee115422b8eee8477115c11341c38bc62bec11d8e61038508460fa901f049e204c2f98b0c84131c1c3848e1283e30dcc01340e983ee03a20cac00101b203845614051804e01446c2820903e2065410892691b9108460528195848217ac0fa80090d7614e40ca8dc9154e04d42f486c5102639842fe85431b7d06560048241050a084435d853905e60a1c09c8e3d0ac638dc38c8709032904e60fa80ff02721fdc3fc8543102a17c4586428780120bcc14380f70e324732143c6bb0e0e0ccc3398424850b002406c82118ece2b7a0f8c1f1168101460138051024b0bcc203405184122ccc9b68c4a804f041c108802700a204941428d331a6a0fec14386bd1a4d0a1e0be818527da00f2142c287004e01441088125050a360a143c02727520142142d3a9014a0afc00485e30c62073496089d903060a140d781cd03ea4aec14388090816205454a8d47216e08846ba42bfa79a355a092cd37004e01441088d85275202940048adf024a0a8622a821788b2535a092c1f50bc21284092812d042d0a1e0d781f50dc217cc3ba901080a30144a83428583ea093c80f88132211093e20f934e8263160c1424051804e1f1412782a1004e04c4431805126ee05f401e862903ea083440987ab0eca0fec3b68d9c80a300f412085eb050e0afc1fd876d154a36546ce9307020a107c2458db7067236bc2b5854f089211540288fe0857f0afc01e4287807a0afc1fd876d050d0afe3b78e4724b504c60138009026233ec54a85eb048218c40fa83fb1aae10743d58775128a23844098d7b216e39849bf90b91c3d0a1e6ca81f5083e45d41438945092d04c6013886302620fec85f42a196461f1458a8b310eda00f409883fb164d097e00481d2843717446f8414b87d20fb41da41318f5653b2074c53f0261009e013821101d2052c699420b86a615ca0a5c027042204ac074c0e90296317462f81d30c5e002452c820b0ba2422c62a420b801229642f1862f18a617440778c5518ae1164730414b841603a6074814b1a69070e004863127da0afc10e82a10232070a0a5c14b03a71d9401e414b839a112411d863124fa0afa074c1cd0ece33ec12f814b014a08ec213860526fe40c40e4822d01d204320a5c23b04be429c0e9823b214e029431886bb26fe14e41fd814b03ee21746f086631bc9052e2f081831ba6381c0a58e4883a7060c6f6821b1c6e17840d980db25ca074a10dc21b15bd097e052823b04be109c93e8605039a0afa12fc25f014a00241fd82c3156242ec55e42c387f61dd41d68dfb10ba377212fc1831bda38b44e987e311da50a210dc0090149084612a80010ece358a013c027020d02ee2ab80bb05d502963b6803c804f029401387c28283179c9ab94f4804f0504108821b04aa009c61b4255800234a210dc7c50416009e12083c50382109c1b4910b004d084659182078ece2cc20f8c76716fd05060a083fb22a207c20a0c1b102822bea052c0a5040e35146c28d3321763552103c207014a2cbc9b68c46840f02940008d60814b081c052821b25e2093c0de85eb0c821e1ca1582550ad234d4317878d23021d94482803d102a218475393ed0f4a05f43808d2703ee0f8c10882dd019e115c193825708aa106a12ad0bb0ece355a127cd370ece361a10dc20716662c9459190bb164d0296000821b014a31846348c7f21763142052c437000202940f98d651a76352c6c98d28843700045a88b39168a42ec5b3420b8ece3122104c0011ac9081e1fd87c483e3000461e41b180022ca20d6c78504bd065e0e484330f0606c20bbd263102d05360d98363087d04ae3b38d8282071d942cb802c81bf03dc31a92da81ab063c36b40b98aba2722058c5571d2d02be3c6900c815318d4a41400180020352048c62903ea053202cc5450d92016201fc48f0b5e3d1a000c3670162024405885eb01be02a405780b9260e08fc6c38001012a4b0c62e8877262205f4039809f08ed000605c80b10002037c05485d31aae00fc6a38ca3081a030ea449037224902c605480df000202c4a2580c3166102c605881030172000406f80a9189208e436789d71662355c6b7914b0d92492a081c00101be02a40818d46800304ac000809188764c7405c4001815e037c095800122a2325487b8c5c800304ac06f8001015e10ec048842d1891024656f8c95143a3724048917e825704ac0fa80df015218a4598814d830a41e42e98185223904ae50a80df000202bc095814d24e231220a6caa5082a29a2095ca1501be) (ReplayFast.packedGroup 6 0x1114432800117962e1c5eb8413109a160c1e681f305be2f52115c7830876100c21781c128ea510438f85eb26920cec0038001088a21943b2876717ae2e1c2c1822b205e48b424c8bd486df00ec00083a5149100ae2c181ff0c6619043c19007288243b40e4865b205e1bd43e9895d06da0dbc01543a5874e10ec3e280810076100c216800106760e9422288690eca103c221c63300021dac2f1890d0ece2f2a1d2c43b0f8a1d941d2440f8ece2ba21d2d0ed0f06072400381ff0c66190432980010ed500ee04083a708761f14221803b07fa0fcc04583a5022700043bc844510d2224485c87650226104c23441138002103c8458baf02262e3a207c0011766044c5ca43a5a1ee18cc00087650b2e2f92045c0010876022c1d284671481044e0dc840e8077110c04083a7000200ec0898a41149a1f3c52541138c66000423383a50bd62eec08988690eca224400084750aba1b242ee89c922722f9223ac001089e1f3c234cb9521162e3a01dc001087600ec5208a4d1296022c52181c110e21d94548403b8002119c1d285eb0076066c46344678676000421d81cd048a022c22290a710d22e3c442909d065511960008aeb15da1de485e876510d22bdc448908b21722bc2227cbe121162f92221c43b01020a440f4800115ce0cec2228869213a22141d38441865600043b2843d978a422c5df4081874e02041f1433f800210ec0458b9128620cfc43343e380022924000833b088a219c19f876717a50cfe00085570ece0f8c4a1412f87120972040c3a708761f14000833f025e10f41fe82dd07e602040008ea70eca110431584370f4a2904525860108262132220c765000210ec5c88d7116d2022a21ec00107c2044c5c58a4d17ba0cec22143e180022194433903f1d4e117c1f08bdd225a2fba1f0c00123ce44d45f1412f867e00040f483e107fa0b7438c80f707e604ba21bcea7111a00042ab920f07c62eca097c43b069a3f2475b8ef3025e0a421f0c00107422bac5798aed0b1244d21d0c00107420f84a188a4c87c3000485e943114950e860008867086e219c7538869000244d45f18765074235c219fc00108761e0c22783e1074a17ac0e0803b03360e44205833f0882219c75390f7000214ec000913517810e9621d83a487c3113c000843b039a091421e83fd05ba1c641f983e088c30fb40008a4117222e2c5c081918aae064221ec1cd000210ec21e88671d4e022c22fcb91226a2e2a227c783082a0724219841b087b000421d833f0889106e0008867083610de5268bef0aae0f8c29d441b90ce3a9c1c891350eca4fb46b84391872a0e441da440f8e0e0cc421e90dd0bea502a1f9c00106620cec52243ed80022e6a1f4c23f26210f8e382879280831b242a7804087c30d347b243d38e4a152c99c43cd8a9645c21e0cbf717da0e2c5f843bb9d5a2e4a195c6c900fa157419541e9846a07a21dcc00117090eb6246928a83db00045ec895312a2190422288690eda42742fb8c15021a160c956935f02fa07b423d81cf00fa301a0f4c5eb03d20e548f643a780022f221d2c00101162b821d0c5e30c6224321cec00115cd0b162f081af05890e4e0d785db23150e3684a8598827b04f4266433d9c320cf21b9c46708d214c21b5c017248d0da635c94e886cf11d481e404b809614bc0cf8936869f1abc1a74291951604560008a4681e70bcc07940fb8aba0452065c00d0521019e065806701f50d8e31a818e86bb191c919422fa30608ba1aac0451cb90a463338290869f1494816433f977a0cec523433d889e388c2a78e2e85e32eec3e68ae6829b104c0a640fb81f60bc219cc1f90c05090e3b28242865331dc3828c7c85bb0b74431870918150b763838bb084830bcc16e824085d3380420e8c88834300241fc82f30732068404694d90b56463c11141a1a4fa0bcc0d08e99001e0ba4111432181b2038456a42bf85e603dc38c82be86070e64a42403f8c7a2c245b68b75169e10d401f42ff96122d6c0fa919b0f2a10741f040218bd6008473080ec85d70bac9af40218bd62e7ca6c8e6100410bae27d86ba85cf19ac33c871485bb0fe42d542cf800218b43178e128587039c63e42418aca12a417a84c483b71e541d0890503b5036e2979146817718bc38280db017507c63b28b6282cf00040438c76825717ac0de9154814b0bb40054051a85a1c52013c051004e0294179840908aa116401e8185039a068c78940a5804e029469982f302ce1022052c02703e20294095423ba85a130a108c0e11df9070e1828ed6814b02941798167880e11540b3858308b21aec29c864105e6535c79e82f506060c047a98fd91dae0fc41f782810e3104e618084f0826b138c13a804f03cd04ce28c827480b308dc80340518f86014401381f100b2070c1798139026a084401e8133020a1c6468487651b6e36bc07083390a9e489c6de856b1dfe481c7f2413385e603dc684871902660cba09ac139048217ac98390a71cc204d46d7838b1b7904d63c6900d11e623f4824881b026a46cc5504139814a04e4108c24105e600240b380f70e3208ea09cc2410bd6398485393070ece04e409dcad907162b3209cc2410bd618cc32f85391cc203641088333027204ec6f241c39646497c16182f3001203dc38c82850266070a161c0a50bc6002422c86330cbe398429c81c30272)))) (q (q (q (ReplayFast.packedGroup 6 0x234a0c7c0e321162ca40c783fd19de51a42f0862f229a31d43649263102e23e4884900c831f422c31885e3080a37bc2c98cbf068209b416d82d126be1ad41b340e381c6063c2f0946928ca3b1c63b881d11fe44d20c7cb5f226a05de9f688fd02fa29ba071c3db080a422c07193ed02fa0e64763818f02ed038e1ed840501e2422c3c886310bc618bc5ae93ed02fa3b1c40b881d139223fc2a287a516c21c040f1406d8eca00b431885e30b06001405787c5007619040738ab901c601b43cd83fd0b2a184c677840f18ee0ca4108406d800a1aec2b580ed0c622ae41818e33015e039c33285e30f8a00ec0368c6881c700143b2802d0d7615ac076863115720c0c29c8e33015e039c33285e30f8a00ec1ed80e300db0204036418f8d7e529c663406d8b060e6c855819d0cce19bca16818f22ba1eec03682d7198e3f6c75e8fa91f3a1c1414d8cc881c731d41d48c76800b00ec07180af00762ef431780050cae196c32e80af0f8a00ec18b8765005a1994081824523920e2417d8ab30ba20eb21c4c12d079a28c2096c62f0ba24fb40be8ec7102e02e497b812d1baa422c6eb4317800a195c32d865d015e1f1401d831707fa1d94016866507122acc2cb8a31048a47241e6caa9079351a409643898c5e17442cb83ad27da05f41c443ad96a237c40b3908b1bdd0e2631785d10f223b1c40b881d11fe1e943808f850d7e498c05c92f6862f190467784050f3601ec06f829f05210c260ff825d020b411c30e400580760014071c39527da090c06dc39527da01ee3b2802c800b02bc01d8bbd007602bc08280db0eca00b4071831b062e0c641848a8b0d7614e47ec8e9d1e7a3b5c7a9807b000904b648688171d8d041601d80af0eca00b454586bb1eba3a7409681291dae3c1c34a935e81c733bc20787071ee9036e3b2802d089a2ca2057c44907f20ffc22c845708aa1f0405789b9001200f42bf85d304be038c4a88bf51832036c57c8105172e45741c481e985ba4802082c7750c7a06bc480919b0d7e1b244838c07075a16ba071c3ff04be218c004803d1372038c50e810516fe061404883c919290416983810503ce38dc0f48e2c81c7002401e83ff10c6038c0e681850122004c62483c987fe0fe48ae83890e3206842d584a481c70ffc1fc80e316b64c1c08281e71c0237ec0f4c17d0791038e59880db90c64c1c0f480e303ce1c641cc932909c902be3e0845508ae11641ff80af10c6036c2de8ade81b70ffc22c845708aa1f04057886301b616f452a40db87fe218c1e680db0bc618c41f08a9481b70ffc01e8185152a073406c8ed701b63c4a1e6c3ff10c60f3422685bd14790f361fc803d0ba60f3455e8a3d03d2079c534839912021afc365849f14e10f361ff8220815f0ffc1fc83cd015e291c1ff8765007a103c431870727b1103e1758718815f02bc3b2803d0bc618c435d83e10a722afc54187910e0e403447c89c9159e429c56b871901ee3bf2057c765015e00f21f0d4d71d3a04b40948ed721323c1a057c6bb0eea17844318707015e23cc47c904911224d7c8d687890e3e1afc9178fde879b0ffc1f083cd07d32b94510870706663efc38c8671214e503c7bb8fbc87c30ffc1f083cd164216f451f43e187fe0f343b2803d0bc618c435d853907c2289c05788f311f241244e491bb14664dfc51b43e18d76218c383833301b23efc77785030e310f360f383b98336074a1d2c03b1ac50e262b89100844316f443141678aba01f475d414d96be1744518413f98d2059c52f40b39ab618bc2e8829080770e9c21d87c5007602cc09f8389260e0004207803b027e0e9c21d87c501660e2411083a50876100c1ed8001029a2ee2110c3a708761f1401d80b3027e0e24201842f0876100c2a39307000224fc3b2822117890e9609f803b08760e9c3e280b305120e261dc8389074a0ff400083bb02262ee21ddc00106622ea21d2d4410e3e0ff40008ba906621c1c3b28445087a21ac364910e87134c1c000843b080a0e2423287cd029a2f721c4c2f3260e00040b68aed12962844571876506824e5c57b94a105160d9c9af413f88760e9c3e2803b016604fc000836f8ece2eda144c00104571d9c5c3413f84560ff400082dd087604fc1b7931d05122bcc575862b082606e4a06436f87fa00045c48b830eca0cc45ca863105e2165c57042f18bc24fb40be8930827f5104071871f027e00045738289835e17840008ba906621d948839469178904fe0008b9117060cc49d783310002473c99b813f171e14fc35f83ba845708ac000828907c251e421f428980022e2c22f8589171108ae071800105e20ee20b6c0012759038e2f583e8816700ec090843b0f8a000411c822b260e15c403a90a7080a100c078837f010205b418d831706820c241eb8ea50dba3f6c7ce8fb11df602cc071422b874e10ec3e2803b045600ec22380ed047210ec3e28641080610240039271086207fc7ff927d1f1616fc0e38595272219540b683090eb20972115c239000208ac1fe843108464a8c16e8719234609741c48f748457111c11c800117821d945dd8bc5178644d42f186311c6614fc47c89c9177d020622380ed047249c40cb81c90866470420282590d72116c144916724fa1cc41a0826d272219b201dc3a708761f14040803b06de00040458a47000e08ac3b287670676) (ReplayFast.packedGroup 6 0xec01e88510276429c3b288630086064c52a8c07066615740778fbb0ac63042021c36b10a20a7c54a403b815a19042c185e315b60d2405380610d62477c1cc93ec80431f0422a845708b211240028649004200ec01381e907f6036c08292df025606f4a6c927d0c1a010c0d3937f0a3e0502082c5eb020a059c5cb8c0b14aa2fd48cd85570eea10744838fcf1122159c85c8c0682cf074c31886bb26fe14e4130850d02ce2fb45c78c01083a0ada0b3c9c90d92241c7ed8fbd0e7646b206dc0ed02ca036c09584b3173d036e01e857f01b6304c6068c1917322fdc315833882cb1aec2bb80dd89724d7a06dc03d03a630445cb8c0b17ea07e40ed40c985ba3dd201dc0210f82115422b8459089200141fc83ff0e3203dc01d80dd16d200f40b280db037a032412594c282cb03dc09dc765027503769bf856710c6182412592110e6a405206dc0f70e322da48c9803d0eca218c06d828305ba3f5201dc455089203b406e803b25be2e7ca6c81fd0036046206ec02107fe03dc38c87c108aa115c00280dd1f0a4cbc0ac813b8276218a06ec02107fe03dc38c83f90f82115422b80050c8219542bb80a310c6037409dcc19053e2b7a06ec24b02761c1c9918e850cd21e8418e403b80420ffc07b871907f2115422b8449000a00ec7c2932f02b2218c06d84e517ea10745cb403b80420ffc07b871907f2115422b84490caa218c01d80db05ba302c52a80dd1df9036e14f8321057e2af420e8ef680770ffc07b871902760c0c0e940218bd61f0422a84590892192431990a71cc2008401d802702ca059c1fd80db078205c43b38bd082e317741c586c912022e4a0b3c5eb0cbe14e40b280db0eea218c383816714a6300c199912882cf0e2c8dd8a51121223541e941659832301c1c58c10807718cc01d859700790566431813b8e0e4fca01dc3ff0bd6116422a87c11cc2429c3b288630b7a00ea098ce991dbd048e0ce81f081d32dc45ad8b7f01d22dd201fcb4f16122d6c01f843509aa0782063d1e7207e1d94a76802c80db07dc363403b82762b7a018ce9b1ec60aa479d402b8b0608ea002c005007600c45de4005806200ec6b1803b000a00c43248027005601b42018da5016208e4109862f0ece02e659c85e103c502c631885830c82039c55c8595042501b620180538c92009c216823f05864c74109402b800a00c432480270806001c01d8641016202e41ea83d90f06510406389fd13f62b140298657048a07fc0e490ed1b4a160c81786a70c3a1f4c24a84d90055014e803806d18fa00b42f18052818f08443c180070c82031c32b82451b4a07fc13140c7a00e36942f187670c5e2ce462885d10bc236840918e612166368a05cc0b1000a00c43248027080600ec2f5842d018e369c5628c7d0eda00b402981df27d9014e31881f50262384c02990b71c2a205c9bf80b91c2104c635d853903ea39840ac8e151046226c91591e503721c7ca208dd8818f00c401d8a8b000a00c4058803b018e077c9f68da4818f00143248027007600c4201842d0ece18bc2f58c510ba207d46d08633214e398432f8d9f1b4614e407f848f1b4a02e440b88e502ca0832058c00500621924013800700761904063817116ca2b14098865d0cb6195c0b38e111b4a422c0584131958a190474e8da500fa178c3188e11214e04c440f8e1282e308440b8865d0ece18bc2e88b390eca059c110802c82e318bc2e88e9d0ece048e6d08b39214e01f46cf40c7800a00c432480270806001c01d86410bd610b40638da713fa27ec5628c7d0eda00b431881230cba05c4058cac5026202c470941718b0617ac32093ed21162b6c0ec8e110d6215748b941598c6202e48458e108247160c0f381ef22ca05f40cc81ab037e056413980290246187426c82ce818f00ec00280310c92009c2018409000e031c32b8170844336848458d9e82e308446d2842d0bd651a431785d102e2205c10681f504271d9c6284171817204a484587671b4104a63b38d9e818f18bc3248027085a17ac32081e703de05f40d585bf037e05c4094831b06321d9401686310d76442c0cc85390426246c13980290c3a136406384db15861c146ae8f0e842719047ec812312c609cc014861d09b20ca2091c1f51d3a083476b81230db504a609482118ece2a6a094c1e70bd607bc0b881bf0b7e06ac0be862f0c8202ec3b2802d0c62442c0cc812912c6398c63b412983ea3a741068f5d102604a48c44031800a19243e08027006200240c7c03d015f1d942734031800a1f0422a84590892192401381050c92009c018818f015e2f2493e8765007a178c31892aa831f063c1fd82211491064e1f48af8831f0b1c20e94fc820b306406dc76717b502be1158b968063192401385eb23da3cdc0f781ab015e0fec52482c70b7a00c2057d28d015e30645fb8bdb1732064c5f440af815e2e2c5ee841f058d02be0578b8724c22e22057c41d058d01b65b2809118f9001600280af07490016002839527da036c0364005815e00ec0028bbc81c718c42f185830c82039c71986bb15722e345fc853917f616544e4812717d501b601d8242800b1d9401686310bc6160c00280af0f8a00ec320806d0cba08fc11c80e3031e0c0c0ce82110f360ff43098cef0e32084c1f78104842317843178c6903c751a48a6419d96022d7c5a881f504d2)) (q (ReplayFast.packedGroup 6 0x2ae401081450b261b241e48c2118c209b406d83bf08161ef40808c431106518463c4043803a002401f80131602470c0f8401d80121f1401f80130c8200741fe879b19de1c1c0218719032a03dc7278765005a18c4332830914be09148628c768087002400e83fd0f8a004c00286330eca00b42f18ea9211646f4053806100ca40bc3dd91a9048a103c059401d80121f1401f8013000a190400e80770eca00b42f186310cca04fc02180918f06065c8e482b90bf1010e31885e30012010c5598aa91586243409340438c62178c004812d008501de317814c803b002420287c50026001431980770eca00b42f18ea921162b6c8de80a7003600740308065205e1eec3d987b90f021df484484c908a2135c37f865d0622144203bc7c5048a031c03d403f807e00045e4803f00020dbc01f8077000a01cc162809107fa0eea048c03f02da01de01f800100262b9a01fc0af0012004c01f80771ac6369431793a9017101de5b28767167100fe02081f500260014039803f0f36024405581af00ee00b40048005035e07d403980d7012a358a06bc5e110120752055c00901ce0f6c0fa821516ca048c0048b65125e00140ae814506e601cc26f80ab012a18ec97b888316c217743649460815707c45b24091801200fc1fe8cef00821e6c0fa8215002600140398641048a02ac0d78077005a178c318840f25b60244059c6310bc63aa42c18641214e2b6c053806100ca1ac481787b9069a187a055ca3116ca03641d5870716be07c4175935f0d7613f476f403f808207d40048013000a01cc202803f016617840d78077005a02ac16794691d2102ae004800500e602cc0fa81af00ee00b4332908b1ac601cc0fa81af00ee00b456d80e70cae196c754858302ba05141b9815102b6190406b8783120602ac1df93fb01b6102c94380951041036e1df878307620ed414588e70f3213643ae84510a21035e06b8def2016372a06bc21529da40fc2a8928681670024594403f808207d40048215002600140398245007e06bc03b802d018e02cc6b140c78c62178c7548583214e2b6c1b580a7003201840328205113e40bc26b9088807f19045188b6516a20eac0638b5f168a18cc8538783007e07c2057c0091779025631792d280ef175441c818503a100fe2c185e32321004e0098001179201dc01f800908061f142168013000208ac004931d07c501de00983a7007e002420187c5085a004c000822b007e004c0028077015e014e00087671285004e009803f0012100c02980bb17fd004e01f8009000a02546b1801301771d9c5e740138eca00b4318801303ba0432009c765005a18c42f5816526fe423428682610c2e05f405d8ac30686004a05dc0bb219e383a04ac0091ac600245de803f00121f142018005012a00140048da5015f07748354095852210b461e90a7025218cc2f580731cc2197c29c8da5012a1d9c6d140958d9217740fa863f0c5e03fc8958e8f1102220c2d381b5036e47ac43e922d121e1d9c23180b509a21c8c06b89bd291d00fe04a803f074d025601f80938012358a020c0090f8900fe004800500e61f14020809f260e2da498e8093000200fc22380950eca35c427c80c8807f1d9401f404180121f14002804107fa43dc216809300020fcc3b280db01ee1c6416e80af01460d447798b691ae24d845d940af96d202ba06dc04107fa00243e290f7085a024c3b283f30002037424e80da81bb18cc02080090f8a43dc21680930eca165c05740db8226113a057c001007e2a445f28f51180901060028093000202bc06d8b690a761d9402080a307da00046b88a9103222e8a020cb69000235c45488c050676010206dc23500121f142f5800500e618cc0c38e61214e197c29c85970eca03260008c0517ca303c2ee86c9043244e2057c0930002002400280c9015e008c5c5846117220cec0518041004102be03b81dd0eca4fb405740c98c66165c3b28093015f00045e2409380122ef43b2802d0c62040a048c209032a3b7a03fd0f508bd010e000862f043500fe63d8001172900ee55980011499008e52f80011481008663a8001171d004e560800114a100263e086490042002401e8013004e02ba009c021001200f43e0803b00261d9460c401380760ffc1fc8021001200f43e089b908aa115c22c8449000a004c38c876510c638dc070870900462dfc0c281311e31008e04e809f19ce1b7403f83588027174c03993070026008c3b28e0d16fe32540fb8185035e074441c403b807600fc5e4403b87fe0fe40108009007a1f044dc845508ae1164224800500761c6401f88630086024c0648b5b012231ca064cb3121e23122049c00900260ffc431803d0c520fe4223915d034203a402281850481010e04e8093013e1b74242807f008603245048b9f05d1032638483591fce11b466940439fc63f0c384832d19b100fe12f80208077002401e857f137215c498390a3214e004c0118765007631248788d56807717342da82ff007e0d4c9f04023a14616e42b88633088e09248ae8229027a011c08e40218f8211640028649004200ec013818f0046037435d403b87fe00ec38c845508b203241ff803b01ee1c6422a84570086218c190829f1dfa2a0456a404387fe00ec07b871908aa115c3b2803d0c620c0c0ac403b87fe00843e0845508ae116400290a706d6) (ReplayFast.packedGroup 6 0x17e6339429190d008e00e80230c5e0ffc1fc90e70eca22cc01e88151d4e017c224845908ae019c03285ab00161e94300820f019e4c9c05e871904ae1a8c31a8715259219ec8ae4067a1ce22d484e88b3102a176c31781f5035e462c10780fd019e058c03981d480cb439c459847318da422c31a83b718d5017e87388b31d4e2054317879124b21e9418282a08047019409b8065004601b40fb8765007a422c3c880050e0e403447988fd11f2217c40d88911d8e05f402f8d6d2852351202fc04108aa112484583ff00be0bdc10583e480bf001422a845700ce11642248f6500be19c438a8a010f321bb48d7406d8c5e496440e88ff2925019e12c825728024fec151897880c711647ba401d87fe0fe4002801d00c633ec0338b1f162e289c2ec880a80cf0014033880d11663a9c1d5913514f1019e53f80871a2d018e031801d0c5a0fe4002806716fa28f45ad85d90aaa461c158406780ce001409b8b5880cf439c23988b280cb00141fc8d5480c7001403285e1003a0fe40318add157a4b3c81082b080cb0ffc00e84df0e3203dc143406387fe007426f871901c203dc38584591dbd010e2f284f4808318d44134023800a35ca00ec3ff003a008c67d862f07fe0fe40028041163e2c5c51389230c72157c45485d903ee1e443b28453116222cc45a803d0ec61d7c3808703102a2214845863524b22c6406780d10d92526c23584a70b4606ec43e404187fe00140208a7f0eca00f48458635076e29ea020c3ff00823fc445a8765007a422c31a802d19e101061ff83f9000a345c2f08765007a422c31a8d1d00fa1b242ae92351a2a10a41de8457005a205c763817d0b36423c23584810b724f8425782c1071e222c13f883d055a325c0d6903d23bd00b62ae807d070d008e22c801d07f20014020802d004628f2016c3f9000a010c0168b7c808718bc0218053853222cc40a8ea70895010e00283f900da2d62020c3f90082014c317804300820014549405f884a35647b1405387f2001456e8abd101a07dc459881502d600f48458635076e2b32021c80d11663a9ca498765007a422c31a83b715690106199803f88aa535a01dd0e70ab601f41c388b4806f00146c1402da08a2d6a011ca3b004228ba00ec3ff07f2001407b8719003a115c679870706fa2adc5698021a62652ca00eccfb1c6a2b548228e0080271e440fb887c801307041e381ea800b00741d3801d0026010401f8009000a01cc0108403000e0a2411c844724e210c40ff92a301da3e2c0a4915d0d76025c0114021803a004c0208001000a00841fe802d0472111c03a843108464a8c38b82dd0776051c8d1812f1f7d00b601083fd00821e6c00e8001007e00143208939127600b45c48783085e0d943b28b950b06178c3188ea9120609cc18f83f6805b00841fe801d000200fc5c18331005a1d941788b94804300b42f0801d002601040008009000a01cc2028043088e020401b803b0a761d94010403b888e03b411c80050c820192010c00100e62f94010840d0142030c5d14037888e08e48e190a700471d94010c0010192303c2a28c048027010400e8001007e004c004802d006e00ec201842f00422e5c52a81c903fe401c19d865b0cae07b2010c041006e002401d8403085e1e0c00e803f0026001401181c9200e51d432d83e321c2008402940238046022c19f403b803a00045e48037003a0104000803f0026002401d83fd082a2e0c011808b27561d945c8843710cd00ee01d8115003900ee02080370012004c01f801d005a00ec3c18433039250c4434841b110a4274220403b8002008ca18808b00fd00de00e8001006e292401b800500e60074016803b28620f8c4348765088500de0028073003a00b401d8001006e0ff41f9805f14961d941788a9080bf0004a188869213a46540e7876528d22f9201dc00114aa017c5f3403780120074016800100c600ec5258765006e2a42031c01d005a0004002807328620e844348885213a1d948ca832b089d017ea1891052329010e00e8001007e2e12016c013073a00760498009003a02ec01f8009003a2e343e2802d04721d9407182b4805b00fc004801d171a004c3e280050c82293c01683fd086207fc20a8cef17be1c1c1998765056a178c318866500560bec7e28fb71f7e0e7c1eb82b91f4d00b601f8009003a2e340098aef0f8a00143208beb005a178c31886651d52010c8458bfb226a23e4486809117bd010e5278aef17f2029c91a8063032e2f7a016c243003b00243e2803f0026001400e8403005a084c11c80b11b4900b631787c51b4a178c31889d92582084c0108767153617446d040218bc6160c0ff8431000e19043198ea905be187426c822f00be0314958825c803b00243e2803f0c82007401080430eca00b42c1863100ce08e42ca4067801230f2021c021003a00243e2803f000a190420280430472111c0768765005a01962c185e30c623aa471986bb060605540af935f059a121c334866f064e45743db8066808731a463b8765226a05dc0164021803a18bc00487c5007e00140398547008601941fe879b00ea33bc4b187070eca00b4845863b004231e4364848f0a8a0f442fd939b18c1019600e8065238601ea032c01d0012101407880430bc215c42a386330f8a00fc002807312c631a43b2802d0bc61994754908b15b6))) (q (q (ReplayFast.packedGroup 6 0x2264753929116ae44d45ba40c98ece2dc2063c5530a922dba062d29d01da0724a3a801123ae042c30c861500b208dc93e864701d644cc3e985cb0bde120428994510dda181c96c40b5916a427405a40c3803a095205dc1ab248902be057803c8173007459140b59c9234ea059c18d1a9502c640688b5213a176c724818d0ece374a020c623008102be2c5925e8157007446f40a9824203ea053c01d024902861598354812b00742034093803a100a048c01d07e9022e00e86e280af015c4e94087822e067a042c01d0af5017602e81788107188429e40818cfe0dc203fc3cf07b901f63178b0c80e31de4036c5590d9220ba033c457017901862e78060802308dc0084061830a017e4e186fc803b007402dc0050f8500de01b814e809b52d4a63403783ee05aa009c4630b02004a00ec01d004700143e5401d87fe00740118cfb175200dc1ff800500b618bc1ff83f900fe22a402688b3131626246178d0d102a10ac4908233037a1a1493e902b03e6325c1d1820c809b1e4431787650082040c01e860d0c6a2484026405b80da30d201bc1f50c7e18bc1ff83cb07f200dc11e808500be176402d88a9218625840f388b1116622d436e92f500e620547538891110a399c1078397227234344c38d0f04d648842ac84ad0ebe1d8c05a81ba80bf08f41ff83cb07f2001468b8d1508320ee486189610dba4bd42248fd0806f07d431783ff07f201fc01b805b115222cc40a820f19da1d94839803d20d629da01bc3ff000a29fc1d580811a3d008e01b8023179100de01b8625004600741fc805f011a08f4030806713e227bc6e989db18e6016c81589611989019e00e805f0046019c046823d089231240de822d021e03b44d989da80cf018401b802300cb1764a6388b1207e019a030c01d00be08f401b85d90c4a008c1e5842902c201c413e878303820e441c7896103ce115c03281f500c1019636e8c87206a30a42ac832d1f8e4c3c7c98155060e3bc2030c6dd0c4a531c4e388b3087220547b18f430602083a02fc037004600741fc806500be01f4490860d03e6165c01e8061157a03642af934480c3008c030803680bf017c2ec904522d6531a032c037004600741e583ff07f210a413e8783090607041c8838f00ca01f449082330d0a4704367822d0c32079c42884570df201a408c822320061494041407d94d241146394065806e008c1fc805f00c3411454a405f83ea18943218abc806f008c01b405b82fa066c90681a90079014e31780528047007402f805b00460ee4311879100821d94385803d0bce423c5e0405f803a0f2c032823d00fa00141fc805f00ca0074046823d00c2021c31787070eca00f40cd93872186307c81a827b18d5021e63889ed13d64b42030c01d00ca08f41e5806100fb06f47fe81d280c301842ec8791003a019411e805f0c5e0fe4002807d0eca00f40cd938721860cdc81a80872272238c7538334810f318c383832d261d01f600e808500c9018600e8065047a02340028061085606f4116810f01da26b48ae4061803a0194042806080cb017c00e83cb07f2019422c806d0b7a2972036c9210c1a040a032c06500be00741e5800500da1d9401e8ffd037a311a036c79103ee08cc3628a6680bf0854317801d07f20014036823d00be021c45488b3116a2054448920d02fa430c4b0807d04a217643839489065a4c3c6e64087803a08f41e583f9000a1d9401e819b270e430c6618cd10dba0cb422b8fbc80bf18bc3c8805f010d018600e8457047a0f2c1ff83f9000a1c1c3b2803d0336179c9c38ffd089a430c17282510dba018466882a3065a0a4c3388fca810f00740368005010a18bca4988f3207e479c6a24085847a01f2036c1f50c5e00741fc806d115222cc40a8473161a01940408ab680db00741fc800500da2aec1d58dff0103040c3b28635007901b600e800500da01fe22c807da29e074a036c79100da2abc924900c80db1e440fa86c4803b007403683ff175101b600e8bc9003a0fe40368bba80b70fe45dd402fa0564bb4a14919513a6055c360802f00b6105c042406d803a01b203dc67111b901de315860280db1e44011862300bd008e0028bc6803b0ffc0118b1500460074036807b07fe0fe467683ff19f61d9401e880d116620542ed862f0f223b1c020817d00ee260400a826b13b602a4679407b8046410203bc7051866422c31a83b7186101b61ff802319f600741ff904103ea2034459881502d600f475388b110be447c09083f919da48340be840b03ea085431783ff000a1e44020937b04ca1c141de83e5041633ca011c06d00462cc203ac10f04e2171c116406d80460fe40028b2f164e01963c8862f00bf1c1c020d49521cd008e00e8023006e1164036844908ae11541fc83ff0c4a2034459881500f622d484e88910c8a01d401e908b00821be42d586fb235e017a020c3f907fe01ec31a8077008207cc0fb802b24ba31ca020c63521160834107817d019e010405e871504ae4b24032867b22ba017a03dc71900ee16ac63982b1191101de993820f03ee355a03ad1db02d607cc0fb8c7304ce374a036c459006e191441b803d0b0606bc0fa85db0c4a0ffc1fc8457101a462c45980fd102a4834556820f02fa033c0b48d750c6a01b482a86fb09d101b631a932709f6166a033d1e71a8d01961cc838f0ae5) (ReplayFast.packedGroup 6 0x3a9c40a88b110be07dc0c5816f07c901de01780771612014c31a908b005e014c1db8c8680ef014c31a802f003a1d9c84582c915f901d632281c109061e0ca65847080e73fdc02f406b9b2e2d4c6fd80698af22032030c01d1a4d015600e8c3680a700743904047805e2c240c68c5c805f0044a2440198c9615643668eaa802300bc7b9801126da189400c80470eda00f40298233037a248430693b526ae179c215822d03fa07ec30a936d0c8e19240a0811100520f3c08d806b0b961dcc3c080d500aa1d9c41786cb1989015629c84c70595011e017801126da011c00e89ba808f00bc0088233037a3dcc215822d12421834023936d0c4a00746c48d9d2056329c1e7814103a500660178011046606f47b9842b045a4db408780ed003a00643b6803d0462014e3b389ee80334db44dd8233037a08b408780ed26da006411881d31b3900be0088233037a3dcc215822d1242189400e8917005e00f42f392550b75006611981bd045a02341d7400d801a00640434047802208cc0de8427045a181493e83c521be41bc9b6801d0a3601a402390e3276a005497d40478c4a004400e803d1ff222cc40a88d702fa12da008c001008e014c02a880d0022176c05a40118c920044023824d200e014c02a80010165015602381b080a7030c023c055008e176c40688b5213a392403a8d470ece011e03b801d00aa203403a88b5213a22440088649008e365403092ed23b6465435f803d00e6422c2f291e31b6e11ac2d4404780aa20343b2803d00ee007403a924f116a427400886490abe34944e9817d00f200747b98007008e01dc3b2803d00a607fc02c83fb0756340a03cd2a908b23dc203bc01d00aa203403a88b5213a2244459888d116200443128aa5152e465419780730ebe4bb434486bf0ef206cc48a85db0c9250a43608a9d2116179454f91e30e0a154c249941080eb13ac023c0550c4a20344598815008e060c25b80b0806f2034845803680c34b2c6d74047803a015440680470022018403a803d00ee116422b801d002201547b980610abe1894215880d008e02040be8075007a493c45a909d0a0a192403c81c7101a22d484e8891000e4ad469a83ab1b1a11746564079800e08a4116860d00f21efc94b8f7080ef189400e8055010205f4459881508ae01da040c8b5213a22cc40a820d03ee274c6c440798b6e423203bc63500ee16e4846407788b2157c00e8f730856001c00886250c9208a411681f3041e033c3308635211e166c2db84810f7e46f414e852519f901d640688b5213a476c92d40479ee6007402a801100c201d403b8625101a22cc40a80070f060724215845908aa115c302906f05fa49f41168685239241ec0f981ad06f60464106866b01024f240be826f0daa166c023849e80ef20344598ea7102a01dc67d8cff226a340c8458635101a22cc40a88b500ee00b468040778c4a014c2088d9c80c301845524075807a1d9469a4071a1f60b6a030c80d11663a9c54c913500c22a7c01e908b0c6a047a02cc58303c9015610380b8805f06241914011a8923dcc0388011005e08dc05880bb1ffd00be00e80111ee610ac9278071046e49f40038649101a22c445a88991122427401781ff08463ffc19292a31f161c7c2dc81ab01da03f44ed805501c6016497681cb08fa0cf42ba80af0fbe36aa02ccd8d0106363a02ad24d007900be00e80111ee610ac038823724fa00bc03c810f0c1a186411690910b72203445a889100aa3654a148dae80ab1d94955803c805f00bc008801d046e3dcc215927d06ea01c440688b3249e176c04b8055249e189431c8d9d1b6e07dc2658f691eda397c1ef887e80ab176c04b8549046e10ac93e8375101a22d484e80070c9201547b885750eca274c01e817d1ed23db42f2908d073e18346a88f4a80ab36246c681f700ed00be11b8f73085601d400e8071101a22d44488011249e00bc6ca8dbd285215247b8856f1b5d00be11b842b00ea01542a4802f0ade3dc2017c80d116a427444888b31d4e22c411b81210c4a18e401b94290ec61d7c6cb89c1137e397c01781f7072d00de26f88b3102a36246c580370c6a0eda02ac4df101a22d444888b3102a363c6cd80372852422c6d54011803a3dcc038842b046e001c32481c90f06099c36791c100b2475c94e947503e61c7c06280fd01da203400888b3102a01540c688ad1c0e020c7004055901a22cc40a88b11132176c04b80831b3236dc2a480371d8e01540574097812e36f2057c0830a3a123c6d440979b3609ac6d9407181ae02e400e8f73085608dc93e80070c8e189432480e1015e07fc2118fff064a4a8c7c585b90b7e171c07689db0286036c038847d012e4a8426086af069e1cc47af825c815f02e400e8f73085608dc0578583018e01e4087860d0c3207f411685b90b8e17244ec92c106ba14dc9378ea908ae500a063c0b901ae02bc07080ed018e037406480e7049e4b5400e8f730c4a07dc2f2842b046e49f403b893513b61de423e8097105e1afc95092a5255501de03b859d04d5039e5a6835b1685038e31a92aa81c302e4057908b01bb035c05c80db01721894038c0710ece2db206dc7671699035e05c801d1ee610ac11b80070c8e19240e4878304ce1b3c8e0805923ae4a7430a80c5018e02bc064815301fa1c7c31287d30b96173432688b11166)) (q (ReplayFast.packedGroup 6 0xbba020c0350082116403040718e3218d44ec82e70ce250b495692ab0d061e7c10086f307ed018622a8013084200b431180271ee61914a2080610b9a145437e8369261622cc00588151d4e1e94300820f019e019c271845702c5018601381330026115c028c421004e00ac02e82ef20a61424376805080bb0fac1b483b0805b0074016404d80262ea2016c04d004e2ea40308027006a013402e8013005a0f0c7b98429000e46bc3c186450c92091c22b80710b7217949f08515035a052c050807701ee1a2c2be829c80e3009c0308035009a0174009802d07863dcc2148007235e1e0c322850100ea01c40d683b500f3052c03b4061804e00d4026805d00263dcc214802d0786001c8d787830c8a1924123845700c216e42f293e1035a052c03b80f70d1615f489d807080ef160c31a83b301561cc2030c05d0c92091c06f850100e218d4845806114f901c66198d0327522c6a030c6490d5e40f436a83630b321a2c2be846f053900b602680350c92091c3118027192e018402e802d0266138c46185e525ea087a030ca4500c22b92016c04d004e3dcc01a801300ba11543248247004e325c22b89c7005a1b74845817d11523cfc459946d186501763b38a74809b0074026405991663a9ca598bba809b3dcc3c18429006a1924123802700ba01341e1807121f601642dc93e10a2a0abc04a83e706da01e202cc02700b20252038c04d0786001c3c186450b0601c4039c5b900df009c037809480e3001c036c02700da0252026c455009901a631a942c809b10a40038645004e01a402685e50dba01c422b89c6809b009c026809480bb3dcc3c18429006a19241238027002601741e1807321f601dc2dc93e10a2a0db415783e700f31f44957933480ef1924123801300b3009c1e180070f06115c03a83e700b2422c99a4075a1f607143e8859880b31e0c322858305821fac1f3814b00b24cd2039c05d0786004c7b980070f06191401a8649048e160c03685b900df115c1f3814b05de4cd414080bc80db191401380df08ae00aa02ec45500263dcc21480070c8a00d43248247004e01a402685e500b901a6099827504ee032c28a405d806a02b436e80131ee610a400391af0c8a19241238623004e01342e685150dfa0da4459800b102a3a9c3d2860100fa1d9c536845700b9013601380df069600ae0138227017a414c1f7863500550106013803780d24bba01ac5830c92179c02680370bce009c7b98645003a001c06f8ba9006a01cc0354035802605ec21491af0906160c2f3898300de0f1486f87830c8a07043f587d30a4e01b401a40378bce160c324804d006e179c0e085830c4601d47b98429003a1e0c003915f235e1c7c02085d90c9a22dc46a9339149101d60138f73012a120c2c185e7130601bc32281c10f061fac214801d000e46bc98a85270fa6009c06f83c521be05ec03640718c46290c5d0870706664c3a01bc03700e201ce22c925080e3004c21083c5038200dc2f394cb21be05ec013801d0b063dcc32280070f06260c241944101be1fac83d852d0a4e01b6038820307ce0332034c1f519d201a458a401997562e745e8832d0031019631a935480bf02a402f4027803a01cc01383fb00da01945e44073979201b6002801d00da0fec009950480e3160c8e585e70052260c04c819923e901b600e804280d7179c2c1803480cb004c6c140278f82009a030cff1213e1412021c36f179100c601880431d2a0aac7a1405f834a2a4a02eccab00863d0a013c649004d011e736858d1ca5010e01882a7054a3a82020c5490abe294a01dcc990ece328a01bc6490bce160c3e18035838219143c18471090500b636e804306ad004e01a81f7005a004c0178625006e00ec6448c670ef2176496788b5112219dc02083cf003a1a1c3c4806d14d21afc643823d068a0274047807126a10106016803b006a0074023403b806e00d40168064806f00bc0168c490c92014c2c1802d006a00dc2f3804d03ee004c6ba8687152900de00e802d166206bc9228d34806b355c016c01d00261d9c696835b003a42fa009c0131aae1d9c030801380d600742c8805300821d9c00e80530c6a00d401d859f211600b4009908b005e189402e88ab116240fc8f38037057501768398d8a802700bc02986350c8a001c112908b0f2207d43128639085246bc69588ab0ab6175c45888b3116a20a407a805f00e6217c0098815110a05f492c859b01a211ac23f84550b721a3c214864521be4f84160835300ba1ae41f2868304a64c7c37387551086414424886c3094d00b63b38db1005a2d0201dc02f187600bc624803b0082014a01dc01d006a014c31a802f21161d9c629803b15f900b614c802d116900d62ec8075298e22cc40a803500a6179c7fb920c80eb01d401a802f18e600bc02985e7211e066c3b38c4e80eb014c01a85d90c4a531c45988150c6a51ec05b406b8bb2531c459881500a6179c3128ff720f9013603a87c28083179c2ec8072806b010401a8053009a00740fa863521160edc035404d806a2c9a020c02f006a31cc0178767003a313a01ac041006a014c84580530c6a0edc6b74041966200d603b85d9298e22c481f91e711663a9c40a885f03ee137c029858b0f2249643b3805f008200d43af8079231a05fc0c583e506c2214c82e804d29cd01e601a87911166) (q (ReplayFast.packedGroup 6 0x6c009802b005e015402d86450f36014c0188037007b115400140378c6a004c00e8005006e00a401385e5293500c60fa8625019e00c410785cd09e50086017805503ea18940298039037200ac003801307b600740e68393101a493c07e88b1116622d442a881511224274906820f155a05f40c080cf01b2034c01080171232245402b4021803a34b200bc013003a116422b81630006008402280168073001c00e8d24805700ac01c402f805e00745db403b887600e600e804a806b0bcc026402785e60182009c027002500ce17991b080630bcc06f402d85e613ba014c2f321f50066179809a802f0bcc49b40158616004a006c015010d00260138013014e001400c8345003a02741af8017089200641e7823d003a0034001800900c602748f8834506be182c013801303820d1c1f385290051002611e8019079e02748f8834506be182c013801306fe003401681c125860d1c2948009003602541f38421005300a40b9817506f21f0a014c015005203ac2ef402d80320dfc1a280428033006400e803a8033115c22a8018803f009c11380128033112414b8027010a00641518027012a00143e180350f360a3a00cc23d052e009c0428059000a02543e186dd06ae17b486a856f013e171c15e400f9e26150479e40098046000e0138009210e1bcc001801b003a006422c8027001d0026013801b003a002400cd0fb01ca4abc0294009804e00240018459001f019c0094009806600143e18027061e000c22c84570ce200741f580092882003c790801929a24ee4990816305c600c4536400f8036009c3798715089200143e18009242a16dc034801d0a52075a004c3eb004e0c3c224845700124f8417080188013007c22c84dd0892009c1f583f10de61c54350830f08ae006c034802d0032459c1b482e1209e0ecc80c80090b8a003c27f810923bd006600e8018805b009c00e8040803f112401383eb061e115c00e84ed05c2006615182d30075000e18a801d114a006c281845908ae009c00190871eba009c009801905ea3d5c3a48fb080333d043a48f428007085c0138095003a229400d850708b2115c0138013003e00642c18003012200f417a804680330054377801b0a12141c2818027003a000400c80c1040200b4024808725cd00b600d850912e2014a00fc0271cae004a00dc45700721164013801d00b243ec002801300de01b47f784ef005a0a141e7801b0016007c02f80a326a1017e02f857d1f760c1477c402d804e00e422c8013001601b402c81cd003a0874013802c80e3070c7ae406d88ae00e422c8063004e0164009809500160c341f5845500da0e147b4406f804e116400e805904ea003c13b866900720294009406b9e620e147e6404d803a0a5201cc459009a01aa00fc02700721c6a00dc059004e502400e80f701f2007c84a807f068e006a036cecd060a3caa035c4551ee9016602c8063809a1154013801d1a12018a02cc45500b1017622b8459004e0bbc009405988ae00ac026802700260be402c84591e7901661f5805904f201747df83071ddd0176180854c80b315841c0405185aa170409c83831dc90136013871880030134000893e809b266c22c8457004e004c12d825705de19f433780270e29012e12a8bb68037096400b828c801b006c044800d03cd010e1e7809d08f2005e11e8027079e0d14305809d001a010c7aa93bf295d003600a80170019010e16c94b105a100de22b8021804e004c22c82268033135c378850a80272ea40098ba90032218c000937b19dd00665d4800119de001c0834013805e041a008c3831e79001e00380130095001e22a80531ee61e0c22c80070032009c0088cfb0f3651041fc8645084219241a380210b724f840d683e700f201d200ccf73003200d6035805280333dcc22b8459004e004467d944107f2006402140078022009c3248f7319f6001c026805308ae0f0c27582470f36510401383f90842014401b803506261a8c200405187861e0c322858300e601b2026cf7309d61924003824700220fe40218455004e33eca2083f906960066210802700ba013496b8018809b0bbc03d89c68087010c5d3400788ae001a020c529209d001e0088f730f065104026802719f6001c24183c50382010415980530bce116479b404d804e1c6437687150d4201940294007878a009c1fc834b000d012e0088bc8808700bc65a8c2925362c4a008c01103a5001ea2080070f061914013848306d207040138459026a01bc05e8091271d00de02580f6806b43ec1f593e10b320874016cfef05d9006604583128023007400c8011008500660138019005a0fe4026402d80320fe4009805921cd006601380371752115400c802b804e025200cc02d003200d40138649084200842d985b70b724f847b98007288200ac38c845907ce16c2020c45907ce0bba015c421035a01e2010c4590055006601b80190ece00845e64019806e188c01380410bca3dcca20871f0ece0062020cf7308ae51043228027026611640284037806a009c01b845900820f0c00984210c921f0c3228783000e510403885b927c206b41f3814b00ee009c03ac7190b6101c60098041005a00d4324802b804e10841e190df00e20d143e19441005643ec0308635071a0c4c1f591a307620acc0b14061a1f64212015c7c328821914013802b09ee) (ReplayFast.packedGroup 4 0x70046000400a84550006006c22c84570026001400b83ef07e200240488e6900190026001801e8003001c01184570026115400184590042013c01184570026007401484550006006c22c80050122005c00780330002002410081a3004e16cc00b8f7500160fc4006400f843a0194294400d804a3e12003c02308aa000c011845508b2004c003800d0056003a006c007002200342d840119ed20e14789400d87d60032002c023000a0074009845508ae005c01e801107d600ac00c824a8057005c1f58014802300f422a845900260014003801d002200b400c806b00560c1401f402b80563b32008c45500210016003801d0d3e1a6c01780050062008c0098449002e00541f58f2100a24f8413c8585017e0d8c0798009034500c622a8022800b001401884550f9500c634f866b003a00c47f6802300231164008800680631a7c0038f210cd600741bb83eb000a00543e5402f800a115c3e540278c6a009a015c3851de9005e0538016802b00f402e400d806a0052000c001001900860388f74802f004c049401180223da2003c005000e00746994007803a00ec694801d176e00bc02a81f50c4a014c01c81b9000e004c00e80210056002459f924f21ce538c45980fd102a11cc906820f167605f406780168057)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31383 : (runProg 6 (evenMask 217) (s31383,get4 s31383 0) p31383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h56 h58 h60 h64 h78 h87 h94 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u122 := (R u58 Z2946 58)
  have good : Claims4 f s31383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3415,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 Z663 109),Z4604,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u94 (R Z1566 u78 78) 94),(R Z5157 u78 78),(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨(R u45 Z2311 45),(R Z5730 u126 126),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z161,Z3652,Z161,Z161⟩,⟨(R Z957 u23 23),(R Z4811 u126 126),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1775,Z5277,Z1775,Z1775⟩,⟨(R u113 Z2519 113),Z6438,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z315,Z3880,Z315,Z315⟩,⟨Z1107,Z4927,Z1107,Z1107⟩,⟨Z1984,Z5434,Z1984,Z1984⟩,⟨Z2734,Z7027,Z2734,Z2734⟩⟩,⟨⟨Z470,(R (R Z4314 u23 23) u87 87),Z470,Z470⟩,⟨Z1315,(R Z5057 u78 78),Z1315,Z1315⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z5576 u23 23) u87 87),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u107 Z3042 107),(R Z7389 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3462,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z752,(R Z4733 u78 78),Z752,Z752⟩,⟨Z1599,Z5198,Z1599,Z1599⟩,⟨(R u45 Z2331 45),Z5796,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z186,Z3708,Z186,Z186⟩,⟨Z996,Z4831,Z996,Z996⟩,⟨Z1850,(R (R Z5334 u23 23) u87 87),Z1850,Z1850⟩,⟨(R u113 Z2554 113),(R Z6774 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z353,(R Z4052 u78 78),Z353,Z353⟩,⟨(R u94 Z1139 94),Z4965,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2028,Z5488,Z2028,Z2028⟩,⟨(R u56 Z2789 56),(R Z7192 u28 28),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4392 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1383 u28 28),(R Z5079 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2214 43),Z5609,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3153 u126 126),Z7479,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3519,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z822,(R Z4751 u78 78),Z822,Z822⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5227 u23 23) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5856,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3767,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1027,Z4859,Z1027,Z1027⟩,⟨Z1885,Z5364,Z1885,Z1885⟩,⟨(R u60 (R u56 Z2633 56) 60),Z6863,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z382,(R (R (R Z4136 u23 23) u78 78) u87 87),Z382,Z382⟩,⟨Z1239,Z4990,Z1239,Z1239⟩,⟨Z2053,(R (R Z5525 u23 23) u87 87),Z2053,Z2053⟩,⟨(R u56 Z2850 56),(R Z7301 u16 16),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u107 Z548 107),Z4435,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1442,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1442,Z1442⟩,⟨(R u107 Z2236 107),Z5638,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u128 Z3300 128),(R Z7649 u28 28),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z894,Z4775,Z894,Z894⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5248,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),(R Z6261 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z267,Z3858,Z267,Z267⟩,⟨(R Z1064 u23 23),(R Z4904 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1953,(R Z5406 u126 126),Z1953,Z1953⟩,⟨Z2681,Z6933,Z2681,Z2681⟩⟩,⟨⟨Z399,Z4208,Z399,Z399⟩,⟨Z1278,Z5014,Z1278,Z1278⟩,⟨Z2076,(R (R Z5546 u23 23) u87 87),Z2076,Z2076⟩,⟨(R u60 (R u58 Z2950 58) 60),(R Z7337 u16 16),(R u60 (R u58 Z2950 58) 60),(R u60 (R u58 Z2950 58) 60)⟩⟩,⟨⟨Z605,(R Z4505 u126 126),Z605,Z605⟩,⟨(R Z1489 u30 30),(R Z5129 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z5685 u126 126),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3337,Z7797,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3433,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z692 u16 16) u30 30),(R Z4642 u126 126),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R u94 (R Z1571 u78 78) 94) u126 126),(R Z5166 u78 78),(R (R u94 (R Z1571 u78 78) 94) u126 126),(R (R u94 (R Z1571 u78 78) 94) u126 126)⟩,⟨(R u109 Z2315 109),(R Z5741 u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z172,Z3658,Z172,Z172⟩,⟨Z970,(R (R Z4815 u23 23) u87 87),Z970,Z970⟩,⟨Z1781,(R Z5290 u126 126),Z1781,Z1781⟩,⟨(R u58 (R u49 Z2524 49) 58),Z6673,(R u58 (R u49 Z2524 49) 58),(R u58 (R u49 Z2524 49) 58)⟩⟩,⟨⟨Z330,Z3884,Z330,Z330⟩,⟨(R u94 Z1123 94),(R Z4935 u126 126),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨Z1989,(R Z5441 u126 126),Z1989,Z1989⟩,⟨(R u56 Z2750 56),(R Z7063 u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z478,Z4326,Z478,Z478⟩,⟨(R u94 Z1334 94),(R Z5061 u78 78),(R u94 Z1334 94),(R u94 Z1334 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5587,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),Z7406,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z773,(R (R Z4737 u23 23) u87 87),Z773,Z773⟩,⟨Z1605,(R Z5206 u126 126),Z1605,Z1605⟩,⟨(R u45 Z2336 45),(R Z5805 u126 126),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z190,Z3733,Z190,Z190⟩,⟨Z1005,Z4839,Z1005,Z1005⟩,⟨Z1859,Z5342,Z1859,Z1859⟩,⟨(R u49 Z2576 49),Z6788,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z359,Z4076,Z359,Z359⟩,⟨Z1201,(R (R Z4969 u23 23) u87 87),Z1201,Z1201⟩,⟨Z2035,(R (R Z5511 u23 23) u87 87),Z2035,Z2035⟩,⟨Z2827,Z7223,Z2827,Z2827⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4399 u23 23) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1388,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1388,Z1388⟩,⟨(R u43 Z2222 43),Z5617,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3232 u64 64),(R Z7526 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3546,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z826 u78 78),(R Z4755 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u128 (R u94 Z1655 94) 128),(R (R (R Z5233 u23 23) u87 87) u126 126),(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨Z2435,Z6008,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z237 65),Z3810,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1031,Z4870,Z1031,Z1031⟩,⟨Z1889,Z5374,Z1889,Z1889⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6874,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z386,(R Z4160 u78 78),Z386,Z386⟩,⟨(R (R Z1249 u87 87) u120 120),Z4994,(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u56 Z2057 56),(R (R Z5531 u23 23) u87 87),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2859 56),(R Z7308 u16 16),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u107 Z557 107),Z4445,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1450,(R (R (R (R Z5113 u23 23) u78 78) u87 87) u126 126),Z1450,Z1450⟩,⟨(R u107 Z2240 107),(R Z5652 u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u128 (R (R Z3315 u120 120) u124 124) 128),Z7674,(R u128 (R (R Z3315 u120 120) u124 124) 128),(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z907,(R Z4782 u126 126),Z907,Z907⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5258,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2507 113),(R Z6280 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z276,Z3862,Z276,Z276⟩,⟨(R Z1089 u87 87),(R Z4908 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1962,(R (R Z5418 u23 23) u87 87),Z1962,Z1962⟩,⟨(R u49 Z2694 49),Z6959,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z403,Z4229,Z403,Z403⟩,⟨Z1286,Z5021,Z1286,Z1286⟩,⟨Z2082,(R (R Z5552 u23 23) u87 87),Z2082,Z2082⟩,⟨(R u60 (R u58 Z2960 58) 60),(R (R Z7343 u16 16) u28 28),(R u60 (R u58 Z2960 58) 60),(R u60 (R u58 Z2960 58) 60)⟩⟩,⟨⟨Z613,Z4532,Z613,Z613⟩,⟨(R u94 Z1495 94),(R Z5137 u78 78),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u107 Z2273 107),Z5697,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3357,Z7833,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3439,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z696 u30 30),(R Z4685 u126 126),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1576,(R (R Z5176 u78 78) u126 126),Z1576,Z1576⟩,⟨(R u109 Z2322 109),(R Z5759 u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z177,Z3672,Z177,Z177⟩,⟨(R Z985 u87 87),(R (R Z4820 u23 23) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u43 Z1792 43),Z5302,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2528 49),Z6742,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z341,(R Z3980 u78 78),Z341,Z341⟩,⟨(R u94 Z1129 94),Z4947,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z1993,Z5446,Z1993,Z1993⟩,⟨Z2779,(R Z7175 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z488,Z4346,Z488,Z488⟩,⟨(R u94 Z1339 94),(R Z5065 u78 78),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨Z2199,Z5592,Z2199,Z2199⟩,⟨(R u45 Z3115 45),(R Z7424 u28 28),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z808,Z4741,Z808,Z808⟩,⟨Z1614,Z5213,Z1614,Z1614⟩,⟨(R u109 Z2356 109),(R Z5821 u126 126),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3758,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1017,(R Z4847 u126 126),Z1017,Z1017⟩,⟨Z1864,Z5346,Z1864,Z1864⟩,⟨(R u113 Z2603 113),Z6812,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z369,Z4092,Z369,Z369⟩,⟨(R u56 Z1216 56),(R (R (R Z4977 u23 23) u87 87) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2044,(R (R Z5515 u23 23) u87 87),Z2044,Z2044⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7253 u28 28),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4413 u23 23) u87 87) u126 126),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1407,(R Z5094 u78 78),Z1407,Z1407⟩,⟨(R u107 Z2226 107),Z5624,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3237,(R Z7592 u28 28),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3559,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4759 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u94 Z1662 94),Z5237,(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6118,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z249,Z3827,Z249,Z249⟩,⟨Z1036,Z4877,Z1036,Z1036⟩,⟨(R u45 Z1904 45),Z5385,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2664,(R Z6918 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z390,(R (R Z4182 u78 78) u126 126),Z390,Z390⟩,⟨(R Z1253 u120 120),Z5002,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2062,(R (R Z5535 u23 23) u87 87),Z2062,Z2062⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7321 u16 16),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4450,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1460,(R Z5118 u78 78),Z1460,Z1460⟩,⟨(R u43 Z2244 43),Z5657,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3320,(R Z7743 u28 28),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z139,Z3620,Z139,Z139⟩,⟨Z923,(R Z4797 u126 126),Z923,Z923⟩,⟨Z1755,Z5263,Z1755,Z1755⟩,⟨(R u113 Z2511 113),Z6402,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z289,Z3868,Z289,Z289⟩,⟨(R Z1094 u87 87),(R Z4912 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1968,(R (R Z5422 u23 23) u87 87),Z1968,Z1968⟩,⟨(R u113 Z2713 113),Z6977,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4262,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1296,(R Z5034 u126 126),Z1296,Z1296⟩,⟨Z2090,(R (R Z5560 u23 23) u87 87),Z2090,Z2090⟩,⟨(R u58 Z2971 58),(R (R Z7356 u16 16) u28 28),(R u58 Z2971 58),(R u58 Z2971 58)⟩⟩,⟨⟨Z617,(R Z4548 u126 126),Z617,Z617⟩,⟨(R u94 Z1501 94),(R Z5141 u78 78),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u45 Z2299 45),Z5709,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z747 u16 16),Z4692,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1584,(R (R Z5192 u78 78) u126 126),Z1584,Z1584⟩,⟨(R u109 Z2326 109),Z5789,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z181,Z3680,Z181,Z181⟩,⟨Z990,Z4827,Z990,Z990⟩,⟨(R u107 Z1828 107),(R (R Z5327 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),(R Z6766 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3999,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u94 Z1135 94),Z4957,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2018,Z5473,Z2018,Z2018⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7184 u16 16),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z500,(R (R Z4380 u23 23) u87 87),Z500,Z500⟩,⟨(R u94 Z1350 94),(R Z5072 u78 78),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R Z2205 u122 122),Z5600,(R Z2205 u122 122),(R Z2205 u122 122)⟩,⟨(R u109 Z3145 109),(R Z7445 u28 28),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z812,Z4745,Z812,Z812⟩,⟨(R Z1624 u87 87),(R (R Z5223 u23 23) u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5841 u126 126),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3762,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1023,Z4853,Z1023,Z1023⟩,⟨Z1876,Z5358,Z1876,Z1876⟩,⟨(R u113 Z2614 113),Z6833,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4122 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 Z1220 56),Z4981,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2049,(R (R Z5521 u23 23) u87 87),Z2049,Z2049⟩,⟨(R u56 Z2843 56),(R Z7294 u16 16),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u43 Z531 43),Z4424,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1411,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1411,Z1411⟩,⟨(R u107 Z2230 107),Z5631,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u128 Z3242 128),(R Z7644 u28 28),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4771,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u128 (R u94 Z1667 94) 128),Z5241,(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R u128 Z2478 128),(R Z6242 u16 16),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z261,Z3831,Z261,Z261⟩,⟨Z1040,(R Z4887 u126 126),Z1040,Z1040⟩,⟨(R u109 Z1925 109),(R Z5395 u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2677 u120 120),(R Z6925 u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z395,(R (R Z4200 u23 23) u87 87),Z395,Z395⟩,⟨Z1261,Z5007,Z1261,Z1261⟩,⟨(R u56 Z2066 56),(R (R Z5542 u23 23) u87 87),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u113 Z2934 113),(R Z7327 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z592,(R Z4464 u126 126),Z592,Z592⟩,⟨(R Z1465 u124 124),(R (R Z5125 u78 78) u126 126),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z5670 u126 126),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3325,(R Z7755 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z152,Z3637,Z152,Z152⟩,⟨Z932,Z4802,Z932,Z932⟩,⟨Z1770,Z5270,Z1770,Z1770⟩,⟨(R u113 Z2515 113),Z6422,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3876,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1099,(R (R Z4919 u78 78) u126 126),Z1099,Z1099⟩,⟨Z1979,(R (R Z5426 u23 23) u87 87),Z1979,Z1979⟩,⟨(R u113 Z2720 113),(R Z6995 u28 28),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4294,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1304,(R Z5045 u126 126),Z1304,Z1304⟩,⟨(R Z2099 u120 120),(R (R Z5567 u23 23) u87 87),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z7373 u16 16),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u45 Z634 45),Z4572,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u94 Z1546 94),(R Z5148 u78 78),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u45 Z2306 45),Z5720,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 Z664 109),(R Z4616 u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R u94 (R Z1568 u78 78) 94) u126 126),(R Z5158 u78 78),(R (R u94 (R Z1568 u78 78) 94) u126 126),(R (R u94 (R Z1568 u78 78) 94) u126 126)⟩,⟨(R u45 Z2312 45),Z5732,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z162,Z3653,Z162,Z162⟩,⟨(R Z958 u23 23),Z4812,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1778,Z5278,Z1778,Z1778⟩,⟨(R u113 Z2521 113),Z6470,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z318,Z3881,Z318,Z318⟩,⟨Z1108,Z4928,Z1108,Z1108⟩,⟨Z1985,Z5435,Z1985,Z1985⟩,⟨(R u56 Z2736 56),(R Z7053 u16 16),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z471,(R (R Z4315 u23 23) u87 87),Z471,Z471⟩,⟨(R u58 Z1316 58),(R Z5058 u78 78),(R u58 Z1316 58),(R u58 Z1316 58)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z5579 u23 23) u87 87) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3044 107),(R Z7392 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3463,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z758,Z4734,Z758,Z758⟩,⟨Z1601,Z5199,Z1601,Z1601⟩,⟨(R u45 Z2332 45),Z5797,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z187,Z3716,Z187,Z187⟩,⟨Z999,Z4832,Z999,Z999⟩,⟨Z1853,(R (R (R Z5338 u23 23) u87 87) u126 126),Z1853,Z1853⟩,⟨(R u113 Z2555 113),Z6779,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z354,Z4061,Z354,Z354⟩,⟨Z1140,(R (R Z4966 u23 23) u87 87),Z1140,Z1140⟩,⟨Z2029,Z5498,Z2029,Z2029⟩,⟨(R u56 Z2793 56),Z7198,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4396 u23 23) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1384 u28 28),(R Z5082 u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2216 43),Z5610,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u58 Z3163 58),(R Z7502 u28 28),(R u58 Z3163 58),(R u58 Z3163 58)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3521,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z823,(R Z4752 u78 78),Z823,Z823⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5228 u23 23) u87 87),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5862 u126 126),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3769,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1028,Z4860,Z1028,Z1028⟩,⟨Z1886,Z5368,Z1886,Z1886⟩,⟨(R u60 Z2636 60),Z6869,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z383,(R Z4138 u78 78),Z383,Z383⟩,⟨Z1241,Z4991,Z1241,Z1241⟩,⟨Z2054,(R (R Z5526 u23 23) u87 87),Z2054,Z2054⟩,⟨(R u56 Z2852 56),(R Z7302 u16 16),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u107 Z551 107),Z4438,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1444,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1444,Z1444⟩,⟨(R u107 Z2237 107),(R Z5641 u126 126),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128),Z7662,(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128),(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z904,Z4776,Z904,Z904⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5249,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2499 49),(R Z6262 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z268,Z3859,Z268,Z268⟩,⟨(R Z1065 u23 23),(R Z4905 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1955,Z5407,Z1955,Z1955⟩,⟨(R u49 Z2682 49),Z6934,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z400,Z4214,Z400,Z400⟩,⟨Z1279,Z5015,Z1279,Z1279⟩,⟨Z2077,(R (R (R Z5549 u23 23) u87 87) u126 126),Z2077,Z2077⟩,⟨(R u60 (R u58 Z2957 58) 60),(R Z7338 u16 16),(R u60 (R u58 Z2957 58) 60),(R u60 (R u58 Z2957 58) 60)⟩⟩,⟨⟨Z607,(R Z4508 u126 126),Z607,Z607⟩,⟨(R Z1490 u30 30),(R Z5130 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2269 107),Z5687,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3339,Z7808,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3434,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z693 u16 16),(R Z4644 u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1572,(R (R Z5170 u78 78) u126 126),Z1572,Z1572⟩,⟨(R u109 Z2316 109),(R Z5745 u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z173,Z3660,Z173,Z173⟩,⟨Z971,(R (R Z4816 u23 23) u87 87),Z971,Z971⟩,⟨Z1782,Z5292,Z1782,Z1782⟩,⟨(R u49 Z2525 49),(R Z6715 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z331,Z3885,Z331,Z331⟩,⟨(R u94 Z1126 94),Z4941,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z1990,Z5442,Z1990,Z1990⟩,⟨Z2754,(R Z7065 u16 16),Z2754,Z2754⟩⟩,⟨⟨Z483,Z4328,Z483,Z483⟩,⟨Z1335,(R Z5062 u78 78),Z1335,Z1335⟩,⟨Z2155,Z5589,Z2155,Z2155⟩,⟨Z3105,Z7411,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z35,Z35⟩,⟨Z774,Z4738,Z774,Z774⟩,⟨Z1608,Z5207,Z1608,Z1608⟩,⟨(R u45 Z2337 45),Z5806,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z191,Z3735,Z191,Z191⟩,⟨Z1008,Z4841,Z1008,Z1008⟩,⟨Z1861,Z5343,Z1861,Z1861⟩,⟨(R u49 Z2579 49),Z6794,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z360,Z4078,Z360,Z360⟩,⟨Z1212,(R (R Z4971 u23 23) u87 87),Z1212,Z1212⟩,⟨Z2038,(R (R Z5512 u23 23) u87 87),Z2038,Z2038⟩,⟨Z2830,(R Z7228 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z512,(R (R Z4400 u23 23) u87 87),Z512,Z512⟩,⟨Z1389,(R Z5089 u78 78),Z1389,Z1389⟩,⟨(R u43 Z2223 43),Z5618,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3234 u64 64),(R Z7527 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3553,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z827 u78 78),(R Z4756 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u128 Z1658 128),(R (R Z5234 u23 23) u87 87),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R Z2456 u64 64),Z6050,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u65 Z239 65),Z3817,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1032,Z4871,Z1032,Z1032⟩,⟨(R u45 Z1892 45),Z5377,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u60 (R u56 Z2646 56) 60),(R Z6885 u16 16),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z387,(R Z4166 u78 78),Z387,Z387⟩,⟨(R (R Z1250 u87 87) u120 120),Z4996,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u56 Z2059 56),(R (R Z5532 u23 23) u87 87),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7310 u16 16) u28 28),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u107 Z558 107),Z4446,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1451,(R Z5115 u78 78),Z1451,Z1451⟩,⟨(R u107 Z2241 107),Z5653,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128),Z7678,(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128),(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z908,(R (R Z4785 u23 23) u87 87),Z908,Z908⟩,⟨Z1731,Z5259,Z1731,Z1731⟩,⟨(R u113 Z2508 113),Z6298,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z277,Z3863,Z277,Z277⟩,⟨(R Z1090 u87 87),(R Z4909 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1964,(R (R Z5419 u23 23) u87 87),Z1964,Z1964⟩,⟨(R u49 Z2700 49),(R Z6961 u28 28),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z404,Z4231,Z404,Z404⟩,⟨Z1287,Z5023,Z1287,Z1287⟩,⟨Z2084,(R (R Z5553 u23 23) u87 87),Z2084,Z2084⟩,⟨(R u60 (R u58 Z2961 58) 60),(R Z7349 u16 16),(R u60 (R u58 Z2961 58) 60),(R u60 (R u58 Z2961 58) 60)⟩⟩,⟨⟨Z614,Z4534,Z614,Z614⟩,⟨(R u94 Z1497 94),(R Z5138 u78 78),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u107 Z2275 107),(R Z5700 u126 126),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z4686 u126 126),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1578,(R Z5177 u78 78),Z1578,Z1578⟩,⟨(R u109 Z2323 109),(R Z5766 u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z178,Z3674,Z178,Z178⟩,⟨Z986,(R (R Z4821 u23 23) u87 87),Z986,Z986⟩,⟨Z1807,(R Z5305 u126 126),Z1807,Z1807⟩,⟨(R u49 Z2529 49),Z6758,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z344,(R (R Z3996 u23 23) u87 87),Z344,Z344⟩,⟨(R u94 Z1130 94),(R Z4950 u126 126),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z1994,Z5448,Z1994,Z1994⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7178 u16 16) u28 28),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z489,Z4348,Z489,Z489⟩,⟨(R u94 Z1344 94),(R Z5066 u78 78),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R Z2202 u122 122),Z5593,(R Z2202 u122 122),(R Z2202 u122 122)⟩,⟨(R u45 Z3119 45),Z7429,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z809,Z4742,Z809,Z809⟩,⟨Z1617,Z5214,Z1617,Z1617⟩,⟨(R u109 Z2357 109),(R Z5826 u126 126),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3759,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1018,Z4849,Z1018,Z1018⟩,⟨Z1866,Z5347,Z1866,Z1866⟩,⟨(R u113 Z2604 113),Z6823,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z372,Z4100,Z372,Z372⟩,⟨(R u56 Z1217 56),(R (R Z4978 u23 23) u87 87),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2046,(R (R Z5516 u23 23) u87 87),Z2046,Z2046⟩,⟨(R (R Z2837 u87 87) u120 120),Z7279,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4414 u23 23) u87 87) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1408,(R Z5096 u78 78),Z1408,Z1408⟩,⟨(R u107 Z2227 107),Z5625,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u128 Z3238 128),(R Z7593 u28 28),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3560,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4761 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u94 Z1663 94),Z5238,(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6174,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z255,Z3828,Z255,Z255⟩,⟨Z1037,Z4878,Z1037,Z1037⟩,⟨Z1913,(R Z5388 u126 126),Z1913,Z1913⟩,⟨Z2670,(R Z6919 u16 16),Z2670,Z2670⟩⟩,⟨⟨Z391,(R (R Z4184 u78 78) u126 126),Z391,Z391⟩,⟨Z1254,Z5003,Z1254,Z1254⟩,⟨(R u56 Z2063 56),(R (R Z5536 u23 23) u87 87),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R (R u56 Z2866 56) u64 64),(R (R Z7322 u16 16) u28 28),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4452,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1461 u124 124),(R Z5119 u78 78),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z5661 u126 126),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3322,(R Z7744 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z141,Z3632,Z141,Z141⟩,⟨Z929,(R (R Z4799 u23 23) u87 87),Z929,Z929⟩,⟨Z1756,(R Z5266 u126 126),Z1756,Z1756⟩,⟨(R u113 Z2512 113),Z6406,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3873,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1095,(R Z4913 u78 78),Z1095,Z1095⟩,⟨Z1970,(R (R Z5423 u23 23) u87 87),Z1970,Z1970⟩,⟨(R u113 Z2714 113),Z6978,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4290,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1299,Z5036,Z1299,Z1299⟩,⟨Z2093,(R (R Z5561 u23 23) u87 87),Z2093,Z2093⟩,⟨Z2999,(R (R Z7357 u16 16) u28 28),Z2999,Z2999⟩⟩,⟨⟨Z618,Z4556,Z618,Z618⟩,⟨Z1506,(R Z5142 u78 78),Z1506,Z1506⟩,⟨(R u45 Z2300 45),(R Z5715 u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z748 u16 16),(R Z4704 u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1585,(R (R Z5194 u23 23) u87 87),Z1585,Z1585⟩,⟨(R u109 Z2327 109),Z5790,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z183,Z3683,Z183,Z183⟩,⟨Z992,Z4828,Z992,Z992⟩,⟨Z1833,(R (R Z5328 u23 23) u87 87),Z1833,Z1833⟩,⟨(R u113 Z2549 113),(R Z6767 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4010,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u94 Z1136 94),Z4958,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2020,Z5475,Z2020,Z2020⟩,⟨(R Z2785 u126 126),(R Z7185 u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z501,(R (R Z4382 u23 23) u87 87),Z501,Z501⟩,⟨(R Z1357 u122 122),(R (R (R Z5074 u23 23) u78 78) u87 87),(R Z1357 u122 122),(R Z1357 u122 122)⟩,⟨(R Z2206 u122 122),Z5601,(R Z2206 u122 122),(R Z2206 u122 122)⟩,⟨(R u109 Z3147 109),(R Z7447 u28 28),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z813,Z4746,Z813,Z813⟩,⟨Z1625,(R (R Z5224 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5842,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1024,Z4854,Z1024,Z1024⟩,⟨Z1877,(R Z5361 u126 126),Z1877,Z1877⟩,⟨(R u113 Z2616 113),(R Z6842 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4124 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u56 Z1221 56),Z4983,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2050,(R (R Z5522 u23 23) u87 87),Z2050,Z2050⟩,⟨(R u56 Z2844 56),(R Z7295 u16 16),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u107 Z542 107),Z4426,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1412,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1412,Z1412⟩,⟨(R u107 Z2232 107),Z5632,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u128 Z3244 128),(R Z7646 u28 28),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4772,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1668,Z5242,Z1668,Z1668⟩,⟨(R u128 Z2480 128),(R Z6244 u16 16),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z262,Z3832,Z262,Z262⟩,⟨Z1041,(R Z4892 u126 126),Z1041,Z1041⟩,⟨(R u109 Z1931 109),(R Z5401 u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2678 u124 124),(R Z6926 u16 16),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z396,Z4205,Z396,Z396⟩,⟨Z1266,(R Z5010 u126 126),Z1266,Z1266⟩,⟨Z2067,(R (R Z5543 u23 23) u87 87),Z2067,Z2067⟩,⟨(R u113 Z2937 113),(R Z7328 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z594,Z4480,Z594,Z594⟩,⟨Z1466,(R Z5126 u78 78),Z1466,Z1466⟩,⟨(R u43 Z2249 43),Z5674,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3326,(R Z7759 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z158,Z3639,Z158,Z158⟩,⟨Z933,Z4804,Z933,Z933⟩,⟨Z1771,Z5271,Z1771,Z1771⟩,⟨(R u113 Z2516 113),Z6426,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3877,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1101,(R (R Z4923 u23 23) u87 87),Z1101,Z1101⟩,⟨Z1981,(R (R (R Z5429 u23 23) u87 87) u126 126),Z1981,Z1981⟩,⟨(R u113 Z2725 113),(R Z6996 u28 28),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z455,Z4295,Z455,Z455⟩,⟨Z1305,Z5046,Z1305,Z1305⟩,⟨(R Z2100 u120 120),(R (R (R Z5570 u23 23) u87 87) u126 126),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u43 Z3018 43),(R Z7383 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4582 u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u94 Z1547 94),(R Z5149 u78 78),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u45 Z2307 45),(R Z5723 u126 126),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3418,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z665 u78 78),Z4620,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u126 126),(R Z5159 u78 78),(R (R u94 (R Z1569 u78 78) 94) u126 126),(R (R u94 (R Z1569 u78 78) 94) u126 126)⟩,⟨(R u109 Z2313 109),Z5733,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z164,Z3654,Z164,Z164⟩,⟨(R Z959 u23 23),(R (R Z4813 u23 23) u87 87),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1779,Z5279,Z1779,Z1779⟩,⟨Z2522,(R Z6554 u28 28),Z2522,Z2522⟩⟩,⟨⟨(R Z323 u23 23),Z3882,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1111,Z4929,Z1111,Z1111⟩,⟨Z1987,Z5436,Z1987,Z1987⟩,⟨(R u56 Z2748 56),(R Z7056 u16 16),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z472,(R (R Z4316 u23 23) u87 87),Z472,Z472⟩,⟨(R u58 Z1317 58),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u58 Z1317 58),(R u58 Z1317 58)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5580 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3045 107),Z7399,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3464,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z764,Z4735,Z764,Z764⟩,⟨Z1602,Z5202,Z1602,Z1602⟩,⟨(R u45 Z2333 45),(R Z5800 u126 126),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z188,Z3719,Z188,Z188⟩,⟨Z1001,(R Z4836 u126 126),Z1001,Z1001⟩,⟨Z1856,Z5340,Z1856,Z1856⟩,⟨(R u113 Z2558 113),Z6781,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z356,Z4064,Z356,Z356⟩,⟨(R u94 Z1141 94),(R (R Z4967 u23 23) u87 87),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2032,(R (R Z5509 u23 23) u87 87),Z2032,Z2032⟩,⟨(R u56 Z2795 56),Z7215,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z509,(R (R Z4397 u23 23) u87 87),Z509,Z509⟩,⟨(R Z1385 u28 28),(R Z5083 u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2217 43),Z5611,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7507,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3524,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z824 u78 78),(R Z4753 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R Z5229 u23 23) u87 87),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5978,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3773,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1029,(R Z4866 u126 126),Z1029,Z1029⟩,⟨Z1887,(R Z5371 u126 126),Z1887,Z1887⟩,⟨(R u60 (R u56 Z2639 56) 60),Z6870,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z384,(R Z4142 u78 78),Z384,Z384⟩,⟨Z1244,Z4992,Z1244,Z1244⟩,⟨(R u56 Z2055 56),(R (R Z5527 u23 23) u87 87),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2853 56),(R Z7303 u16 16),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u107 Z554 107),Z4440,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1445,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1445,Z1445⟩,⟨(R u107 Z2238 107),Z5642,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128),Z7663,(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128),(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z905,Z4777,Z905,Z905⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5252,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6265 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z270,Z3860,Z270,Z270⟩,⟨Z1067,(R Z4906 u78 78),Z1067,Z1067⟩,⟨Z1956,(R Z5410 u126 126),Z1956,Z1956⟩,⟨(R u49 Z2687 49),(R Z6936 u28 28),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z401,Z4217,Z401,Z401⟩,⟨Z1281,(R Z5019 u126 126),Z1281,Z1281⟩,⟨Z2079,(R (R Z5550 u23 23) u87 87),Z2079,Z2079⟩,⟨(R u60 (R u58 Z2958 58) 60),(R Z7339 u16 16),(R u60 (R u58 Z2958 58) 60),(R u60 (R u58 Z2958 58) 60)⟩⟩,⟨⟨Z608,Z4518,Z608,Z608⟩,⟨(R Z1491 u30 30),(R Z5132 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2270 107),(R Z5691 u126 126),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3351,Z7819,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3436,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z694 u16 16) u30 30),Z4674,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1573,(R Z5171 u78 78),Z1573,Z1573⟩,⟨(R u109 Z2317 109),(R Z5752 u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z175,Z3665,Z175,Z175⟩,⟨(R Z983 u87 87),(R (R Z4817 u23 23) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1784,(R Z5296 u126 126),Z1784,Z1784⟩,⟨(R u49 Z2526 49),Z6725,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z333,Z3886,Z333,Z333⟩,⟨Z1127,Z4943,Z1127,Z1127⟩,⟨Z1991,Z5443,Z1991,Z1991⟩,⟨Z2759,(R Z7108 u28 28),Z2759,Z2759⟩⟩,⟨⟨Z484,Z4338,Z484,Z484⟩,⟨Z1336,(R Z5063 u78 78),Z1336,Z1336⟩,⟨(R u58 Z2175 58),Z5590,(R u58 Z2175 58),(R u58 Z2175 58)⟩,⟨(R u45 Z3108 45),(R Z7413 u28 28),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z775,Z4739,Z775,Z775⟩,⟨Z1610,(R (R Z5208 u23 23) u87 87),Z1610,Z1610⟩,⟨(R u45 Z2338 45),(R Z5816 u126 126),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z192,Z3739,Z192,Z192⟩,⟨(R Z1014 u28 28),Z4843,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1862,Z5344,Z1862,Z1862⟩,⟨(R u49 Z2588 49),Z6800,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z365,Z4080,Z365,Z365⟩,⟨(R u56 Z1214 56),(R (R Z4973 u23 23) u87 87),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2041,(R (R Z5513 u23 23) u87 87),Z2041,Z2041⟩,⟨(R Z2834 u120 120),Z7234,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4402 u23 23) u87 87),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1390,(R Z5090 u78 78),Z1390,Z1390⟩,⟨(R u43 Z2224 43),Z5619,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3235 u64 64),(R Z7568 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3555,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z829 u78 78),(R Z4757 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1659,Z5235,Z1659,Z1659⟩,⟨(R Z2457 u16 16),Z6085,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z244,Z3823,Z244,Z244⟩,⟨Z1033,(R Z4874 u126 126),Z1033,Z1033⟩,⟨(R u45 Z1898 45),Z5382,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u56 Z2647 56),(R Z6907 u28 28),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z388,(R Z4168 u78 78),Z388,Z388⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5000 u126 126),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2060,(R (R Z5533 u23 23) u87 87),Z2060,Z2060⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z7316 u16 16),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z565,Z4447,Z565,Z565⟩,⟨Z1453,(R Z5116 u78 78),Z1453,Z1453⟩,⟨Z2242,Z5654,Z2242,Z2242⟩,⟨Z3317,(R Z7693 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z920,Z4786,Z920,Z920⟩,⟨Z1742,Z5260,Z1742,Z1742⟩,⟨(R u113 Z2509 113),Z6322,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z285,Z3864,Z285,Z285⟩,⟨(R Z1091 u87 87),(R Z4910 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1965,(R (R Z5420 u23 23) u87 87),Z1965,Z1965⟩,⟨(R u113 Z2708 113),Z6967,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z405,Z4236,Z405,Z405⟩,⟨Z1292,(R Z5027 u126 126),Z1292,Z1292⟩,⟨Z2086,(R (R Z5554 u23 23) u87 87),Z2086,Z2086⟩,⟨(R u60 (R u58 Z2962 58) 60),(R (R Z7354 u16 16) u28 28),(R u60 (R u58 Z2962 58) 60),(R u60 (R u58 Z2962 58) 60)⟩⟩,⟨⟨Z615,Z4536,Z615,Z615⟩,⟨(R u94 Z1498 94),(R Z5139 u78 78),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u107 Z2277 107),(R Z5707 u126 126),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z724,(R Z4687 u126 126),Z724,Z724⟩,⟨Z1579,(R (R Z5181 u78 78) u126 126),Z1579,Z1579⟩,⟨(R u109 Z2324 109),(R Z5772 u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z179,Z3675,Z179,Z179⟩,⟨(R Z988 u87 87),(R (R (R Z4824 u23 23) u87 87) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1815 107),(R Z5312 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u58 (R u49 Z2530 49) 58),(R Z6764 u16 16),(R u58 (R u49 Z2530 49) 58),(R u58 (R u49 Z2530 49) 58)⟩⟩,⟨⟨(R Z347 u87 87),Z3997,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1131,(R (R Z4952 u23 23) u87 87),Z1131,Z1131⟩,⟨Z1995,Z5449,Z1995,Z1995⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7181 u16 16),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z495,(R (R Z4372 u23 23) u87 87),Z495,Z495⟩,⟨(R u94 Z1345 94),(R Z5067 u78 78),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2203,(R Z5596 u126 126),Z2203,Z2203⟩,⟨(R u45 Z3121 45),Z7430,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z810,Z4743,Z810,Z810⟩,⟨(R Z1619 u87 87),Z5217,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2360 109),(R Z5830 u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3760,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1020,Z4850,Z1020,Z1020⟩,⟨Z1867,(R Z5350 u126 126),Z1867,Z1867⟩,⟨(R u113 Z2605 113),Z6824,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4114 u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1218,Z4979,Z1218,Z1218⟩,⟨Z2047,(R (R (R Z5519 u23 23) u87 87) u126 126),Z2047,Z2047⟩,⟨(R (R Z2838 u87 87) u120 120),Z7280,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z525 43),(R (R (R Z4416 u23 23) u87 87) u126 126),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1409,(R Z5101 u78 78),Z1409,Z1409⟩,⟨(R u107 Z2228 107),Z5626,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u128 Z3239 128),(R Z7633 u28 28),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨Z87,Z3572,Z87,Z87⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4766 u78 78) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u128 (R u94 Z1664 94) 128),Z5239,(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,⟨(R u128 Z2475 128),Z6182,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z256,Z3829,Z256,Z256⟩,⟨Z1038,(R Z4881 u126 126),Z1038,Z1038⟩,⟨(R u109 Z1918 109),Z5389,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6920 u16 16),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z392,(R Z4188 u78 78),Z392,Z392⟩,⟨Z1255,Z5004,Z1255,Z1255⟩,⟨Z2064,(R (R Z5537 u23 23) u87 87),Z2064,Z2064⟩,⟨Z2893,(R Z7325 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4461 u126 126),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1462 u124 124),(R Z5120 u78 78),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u43 Z2246 43),Z5663,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3323,(R Z7750 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z146,Z3633,Z146,Z146⟩,⟨Z930,Z4800,Z930,Z930⟩,⟨Z1768,Z5268,Z1768,Z1768⟩,⟨(R u113 Z2513 113),(R Z6410 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3874,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1096,(R Z4914 u78 78),Z1096,Z1096⟩,⟨Z1973,(R (R Z5424 u23 23) u87 87),Z1973,Z1973⟩,⟨(R u113 Z2718 113),(R Z6982 u28 28),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4292,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1301,(R Z5040 u126 126),Z1301,Z1301⟩,⟨(R Z2096 u120 120),(R (R (R Z5564 u23 23) u87 87) u126 126),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7358 u16 16) u28 28),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u45 Z622 45),Z4560,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1507,(R (R Z5146 u78 78) u126 126),Z1507,Z1507⟩,⟨(R u45 Z2301 45),Z5718,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3458,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z749 u16 16),(R Z4730 u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1588,Z5195,Z1588,Z1588⟩,⟨(R u109 Z2328 109),Z5791,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z184,Z3684,Z184,Z184⟩,⟨Z993,Z4829,Z993,Z993⟩,⟨Z1837,(R (R Z5329 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u113 Z2551 113),(R (R Z6769 u16 16) u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4020,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1137,Z4960,Z1137,Z1137⟩,⟨Z2021,Z5476,Z2021,Z2021⟩,⟨(R (R Z2786 u120 120) u126 126),Z7189,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z505,(R (R Z4384 u23 23) u87 87),Z505,Z505⟩,⟨Z1360,(R Z5075 u78 78),Z1360,Z1360⟩,⟨(R u43 Z2210 43),(R Z5606 u126 126),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u109 Z3150 109),(R Z7448 u28 28),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3515,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z820,(R Z4749 u126 126),Z820,Z820⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z5225 u23 23) u87 87),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5852 u126 126),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3764,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1025,(R Z4857 u126 126),Z1025,Z1025⟩,⟨Z1879,Z5362,Z1879,Z1879⟩,⟨(R u113 Z2617 113),(R Z6843 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z380,(R Z4126 u78 78),Z380,Z380⟩,⟨(R Z1222 u23 23),Z4985,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2051,(R (R Z5523 u23 23) u87 87),Z2051,Z2051⟩,⟨(R u56 Z2846 56),(R (R Z7297 u16 16) u28 28),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u107 Z545 107),Z4429,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1440,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1440,Z1440⟩,⟨(R u107 Z2233 107),(R Z5636 u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u128 Z3246 128),(R Z7647 u28 28),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3579,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4773,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u128 Z1669 128),(R Z5245 u126 126),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u128 Z2481 128),(R Z6248 u16 16),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z263,Z3848,Z263,Z263⟩,⟨Z1042,(R Z4896 u126 126),Z1042,Z1042⟩,⟨Z1939,Z5402,Z1939,Z1939⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6927 u16 16),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z397,Z4206,Z397,Z397⟩,⟨Z1267,Z5012,Z1267,Z1267⟩,⟨(R u56 Z2068 56),(R (R Z5544 u23 23) u87 87),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z2942 u122 122),(R (R Z7333 u16 16) u28 28),(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨Z602,Z4492,Z602,Z602⟩,⟨Z1477,(R Z5127 u78 78),Z1477,Z1477⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z5678 u126 126),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3327,(R Z7760 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z159,Z3641,Z159,Z159⟩,⟨Z934,Z4805,Z934,Z934⟩,⟨Z1772,(R Z5275 u126 126),Z1772,Z1772⟩,⟨(R u113 Z2517 113),Z6430,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z300,Z3878,Z300,Z300⟩,⟨Z1102,Z4924,Z1102,Z1102⟩,⟨Z1982,(R (R Z5430 u23 23) u87 87),Z1982,Z1982⟩,⟨(R u113 Z2726 113),(R Z6997 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z459,(R Z4306 u126 126),Z459,Z459⟩,⟨Z1306,(R Z5049 u126 126),Z1306,Z1306⟩,⟨(R Z2101 u120 120),(R (R Z5572 u23 23) u87 87),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u107 Z3037 107),(R Z7384 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4584 u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u94 Z1550 94),(R Z5151 u78 78),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u45 Z2309 45),Z5726,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3432,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z676,Z4628,Z676,Z676⟩,⟨(R (R u94 (R Z1570 u78 78) 94) u126 126),(R (R Z5163 u78 78) u126 126),(R (R u94 (R Z1570 u78 78) 94) u126 126),(R (R u94 (R Z1570 u78 78) 94) u126 126)⟩,⟨(R u109 Z2314 109),(R Z5736 u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z165,Z3656,Z165,Z165⟩,⟨Z960,(R (R Z4814 u23 23) u87 87),Z960,Z960⟩,⟨Z1780,(R Z5283 u126 126),Z1780,Z1780⟩,⟨(R u49 Z2523 49),Z6657,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z328,Z3883,Z328,Z328⟩,⟨Z1114,Z4931,Z1114,Z1114⟩,⟨Z1988,Z5437,Z1988,Z1988⟩,⟨(R u56 Z2749 56),(R (R Z7058 u16 16) u28 28),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z476,Z4321,Z476,Z476⟩,⟨(R u58 Z1327 58),(R Z5060 u78 78),(R u58 Z1327 58),(R u58 Z1327 58)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z5586 u23 23) u87 87) u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z3047 u124 124),(R Z7401 u28 28),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z772,Z4736,Z772,Z772⟩,⟨Z1604,Z5203,Z1604,Z1604⟩,⟨(R u45 Z2334 45),Z5802,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z189,Z3722,Z189,Z189⟩,⟨Z1002,Z4837,Z1002,Z1002⟩,⟨Z1858,Z5341,Z1858,Z1858⟩,⟨Z2575,Z6787,Z2575,Z2575⟩⟩,⟨⟨Z357,(R (R Z4068 u23 23) u87 87),Z357,Z357⟩,⟨Z1144,(R (R Z4968 u23 23) u87 87),Z1144,Z1144⟩,⟨Z2034,(R (R Z5510 u23 23) u87 87),Z2034,Z2034⟩,⟨Z2804,(R Z7217 u28 28),Z2804,Z2804⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4398 u23 23) u87 87),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1387,(R (R Z5086 u78 78) u126 126),Z1387,Z1387⟩,⟨(R u43 Z2218 43),(R Z5615 u126 126),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3211,Z7508,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3525,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z825 u78 78),(R (R (R Z4754 u23 23) u78 78) u87 87),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u94 Z1652 94),(R (R Z5230 u23 23) u87 87),(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6006,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3774,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1030,Z4868,Z1030,Z1030⟩,⟨Z1888,Z5373,Z1888,Z1888⟩,⟨(R u56 Z2640 56),Z6871,(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨Z385,(R Z4144 u78 78),Z385,Z385⟩,⟨(R Z1248 u87 87),Z4993,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2056,(R (R (R Z5530 u23 23) u87 87) u126 126),Z2056,Z2056⟩,⟨(R u56 Z2856 56),(R Z7307 u16 16),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u107 Z556 107),Z4442,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1447,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1447,Z1447⟩,⟨(R u107 Z2239 107),(R Z5645 u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u128 (R (R Z3313 u124 124) u126 126) 128),Z7673,(R u128 (R (R Z3313 u124 124) u126 126) 128),(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z906,Z4779,Z906,Z906⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5256 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2506 113),(R Z6273 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z272,Z3861,Z272,Z272⟩,⟨Z1076,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1076,Z1076⟩,⟨Z1959,(R Z5417 u126 126),Z1959,Z1959⟩,⟨(R u49 Z2688 49),Z6942,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z402,Z4219,Z402,Z402⟩,⟨Z1283,Z5020,Z1283,Z1283⟩,⟨Z2080,(R (R Z5551 u23 23) u87 87),Z2080,Z2080⟩,⟨(R u60 (R u58 Z2959 58) 60),(R Z7340 u16 16),(R u60 (R u58 Z2959 58) 60),(R u60 (R u58 Z2959 58) 60)⟩⟩,⟨⟨Z612,Z4520,Z612,Z612⟩,⟨(R u94 Z1494 94),(R (R Z5136 u78 78) u126 126),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u107 Z2272 107),(R Z5696 u126 126),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3352,Z7823,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3437,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z4676,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1575,(R Z5172 u78 78),Z1575,Z1575⟩,⟨(R u109 Z2319 109),Z5753,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z176,Z3671,Z176,Z176⟩,⟨(R Z984 u87 87),(R (R Z4818 u23 23) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u43 Z1789 43),(R Z5301 u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u58 (R u49 Z2527 49) 58),(R Z6732 u16 16),(R u58 (R u49 Z2527 49) 58),(R u58 (R u49 Z2527 49) 58)⟩⟩,⟨⟨Z335,Z3976,Z335,Z335⟩,⟨Z1128,Z4946,Z1128,Z1128⟩,⟨Z1992,Z5445,Z1992,Z1992⟩,⟨Z2770,(R Z7133 u28 28),Z2770,Z2770⟩⟩,⟨⟨Z485,Z4340,Z485,Z485⟩,⟨(R u94 Z1338 94),(R Z5064 u78 78),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨Z2177,Z5591,Z2177,Z2177⟩,⟨(R u45 Z3113 45),Z7419,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z776,Z4740,Z776,Z776⟩,⟨Z1611,Z5211,Z1611,Z1611⟩,⟨(R u45 Z2339 45),Z5818,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z193,Z3756,Z193,Z193⟩,⟨Z1016,Z4844,Z1016,Z1016⟩,⟨Z1863,Z5345,Z1863,Z1863⟩,⟨(R u113 Z2602 113),Z6801,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z366,Z4082,Z366,Z366⟩,⟨Z1215,(R (R Z4974 u23 23) u87 87),Z1215,Z1215⟩,⟨Z2043,(R (R Z5514 u23 23) u87 87),Z2043,Z2043⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7238 u28 28),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4404 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1397,(R Z5093 u78 78),Z1397,Z1397⟩,⟨(R u43 Z2225 43),(R Z5623 u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3236 u64 64),Z7574,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3557,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4758 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u128 Z1661 128),Z5236,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6086,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z247,Z3826,Z247,Z247⟩,⟨Z1035,Z4875,Z1035,Z1035⟩,⟨(R u45 Z1899 45),Z5384,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u60 Z2648 60),(R Z6917 u16 16),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z389,(R Z4172 u78 78),Z389,Z389⟩,⟨(R (R Z1252 u87 87) u120 120),Z5001,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u56 Z2061 56),(R (R Z5534 u23 23) u87 87),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7320 u16 16),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4448,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1456,(R Z5117 u78 78),Z1456,Z1456⟩,⟨(R u43 Z2243 43),Z5655,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3318,(R Z7742 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z921,Z4793,Z921,Z921⟩,⟨Z1754,Z5261,Z1754,Z1754⟩,⟨(R u113 Z2510 113),Z6350,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z286,Z3866,Z286,Z286⟩,⟨Z1093,(R Z4911 u78 78),Z1093,Z1093⟩,⟨Z1967,(R (R Z5421 u23 23) u87 87),Z1967,Z1967⟩,⟨(R u113 Z2712 113),(R Z6972 u28 28),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4260 u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1293,Z5029,Z1293,Z1293⟩,⟨Z2088,(R (R (R Z5557 u23 23) u87 87) u126 126),Z2088,Z2088⟩,⟨(R u58 Z2965 58),(R (R Z7355 u16 16) u28 28),(R u58 Z2965 58),(R u58 Z2965 58)⟩⟩,⟨⟨Z616,(R Z4546 u126 126),Z616,Z616⟩,⟨(R u94 Z1500 94),(R Z5140 u78 78),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R Z2294 u124 124),Z5708,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z746 u16 16),(R Z4688 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1582,(R Z5182 u78 78),Z1582,Z1582⟩,⟨(R u109 Z2325 109),(R Z5777 u126 126),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z180,Z3677,Z180,Z180⟩,⟨Z989,Z4826,Z989,Z989⟩,⟨(R u107 Z1819 107),(R (R Z5313 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u58 (R u49 Z2531 49) 58),(R Z6765 u16 16),(R u58 (R u49 Z2531 49) 58),(R u58 (R u49 Z2531 49) 58)⟩⟩,⟨⟨Z348,Z3998,Z348,Z348⟩,⟨(R u94 Z1132 94),Z4955,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2017,Z5459,Z2017,Z2017⟩,⟨(R Z2783 u120 120),(R Z7183 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z499,(R (R Z4376 u23 23) u87 87),Z499,Z499⟩,⟨Z1347,(R (R Z5071 u78 78) u126 126),Z1347,Z1347⟩,⟨(R Z2204 u122 122),Z5599,(R Z2204 u122 122),(R Z2204 u122 122)⟩,⟨(R u109 Z3143 109),(R Z7434 u28 28),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z811,Z4744,Z811,Z811⟩,⟨(R Z1620 u87 87),(R (R Z5222 u23 23) u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z5837 u126 126),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨(R u1 Z206 1),Z3761,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1021,Z4851,Z1021,Z1021⟩,⟨Z1875,Z5351,Z1875,Z1875⟩,⟨(R u113 Z2613 113),Z6825,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4116 u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1219 56),Z4980,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2048,(R (R Z5520 u23 23) u87 87),Z2048,Z2048⟩,⟨(R u56 Z2841 56),(R Z7293 u16 16),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4420 u23 23) u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1410,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1410,Z1410⟩,⟨(R u107 Z2229 107),(R Z5630 u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u128 Z3241 128),Z7639,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3574,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4770 u23 23) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u128 (R u94 Z1666 94) 128),Z5240,(R u128 (R u94 Z1666 94) 128),(R u128 (R u94 Z1666 94) 128)⟩,⟨(R u128 Z2477 128),(R Z6236 u16 16),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z258,Z3830,Z258,Z258⟩,⟨Z1039,Z4882,Z1039,Z1039⟩,⟨(R u109 Z1924 109),Z5391,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z6922 u16 16) u28 28),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z393,Z4190,Z393,Z393⟩,⟨Z1258,Z5005,Z1258,Z1258⟩,⟨(R u56 Z2065 56),(R (R (R Z5540 u23 23) u87 87) u126 126),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u58 (R u49 Z2902 49) 58),(R Z7326 u16 16),(R u58 (R u49 Z2902 49) 58),(R u58 (R u49 Z2902 49) 58)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4462 u126 126),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1464 u124 124),(R Z5121 u78 78),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2247 43),Z5664,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3324,(R Z7754 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z150,Z3635,Z150,Z150⟩,⟨Z931,Z4801,Z931,Z931⟩,⟨Z1769,Z5269,Z1769,Z1769⟩,⟨(R u113 Z2514 113),Z6418,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3875,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1098,(R Z4915 u78 78),Z1098,Z1098⟩,⟨Z1976,(R (R Z5425 u23 23) u87 87),Z1976,Z1976⟩,⟨(R u113 Z2719 113),(R Z6993 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4293,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1302,Z5042,Z1302,Z1302⟩,⟨(R Z2098 u120 120),(R (R Z5566 u23 23) u87 87),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R Z7359 u16 16) u28 28),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u45 Z628 45),Z4568,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1518,(R Z5147 u78 78),Z1518,Z1518⟩,⟨(R u45 Z2303 45),Z5719,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3460,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z750,(R Z4732 u126 126),Z750,Z750⟩,⟨Z1591,Z5197,Z1591,Z1591⟩,⟨(R u45 Z2330 45),(R Z5794 u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z185,Z3686,Z185,Z185⟩,⟨Z995,Z4830,Z995,Z995⟩,⟨Z1849,(R (R Z5331 u23 23) u87 87),Z1849,Z1849⟩,⟨(R u113 Z2552 113),(R Z6773 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4044 u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u94 Z1138 94),Z4961,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2022,Z5483,Z2022,Z2022⟩,⟨Z2787,Z7190,Z2787,Z2787⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4388 u23 23) u87 87),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1371,(R Z5077 u78 78),Z1371,Z1371⟩,⟨(R u43 Z2213 43),Z5608,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u109 Z3151 109),(R Z7449 u28 28),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z821,Z4750,Z821,Z821⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5226 u23 23) u87 87),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5855 u126 126),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3765,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1026,Z4858,Z1026,Z1026⟩,⟨Z1884,Z5363,Z1884,Z1884⟩,⟨Z2628,Z6857,Z2628,Z2628⟩⟩,⟨⟨Z381,(R (R (R Z4134 u23 23) u78 78) u87 87),Z381,Z381⟩,⟨Z1238,(R Z4989 u126 126),Z1238,Z1238⟩,⟨(R u56 Z2052 56),(R (R Z5524 u23 23) u87 87),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2847 56),(R Z7300 u16 16),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u107 Z547 107),Z4433,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1441,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1441,Z1441⟩,⟨(R u107 Z2234 107),Z5637,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3263,(R Z7648 u28 28),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z883,Z4774,Z883,Z883⟩,⟨(R u128 Z1670 128),Z5246,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨Z2483,(R (R Z6253 u16 16) u28 28),Z2483,Z2483⟩⟩,⟨⟨Z265,Z3854,Z265,Z265⟩,⟨(R Z1063 u23 23),(R Z4903 u126 126),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1943,Z5403,Z1943,Z1943⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6928 u16 16),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z398,Z4207,Z398,Z398⟩,⟨Z1275,Z5013,Z1275,Z1275⟩,⟨(R u56 Z2069 56),(R (R Z5545 u23 23) u87 87),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u60 (R u58 Z2947 58) 60),(R Z7336 u16 16),(R u60 (R u58 Z2947 58) 60),(R u60 (R u58 Z2947 58) 60)⟩⟩,⟨⟨Z603,Z4496,Z603,Z603⟩,⟨Z1479,(R Z5128 u78 78),Z1479,Z1479⟩,⟨(R u43 Z2251 43),Z5681,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3328,(R Z7763 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z160,Z3649,Z160,Z160⟩,⟨Z936,Z4808,Z936,Z936⟩,⟨Z1774,Z5276,Z1774,Z1774⟩,⟨(R u113 Z2518 113),Z6434,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z309,Z3879,Z309,Z309⟩,⟨Z1105,Z4926,Z1105,Z1105⟩,⟨Z1983,Z5432,Z1983,Z1983⟩,⟨Z2731,Z7023,Z2731,Z2731⟩⟩,⟨⟨Z460,(R (R Z4313 u23 23) u87 87),Z460,Z460⟩,⟨Z1307,(R Z5056 u126 126),Z1307,Z1307⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5575 u23 23) u87 87) u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3041 107),(R Z7388 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z660 109),Z4600,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u94 Z1556 94),(R (R Z5155 u78 78) u126 126),(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u45 Z2310 45),Z5727,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31383 ok31383)
