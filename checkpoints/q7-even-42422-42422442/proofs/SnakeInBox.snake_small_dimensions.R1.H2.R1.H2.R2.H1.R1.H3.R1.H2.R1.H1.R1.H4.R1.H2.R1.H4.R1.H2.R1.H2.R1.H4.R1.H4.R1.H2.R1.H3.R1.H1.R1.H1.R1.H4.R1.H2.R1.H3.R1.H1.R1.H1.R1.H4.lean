import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s30521 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 1008911880453030032) (lf 954868679756480540) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 15503843527) (lf 14966636582) (lf 15503843527) (lf 15503843527)) (lf 7449927751)) (node (node (lf 110511187370119) (lf 11544059948) (lf 110511187370119) (lf 110511187370119)) (node (lf 129205167038635) (lf 8264952085320225423400) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125297862) (lf 7010528434717234380808) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1941713)) (node (node (lf 10035389090457605750792) (lf 9297870661063897497616) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8929043885775664726162) (lf 112162266251316) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777875) (lf 11007164452) (lf 1777875) (lf 1777875)) (lf 1711436586065756252)) (node (node (lf 1261021641035644936) (lf 7379562404179991855128) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 138001528610987) (lf 138552156323916) (lf 138001528610987) (lf 138001528610987)) (node (lf 8389369885) (lf 114360350015526) (lf 8389369885) (lf 8389369885)) (lf 3408183))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 15033171996) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455614661) (lf 127558314950704) (lf 114912455614661) (lf 114912455614661)) (lf 15638257833)) (node (node (lf 1138699) (lf 1135014320695902262) (lf 1138699) (lf 1138699)) (node (lf 3288686631) (lf 7600959370658021179432) (lf 3288686631) (lf 3288686631)) (node (lf 12396576851988690042896) (lf 9002866866674037407752) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8389566549)) (node (node (lf 12013723795) (lf 7379562399781945344016) (lf 12013723795) (lf 12013723795)) (node (lf 12148056213) (lf 7600923349557583544374) (lf 12148056213) (lf 12148056213)) (node (lf 5973385289) (lf 107762877497392) (lf 5973385289) (lf 5973385289)) (lf 3326211)) (node (node (lf 1269787) (lf 819741997224149020) (lf 1269787) (lf 1269787)) (node (lf 34638576148511) (lf 1004410478170505224) (lf 34638576148511) (lf 34638576148511)) (node (lf 12986944728738600517712) (lf 129753781469226) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227973))) (node (node (node (lf 13221666949) (lf 954870333587488792) (lf 13221666949) (lf 13221666949)) (node (lf 127005875314855) (lf 7822230222052832739358) (lf 127005875314855) (lf 127005875314855)) (node (lf 7181279307) (lf 16376389748) (lf 7181279307) (lf 7181279307)) (lf 15772246187)) (node (node (lf 94567664795780) (lf 13423370312) (lf 94567664795780) (lf 94567664795780)) (node (lf 4228177935) (lf 7527109346167288709164) (lf 4228177935) (lf 4228177935)) (node (lf 14027432081) (lf 91268994875406) (lf 14027432081) (lf 14027432081)) (lf 1135041812513849524)) (node (node (lf 83418980840616371656237060) (lf 900803493189877784) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12819292327) (lf 9298167919530025418806) (lf 12819292327) (lf 12819292327)) (node (lf 761931) (lf 1044949473497514064) (lf 761931) (lf 761931)) (lf 3424537)) (node (node (lf 156136825397274) (lf 1008898681950502940) (lf 156136825397274) (lf 156136825397274)) (node (lf 21475369008) (lf 122606553661476) (lf 21475369008) (lf 21475369008)) (node (lf 1892547) (lf 1098982770468175920) (lf 1892547) (lf 1892547)) (lf 3375445))) (node (node (node (lf 7305658333200028598407) (lf 286748) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112224777) (lf 7600923336363444011038) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432133) (lf 10738532360) (lf 14027432133) (lf 14027432133)) (lf 16980484269)) (node (node (lf 113810124955787) (lf 16913031292) (lf 113810124955787) (lf 113810124955787)) (node (lf 11215908654132547092496) (lf 100067638165556) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 134704470204565) (lf 7674701296663068655630) (lf 134704470204565) (lf 134704470204565)) (lf 206715971502168)) (node (node (lf 2080579607) (lf 92369177608216) (lf 2080579607) (lf 2080579607)) (node (lf 12953493657) (lf 112163071557696) (lf 12953493657) (lf 12953493657)) (node (lf 2056403) (lf 107763145932836) (lf 2056403) (lf 2056403)) (lf 3178789)) (node (node (lf 8191210140627843104918) (lf 837769590141796380) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907840344261) (lf 129757338665068) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 134154378182736) (lf 7852564517) (lf 7852564517)) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 1351843) (lf 1008916274136809500) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 1071979318001647654) (lf 1646665) (lf 1646665)) (lf 15638257863)) (node (node (lf 92919001325701) (lf 819754092724666420) (lf 92919001325701) (lf 92919001325701)) (node (lf 8633913990596238000266) (lf 9297978760649094119464) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092016033906830) (lf 936823494652854280) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7852679219)) (node (node (lf 14026940559) (lf 92368640737296) (lf 14026940559) (lf 14026940559)) (node (lf 29140480991253) (lf 9298113875234985246772) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777815) (lf 765703206855852070) (lf 1777815) (lf 1777815)) (lf 16980599021)) (node (node (lf 1261056275853246472) (lf 8265042148516679974936) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1126004372998078618) (lf 9298167936022699835476) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832804045) (lf 134151559610406) (lf 14832804045) (lf 14832804045)) (lf 3391803))) (node (node (node (lf 4630585349) (lf 878285499884830736) (lf 4630585349) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 7527028273677414498334) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912455598217) (lf 14161428530) (lf 114912455598217) (lf 114912455598217)) (lf 1049465172316979368)) (node (node (lf 1663115) (lf 927843788759089210) (lf 1663115) (lf 1663115)) (node (lf 4228259879) (lf 112161460944936) (lf 4228259879) (lf 4228259879)) (node (lf 114912858316945) (lf 738678309348737038) (lf 114912858316945) (lf 114912858316945)) (lf 7852433461)) (node (node (lf 46730922074131) (lf 112159850332176) (lf 46730922074131) (lf 46730922074131)) (node (lf 1098977826827436180) (lf 9298059833138968330294) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 794713) (lf 130852622024752) (lf 794713) (lf 794713)) (lf 3293449)) (node (node (lf 2080595987) (lf 927828389891653660) (lf 2080595987) (lf 2080595987)) (node (lf 106115691372703) (lf 1004393985898496014) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101304993) (lf 8560145027595900534826) (lf 15101304993) (lf 15101304993)) (lf 3457353))) (node (node (node (lf 2617319431) (lf 107212987154460) (lf 2617319431) (lf 2617319431)) (node (lf 1035920284480454790) (lf 7084369466302363254814) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15772278987) (lf 1062972120357503038) (lf 15772278987) (lf 15772278987)) (lf 68726792233005)) (node (node (lf 112161729888388) (lf 13690830915) (lf 112161729888388) (lf 112161729888388)) (node (lf 11142328850567661961254) (lf 105564659515436) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 15101206673) (lf 8560054940210190172174) (lf 15101206673) (lf 15101206673)) (lf 974963)) (node (node (lf 99516071190661) (lf 1008889885857382424) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642841239) (lf 105565599039546) (lf 105015642841239) (lf 105015642841239)) (node (lf 1007691) (lf 7010510435711887654948) (lf 1007691) (lf 1007691)) (lf 3375389)) (node (node (lf 10551960965571011592206) (lf 927836086473162780) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581217) (lf 1310803) (lf 1581217) (lf 1581217)) (node (lf 1925283) (lf 1099009158747635760) (lf 1925283) (lf 1925283)) (lf 3490133))) (node (node (node (lf 22541666230281) (lf 810737553727979550) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402149) (lf 105563719991326) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906480325) (lf 738665108900970504) (lf 15906480325) (lf 15906480325)) (lf 139104127393965)) (node (node (lf 927820697673220230) (lf 9297843639466133225488) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 92487031319405306755432466) (lf 8264979113515059462196) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9002984002601856041108) (lf 87970862727188) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8389615675)) (node (node (lf 3691241495) (lf 8264952076524132401176) (lf 3691241495) (lf 3691241495)) (node (lf 105565331554456) (lf 9298113881832055013440) (lf 105565331554456) (lf 105565331554456)) (node (lf 2056347) (lf 130852890460196) (lf 2056347) (lf 2056347)) (lf 3326245)) (node (node (lf 88521357598865) (lf 954863182198259740) (lf 88521357598865) (lf 88521357598865)) (node (lf 125908377247941) (lf 122606552743972) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 134156257230956) (lf 15638241477) (lf 15638241477)) (lf 3162467)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 1135019264605519900) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 1071979318270083114) (lf 44535120437257) (lf 44535120437257)) (lf 16040911015)) (node (node (lf 110512261177481) (lf 12080930868) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926672416811) (lf 102265856147496) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523155985) (lf 107761266884616) (lf 44535523155985) (lf 44535523155985)) (lf 16846348531)) (node (node (lf 14026940553) (lf 98965710602256) (lf 14026940553) (lf 14026940553)) (node (lf 1387172460461703188) (lf 138550545711156) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 2023647) (lf 936839992696242214) (lf 2023647) (lf 2023647)) (lf 2072801)) (node (node (lf 88520954912905) (lf 8265096191712208519192) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564735) (lf 122606285029384) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 9002947947960004640806) (lf 794719) (lf 794719)) (lf 3375425))) (node (node (node (lf 1122437) (lf 918841536031588368) (lf 1122437) (lf 1122437)) (node (lf 8412526040113556504708) (lf 92369580261406) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8560262142083443769540) (lf 14966882372) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040960235)) (node (node (lf 13624500363) (lf 900827140743299136) (lf 13624500363) (lf 13624500363)) (node (lf 7449600049) (lf 9298167911833444024360) (lf 7449600049) (lf 7449600049)) (node (lf 15101206735) (lf 10738581518) (lf 15101206735) (lf 15101206735)) (lf 139104664576181)) (node (node (lf 46730922074117) (lf 138548129792016) (lf 46730922074117) (lf 46730922074117)) (node (lf 11437512784544503578662) (lf 9298077847537477845046) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 729113) (lf 13154648132) (lf 729113) (lf 729113)) (lf 3457297)) (node (node (lf 10671579275) (lf 10603446300) (lf 10671579275) (lf 10671579275)) (node (lf 105565935583390) (lf 14966439950) (lf 105565935583390) (lf 105565935583390)) (node (lf 106994141370981130044981282) (lf 12751192112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457357))) (node (node (node (lf 10134560903) (lf 98966985670684) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663461) (lf 8264961087021922041886) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 1099008066416705644) (lf 1679437) (lf 1679437)) (lf 16980484331)) (node (node (lf 43432789811215) (lf 1135023667417153620) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288702993) (lf 138550008840236) (lf 3288702993) (lf 3288702993)) (node (lf 1990867) (lf 936826793187737614) (lf 1990867) (lf 1990867)) (lf 16577880247)) (node (node (lf 810731505810817156) (lf 6641539518842936737816) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653868811560468630) (lf 116560715481146) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 765702099828031524) (lf 1827037) (lf 1827037)) (lf 3490077)) (node (node (lf 86441664369572064459407374) (lf 837768490630152220) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1663171) (lf 122608298491966) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 129755123646526) (lf 1876069) (lf 1876069)) (lf 3490135))) (node (node (node (lf 79791760605864921497911300) (lf 13087522846) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11342749833) (lf 9298086841542593069086) (lf 11342749833) (lf 11342749833)) (node (lf 100949364644900102929465414) (lf 747672308155727880) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16040911055)) (node (node (lf 1187857) (lf 837748699420655632) (lf 1187857) (lf 1187857)) (node (lf 102816485367955) (lf 7600923348458071916596) (lf 102816485367955) (lf 102816485367955)) (node (lf 729111) (lf 91269397528596) (lf 729111) (lf 729111)) (lf 16980599019)) (node (node (lf 10268893319) (lf 7379517368183718068248) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 112163608428616) (lf 1531963) (lf 1531963)) (node (lf 6510321741) (lf 11140464678) (lf 6510321741) (lf 6510321741)) (lf 3457327)) (node (node (lf 123705863954577) (lf 864793387331960860) (lf 123705863954577) (lf 123705863954577)) (node (lf 8412670170696942895236) (lf 1004410480049553444) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 8560226103384309628990) (lf 15906676901) (lf 15906676901)) (lf 3211625)))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 1008922871206674460) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99135754527527676485877828) (lf 1826864) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1908841)) (node (node (lf 7379454313395251101828) (lf 927841589735833654) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739125925) (lf 8265006128515753967656) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395977) (lf 130851011411976) (lf 53331750395977) (lf 53331750395977)) (lf 2007157)) (node (node (lf 3422724115) (lf 9297978747454954586128) (lf 3422724115) (lf 3422724115)) (node (lf 16443154611) (lf 7822257256844736544822) (lf 16443154611) (lf 16443154611)) (node (lf 2023575) (lf 1071950180540858410) (lf 2023575) (lf 2023575)) (lf 3162371)) (node (node (lf 10805780617) (lf 123155503644696) (lf 10805780617) (lf 10805780617)) (node (lf 4362592311) (lf 116007603929096) (lf 4362592311) (lf 4362592311)) (node (lf 1827023) (lf 104465013653546) (lf 1827023) (lf 1827023)) (lf 3506497))) (node (node (node (lf 1220741) (lf 878294296514854936) (lf 1220741) (lf 1220741)) (node (lf 3691307015) (lf 6715425577628246376478) (lf 3691307015) (lf 3691307015)) (node (lf 8560262142083443769480) (lf 15839420524) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16846282987)) (node (node (lf 11611021445) (lf 12885426211) (lf 11611021445) (lf 11611021445)) (node (lf 7449436199) (lf 98967589650476) (lf 7449436199) (lf 7449436199)) (node (lf 14027432137) (lf 1044923084010487822) (lf 14027432137) (lf 14027432137)) (lf 139104664330421)) (node (node (lf 46732801187861) (lf 810731499300290584) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819292339) (lf 113261912113206) (lf 12819292339) (lf 12819292339)) (node (lf 15101272265) (lf 15973220462) (lf 15101272265) (lf 15101272265)) (lf 3277077)) (node (node (lf 837756402512576650) (lf 864783491727163420) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 175926223028272) (lf 1071979316391034894) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876163) (lf 15838576688) (lf 1876163) (lf 1876163)) (lf 3440975))) (node (node (node (lf 11208351879) (lf 107215269134364) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128487) (lf 7379535385880762466334) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124504285802504266) (lf 78074452492296) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 16980484325)) (node (node (lf 113809185431691) (lf 15033720928) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737416605737) (lf 7527091336166825705524) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632900) (lf 127552879132686) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 206716105818216)) (node (node (lf 954862087049461892) (lf 86871619387416) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953510057) (lf 109964048269376) (lf 12953510057) (lf 12953510057)) (node (lf 1810587) (lf 1044925280483147812) (lf 1810587) (lf 1810587)) (lf 3440927)) (node (node (lf 88521357582479) (lf 954862082686615580) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926681079912863791333380) (lf 116012436684880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 130855037943876) (lf 7047258149) (lf 7047258149)) (lf 3318163))) (node (node (node (lf 84122371432583) (lf 13087604776) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400875) (lf 123155906297886) (lf 1400875) (lf 1400875)) (node (lf 100949364644899552838074382) (lf 8560036922513145774088) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1958121)) (node (node (lf 44533509398537) (lf 9663905808) (lf 44533509398537) (lf 44533509398537)) (node (lf 133602945163411) (lf 105565196386356) (lf 133602945163411) (lf 133602945163411)) (node (lf 974919) (lf 114359142055956) (lf 974919) (lf 974919)) (lf 1135045111048913082)) (node (node (lf 10671546503) (lf 7379535382582227583000) (lf 10671546503) (lf 10671546503)) (node (lf 11585104751532957909018) (lf 113263388508236) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8389369941) (lf 1098969576328527910) (lf 8389369941) (lf 8389369941)) (lf 3326259)) (node (node (lf 1008894837821472912) (lf 1135009369000722460) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 98531217785703672605851654) (lf 1099000915631702052) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9003074085041038983332) (lf 3195245))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3228021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 1008911876090232860) (lf 303139) (lf 303139)) (node (lf 13893165191) (lf 950363986120392742) (lf 13893165191) (lf 13893165191)) (lf 7449927719)) (node (node (lf 110512261111943) (lf 13087637548) (lf 110512261111943) (lf 110512261111943)) (node (lf 837764100167843978) (lf 9297969753449839362088) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8191291231262545068174) (lf 9127198728) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1908945)) (node (node (lf 1225023082331250696) (lf 86871082516496) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 8929061900174174208146) (lf 9298086853637220974644) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1827033) (lf 855774099891798052) (lf 1827033) (lf 1827033)) (lf 1711436586065690716)) (node (node (lf 1261056275853262868) (lf 8265006119719660945432) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 102816351084699) (lf 116562057658446) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305045) (lf 127554489745446) (lf 15101305045) (lf 15101305045)) (lf 3424567))) (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (node (lf 99517145063557) (lf 16912449564) (lf 99517145063557) (lf 99517145063557)) (node (lf 128106595147973) (lf 130856044576816) (lf 128106595147973) (lf 128106595147973)) (lf 15638241481)) (node (node (lf 1171595) (lf 12215148598) (lf 1171595) (lf 1171595)) (node (lf 4228259883) (lf 7822320299542938452008) (lf 4228259883) (lf 4228259883)) (node (lf 114912858317001) (lf 7674728314962298044424) (lf 114912858317001) (lf 114912858317001)) (lf 8389566517)) (node (node (lf 12013756563) (lf 7600923328666862616592) (lf 12013756563) (lf 12013756563)) (node (lf 16443154597) (lf 7822284278442500816950) (lf 16443154597) (lf 16443154597)) (node (lf 729173) (lf 114359947362352) (lf 729173) (lf 729173)) (lf 3350935)) (node (node (lf 2080612379) (lf 864777994168942620) (lf 2080612379) (lf 2080612379)) (node (lf 4228341791) (lf 1044957718224109576) (lf 4228341791) (lf 4228341791)) (node (lf 1585320401457348696) (lf 130853293113386) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3342661))) (node (node (node (lf 13221798021) (lf 1135014318682636312) (lf 13221798021) (lf 13221798021)) (node (lf 127004935774343) (lf 8264952079822667284510) (lf 127004935774343) (lf 127004935774343)) (node (lf 13893214411) (lf 1004410481794383934) (lf 13893214411) (lf 13893214411)) (lf 9224444023324234301610)) (node (node (lf 112159850840196) (lf 1135019267223158860) (lf 112159850840196) (lf 112159850840196)) (node (lf 7449600039) (lf 7822257251347178405932) (lf 7449600039) (lf 7449600039)) (node (lf 15101206729) (lf 7010510423617259749390) (lf 15101206729) (lf 15101206729)) (lf 1103514964915290292)) (node (node (lf 99516071190675) (lf 918817891967795224) (lf 99516071190675) (lf 99516071190675)) (node (lf 16577454263) (lf 123157516910646) (lf 16577454263) (lf 16577454263)) (node (lf 1007709) (lf 1098992669026058320) (lf 1007709) (lf 1007709)) (lf 3473689)) (node (node (lf 1279072873654468628) (lf 1134999473395925020) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12953575585) (lf 122606687879206) (lf 12953575585) (lf 12953575585)) (node (lf 1892515) (lf 936856480001851440) (lf 1892515) (lf 1892515)) (lf 3391829))) (node (node (node (lf 1122313) (lf 1335324) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 7822284265248361283614) (lf 57727649128457) (lf 57727649128457)) (node (lf 14832771277) (lf 855771899257929736) (lf 14832771277) (lf 14832771277)) (lf 15906480301)) (node (node (lf 113810124955783) (lf 6715299469142098378768) (lf 113810124955783) (lf 113810124955783)) (node (lf 1466419) (lf 7084387492795500675124) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406084) (lf 8560145012202737745934) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2056315)) (node (node (lf 1677910023) (lf 94568200896536) (lf 1677910023) (lf 1677910023)) (node (lf 12148088985) (lf 8265069192104676802624) (lf 12148088985) (lf 12148088985)) (node (lf 1728667) (lf 114360215797796) (lf 1728667) (lf 1728667)) (lf 3195173)) (node (node (lf 8191210140627843104910) (lf 864791188308672540) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 112713432342661) (lf 130856850292846) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 129757942218856) (lf 6778560549) (lf 6778560549)) (lf 3490145)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 1135017065582231580) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 14161362986) (lf 40136939708425) (lf 40136939708425)) (lf 15638257831)) (node (node (lf 110511187370117) (lf 954870335466537012) (lf 110511187370117) (lf 110511187370117)) (node (lf 1053944578863022218) (lf 100066832859176) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1712209) (lf 1044909887320358920) (lf 1712209) (lf 1712209)) (lf 16577896691)) (node (node (lf 88520417992841) (lf 94567664025616) (lf 88520417992841) (lf 88520417992841)) (node (lf 64324987412517) (lf 116560312827956) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728711) (lf 91270202916902) (lf 1728711) (lf 1728711)) (lf 16980549869)) (node (node (lf 10268893333) (lf 109961363914776) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998013082) (lf 123159530176596) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16980353237) (lf 7231979452087373643814) (lf 16980353237) (lf 16980353237)) (lf 3440955))) (node (node (node (lf 2483200005) (lf 107212047613968) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113757855906) (lf 7600815249972386922526) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107668906181) (lf 14161526846) (lf 128107668906181) (lf 128107668906181)) (lf 1925227)) (node (node (lf 11476787339) (lf 1135009371618508858) (lf 11476787339) (lf 11476787339)) (node (lf 3288653839) (lf 8265069178910537269288) (lf 3288653839) (lf 3288653839)) (node (lf 123709085573321) (lf 747685508603494414) (lf 123709085573321) (lf 123709085573321)) (lf 68727329169461)) (node (node (lf 15944596496389) (lf 113259361976336) (lf 15944596496389) (lf 15944596496389)) (node (lf 1499191) (lf 109963377180726) (lf 1499191) (lf 1499191)) (node (lf 6510288921) (lf 134151156957232) (lf 6510288921) (lf 6510288921)) (lf 3326217)) (node (node (lf 2080595979) (lf 954849988058529820) (lf 2080595979) (lf 2080595979)) (node (lf 105015911309471) (lf 1004396184921784334) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101272225) (lf 9002866885365735079978) (lf 15101272225) (lf 15101272225)) (lf 3539273))) (node (node (node (lf 4764803079) (lf 107213658325020) (lf 4764803079) (lf 4764803079)) (node (lf 8486322021408760414342) (lf 7527091324072197799966) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893197963) (lf 1071972722542493758) (lf 13893197963) (lf 13893197963)) (lf 13429788191944845590572)) (node (node (lf 112161729937540) (lf 13691805772) (lf 112161729937540) (lf 112161729937540)) (node (lf 11142328850567661928462) (lf 109962706092076) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 696403) (lf 8707628892800135020558) (lf 696403) (lf 696403)) (lf 974951)) (node (node (lf 117108257235077) (lf 1134990677302804504) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505322675) (lf 109963645616186) (lf 135802505322675) (lf 135802505322675)) (node (lf 614427) (lf 7674593222366639472676) (lf 614427) (lf 614427)) (lf 3391773)) (node (node (lf 10551960982613777399830) (lf 1008900880973791260) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 565315) (lf 1728672) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 114361155321906) (lf 1990851) (lf 1990851)) (lf 3539285))) (node (node (node (lf 40133852274697) (lf 918841536971112478) (lf 40133852274697) (lf 40133852274697)) (node (lf 11342766217) (lf 109961766567966) (lf 11342766217) (lf 11342766217)) (node (lf 8707854109071898132676) (lf 90169080578056) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9298226494919463764140)) (node (node (lf 927828394321764490) (lf 83572547584016) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 102816619602099) (lf 102266661453876) (lf 102816619602099) (lf 102816619602099)) (node (lf 9003002017000365523092) (lf 10738630676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8255332411)) (node (node (lf 3691175943) (lf 9297969744653746339864) (lf 3691175943) (lf 3691175943)) (node (lf 100067639099544) (lf 116561118134336) (lf 100067639099544) (lf 100067639099544)) (node (lf 9224371956932425629850) (lf 134151425392676) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162407)) (node (node (lf 106113677910169) (lf 1008906378532012060) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111747289221) (lf 14161313828) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 134156391448686) (lf 15638241445) (lf 15638241445)) (lf 3195235)))) (node (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 13690830876) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166948361) (lf 679984) (lf 48933166948361) (lf 48933166948361)) (lf 16577781927)) (node (node (lf 110512261243017) (lf 13087703092) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926403964965) (lf 7379562412976084877352) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750412361) (lf 114358336749576) (lf 53331750412361) (lf 53331750412361)) (lf 16577880243)) (node (node (lf 14027071633) (lf 6863008529720864587792) (lf 14027071633) (lf 14027071633)) (node (lf 1387172460461588500) (lf 7084387493895012302902) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1826967) (lf 1071947981517602854) (lf 1826967) (lf 1826967)) (lf 2072769)) (node (node (lf 10805780629) (lf 9298113859841822457880) (lf 10805780629) (lf 10805780629)) (node (lf 35738356244535) (lf 1004392885984198664) (lf 35738356244535) (lf 35738356244535)) (node (lf 778319) (lf 11408900138) (lf 778319) (lf 778319)) (lf 3408193))) (node (node (node (lf 10000343173) (lf 1135014318145765392) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 6641602572536254922782) (lf 1368103) (lf 1368103)) (node (lf 7969930299079227113608) (lf 14161674320) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16846266603)) (node (node (lf 11611021451) (lf 918841539252813888) (lf 11611021451) (lf 11611021451)) (node (lf 7449485327) (lf 123156577386536) (lf 7449485327) (lf 7449485327)) (node (lf 123709085573265) (lf 855771899660582926) (lf 123709085573265) (lf 123709085573265)) (lf 134706483601589)) (node (node (lf 46732801155093) (lf 711652306021744664) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544503578646) (lf 112162400469046) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272277) (lf 13959954512) (lf 15101272277) (lf 15101272277)) (lf 3490065)) (node (node (lf 12550660251) (lf 810740295393411100) (lf 12550660251) (lf 12550660251)) (node (lf 105565935550622) (lf 1004407180038225934) (lf 105565935550622) (lf 105565935550622)) (node (lf 1892581) (lf 13153894448) (lf 1892581) (lf 1892581)) (lf 3490125))) (node (node (node (lf 11208302727) (lf 98960543219740) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 9297978755151535980574) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162629) (lf 720654014831771656) (lf 59928820162629) (lf 59928820162629)) (lf 15906726093)) (node (node (lf 5301739535) (lf 14228414548) (lf 5301739535) (lf 5301739535)) (node (lf 4362477609) (lf 6863008549512073887796) (lf 4362477609) (lf 4362477609)) (node (lf 1728659) (lf 97866064740366) (lf 1728659) (lf 1728659)) (lf 16577781943)) (node (node (lf 954846693886673028) (lf 6715326495137909162008) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12953510069) (lf 9298167921729048674362) (lf 12953510069) (lf 12953510069)) (node (lf 1810643) (lf 93469494558756) (lf 1810643) (lf 1810643)) (lf 3522845)) (node (node (lf 88521357615255) (lf 864790088797028380) (lf 88521357615255) (lf 88521357615255)) (node (lf 1613893) (lf 116011631378500) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 114362363281476) (lf 7315726437) (lf 7315726437)) (lf 3359067))) (node (node (node (lf 79791760605869319544422404) (lf 810740302842593320) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15637749925) (lf 9298113863140357341214) (lf 15637749925) (lf 15637749925)) (node (lf 100948774286038799349235726) (lf 91268592222216) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 131407344877774)) (node (node (lf 26939175854089) (lf 864770297587531792) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213615283) (lf 7822284277342989189172) (lf 133603213615283) (lf 133603213615283)) (node (lf 680007) (lf 93468420816916) (lf 680007) (lf 680007)) (lf 16980598971)) (node (node (lf 12282175639) (lf 8264961083723387158552) (lf 12282175639) (lf 12282175639)) (node (lf 34638576115755) (lf 116561655005256) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389402717) (lf 855775192826642470) (lf 8389402717) (lf 8389402717)) (lf 3211569)) (node (node (lf 106113677861009) (lf 900822184887795740) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412670172895966150788) (lf 1004417077119418404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 9003083069142965534782) (lf 16443547845) (lf 16443547845)) (lf 3309929)))) (node (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 1135023662652096540) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99135164195684672269221896) (lf 116011227922480) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7047028777)) (node (node (lf 7379454317793297612932) (lf 954870335600754742) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15906218155) (lf 9298023796645367906344) (lf 15906218155) (lf 15906218155)) (node (lf 44535388905489) (lf 7231979435594699227144) (lf 44535388905489) (lf 44535388905489)) (lf 8389566579)) (node (node (lf 10134659219) (lf 100065222246416) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 9297996782744185028662) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002143725928598) (lf 97867272699952) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3260675)) (node (node (lf 14563942553) (lf 138548666662936) (lf 14563942553) (lf 14563942553)) (node (lf 35738356211743) (lf 122604673695752) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826975) (lf 107763548586026) (lf 1826975) (lf 1826975)) (lf 3522881))) (node (node (node (lf 1351813) (lf 774708756306296856) (lf 1351813) (lf 1351813)) (node (lf 6912663591) (lf 7379508364282998194206) (lf 6912663591) (lf 6912663591)) (node (lf 8560262142083443753096) (lf 15839518828) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040943819)) (node (node (lf 13758505093) (lf 12886237248) (lf 13758505093) (lf 13758505093)) (node (lf 4228210703) (lf 7822239236948668891180) (lf 4228210703) (lf 4228210703)) (node (lf 114912724066449) (lf 1071944681774759950) (lf 114912724066449) (lf 114912724066449)) (lf 134705544077493)) (node (node (lf 83417800140907063963435012) (lf 819738698689249304) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388647) (lf 8265096208204882935862) (lf 12282388647) (lf 12282388647)) (node (lf 15101272217) (lf 16375873652) (lf 15101272217) (lf 15101272217)) (lf 3293461)) (node (node (lf 156132597514260) (lf 900812289282998300) (lf 156132597514260) (lf 156132597514260)) (node (lf 21475369022) (lf 1004392886789505044) (lf 21475369022) (lf 21475369022)) (node (lf 1876131) (lf 15972810800) (lf 1876131) (lf 1876131)) (lf 3457359))) (node (node (node (lf 13355835527) (lf 116559171977244) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 7527109338470707314718) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027432139) (lf 7010402333927667777544) (lf 14027432139) (lf 14027432139)) (lf 15906676941)) (node (node (lf 87420906365063) (lf 15033172035) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941055115281) (lf 7600878312461798129716) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762089264516544363790356) (lf 129751902421006) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 206716105818200)) (node (node (lf 954862087250813060) (lf 7084306412609045069848) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953510041) (lf 7600977398250670227520) (lf 12953510041) (lf 12953510041)) (node (lf 2056415) (lf 1071946878650023972) (lf 2056415) (lf 2056415)) (lf 3473695)) (node (node (lf 105014166282383) (lf 1008905279020367900) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681115941660810297348) (lf 122609506451536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 127557308317776) (lf 7852630117) (lf 7852630117)) (lf 3375457))) (node (node (node (lf 92918464454791) (lf 810742501865848876) (lf 92918464454791) (lf 92918464454791)) (node (lf 3959791659) (lf 138549069316126) (lf 3959791659) (lf 3959791659)) (node (lf 131405532717255) (lf 9002758780282980319240) (lf 131405532717255) (lf 131405532717255)) (lf 16040927441)) (node (node (lf 1225005488064806920) (lf 6641539514444890226704) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 133603213598867) (lf 9298059832039456702516) (lf 133603213598867) (lf 133603213598867)) (node (lf 581655) (lf 129752305074196) (lf 581655) (lf 581655)) (lf 2072701)) (node (node (lf 12282224791) (lf 8264979098121896673304) (lf 12282224791) (lf 12282224791)) (node (lf 11585104751532957843482) (lf 116561923440716) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241820701) (lf 97867675353126) (lf 6241820701) (lf 6241820701)) (lf 3506485)) (node (node (lf 1008911880453079192) (lf 12482723868) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13893181639) (lf 1004396186532397094) (lf 13893181639) (lf 13893181639)) (lf 1892455) (lf 3244397))))) (node (node (node (node (node (lf 1106053) (lf 3309941) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 1135012667535654940) (lf 319523) (lf 319523)) (node (lf 15503777927) (lf 1004407181648838694) (lf 15503777927) (lf 15503777927)) (lf 16040927463)) (node (node (lf 84122371432581) (lf 819754091852234787) (lf 84122371432581) (lf 84122371432581)) (node (lf 1053944578930204834) (lf 98967321215016) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8781650092566125297806) (lf 855758700152225800) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 130857723298000)) (node (node (lf 9731956873) (lf 7084306408210998558736) (lf 9731956873) (lf 9731956873)) (node (lf 8929061901273685835922) (lf 113261777895476) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777863) (lf 936838893184614436) (lf 1777863) (lf 1777863)) (lf 1711436585663037532)) (node (node (lf 10330573011789929414664) (lf 105563317338136) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 855786745484361882) (lf 123159127523406) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305037) (lf 129753513033766) (lf 15101305037) (lf 15101305037)) (lf 3506487))) (node (node (node (lf 1409359877) (lf 3539325) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 6641584558137745408030) (lf 99517413499013) (lf 99517413499013)) (node (lf 110514274869385) (lf 130856849883184) (lf 110514274869385) (lf 110514274869385)) (lf 15638241449)) (node (node (lf 1269899) (lf 13087719478) (lf 1269899) (lf 1269899)) (node (lf 3288686607) (lf 8265042157312772997160) (lf 3288686607) (lf 3288686607)) (node (lf 123709085573325) (lf 720657313769357326) (lf 123709085573325) (lf 123709085573325)) (lf 7852564565)) (node (node (lf 7748434236364146507923) (lf 105562780467216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443154581) (lf 8265006136212335362102) (lf 16443154581) (lf 16443154581)) (node (lf 5973385241) (lf 127554087092272) (lf 5973385241) (lf 5973385241)) (lf 3547567)) (node (node (lf 1946378251) (lf 900806791724777500) (lf 1946378251) (lf 1946378251)) (node (lf 4228309023) (lf 122606285078542) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348688) (lf 134151828045866) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293511))) (node (node (node (lf 1105927) (lf 10939990040) (lf 1105927) (lf 1105927)) (node (lf 819747502366670982) (lf 9297969747952281223198) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15772262603) (lf 1004417078864248894) (lf 15772262603) (lf 15772262603)) (lf 1941613)) (node (node (lf 918828891648376964) (lf 13690830883) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 7449403407) (lf 8264979109117012951084) (lf 7449403407) (lf 7449403407)) (node (lf 123709085524113) (lf 7674593210272011567118) (lf 123709085524113) (lf 123709085524113)) (lf 1135041811574325428)) (node (node (lf 117108257235091) (lf 927825091356753944) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282290327) (lf 138550679928886) (lf 12282290327) (lf 12282290327)) (node (lf 761883) (lf 747687701318516772) (lf 761883) (lf 761883)) (lf 3490073)) (node (node (lf 156136825397268) (lf 11274616860) (lf 156136825397268) (lf 156136825397268)) (node (lf 1581247) (lf 122606956314666) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 1044942872669356080) (lf 1990891) (lf 1990891)) (lf 3424597))) (node (node (node (lf 13745036271623) (lf 548892) (lf 13745036271623) (lf 13745036271623)) (node (lf 11342766245) (lf 8265006123018195828766) (lf 11342766245) (lf 11342766245)) (node (lf 15906513101) (lf 1044923083607834632) (lf 15906513101) (lf 15906513101)) (lf 139104127590573)) (node (node (lf 711647915559436422) (lf 6862873421732043227152) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 32439284441139) (lf 7379535397975390371892) (lf 32439284441139) (lf 32439284441139)) (node (lf 8117540287063797563540) (lf 8781587005880947834894) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8389615731)) (node (node (lf 3691192343) (lf 6715425574329711493144) (lf 3691192343) (lf 3691192343)) (node (lf 12953395353) (lf 113262583201856) (lf 12953395353) (lf 12953395353)) (node (lf 2056395) (lf 127554355527716) (lf 2056395) (lf 2056395)) (lf 3260709)) (node (node (lf 8191210140627843072142) (lf 918834384642424860) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377215173) (lf 1004393987374891044) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 130857453863016) (lf 15906709733) (lf 15906709733)) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 1400995) (lf 13422362652) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 14966669354) (lf 57729259986953) (lf 57729259986953)) (lf 16577847527)) (node (node (lf 92919001391241) (lf 1008905283517022260) (lf 92919001391241) (lf 92919001391241)) (node (lf 1417261) (lf 8264979106917989695528) (lf 1417261) (lf 1417261)) (node (lf 44535523156041) (lf 1098953083654111240) (lf 44535523156041) (lf 44535523156041)) (lf 16846332147)) (node (node (lf 114909770817679) (lf 8264952072126085890064) (lf 114909770817679) (lf 114909770817679)) (node (lf 64324987412501) (lf 9298167918430513791028) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728663) (lf 11141382182) (lf 1728663) (lf 1728663)) (lf 16980484317)) (node (node (lf 10805780631) (lf 112160387203096) (lf 10805780631) (lf 10805780631)) (node (lf 1126002723126591642) (lf 138552693194836) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16980353229) (lf 7674701309857208188966) (lf 16980353229) (lf 16980353229)) (lf 3522875))) (node (node (node (lf 4630683653) (lf 878301992559493136) (lf 4630683653) (lf 4630683653)) (node (lf 8412490009117514285188) (lf 8264898036627138740254) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 119310502109321) (lf 14966833214) (lf 119310502109321) (lf 119310502109321)) (lf 7449976939)) (node (node (lf 13624270987) (lf 12483584058) (lf 13624270987) (lf 13624270987)) (node (lf 7449485351) (lf 113260972589096) (lf 7449485351) (lf 7449485351)) (node (lf 14027448521) (lf 765699907113009166) (lf 14027448521) (lf 14027448521)) (lf 112434676543674628493180980)) (node (node (lf 29139004497941) (lf 116557896908816) (lf 29139004497941) (lf 29139004497941)) (node (lf 30239992635415) (lf 7822338321638029361206) (lf 30239992635415) (lf 30239992635415)) (node (lf 729161) (lf 11946688562) (lf 729161) (lf 729161)) (lf 3375377)) (node (node (lf 3959676955) (lf 1008893184392282140) (lf 3959676955) (lf 3959676955)) (node (lf 105565935583414) (lf 122605076348942) (lf 105565935583414) (lf 105565935583414)) (node (lf 15101206689) (lf 9003083058147849257002) (lf 15101206689) (lf 15101206689)) (lf 3391821))) (node (node (node (lf 4764852231) (lf 94568939094044) (lf 4764852231) (lf 4764852231)) (node (lf 1035927981061849222) (lf 7600878300367170224158) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772246155) (lf 1071979319612260414) (lf 15772246155) (lf 15772246155)) (lf 13429720636300764741676)) (node (node (lf 1171471) (lf 1135020366734786638) (lf 1171471) (lf 1171471)) (node (lf 3288703017) (lf 116559775957036) (lf 3288703017) (lf 3288703017)) (node (lf 1745107) (lf 9529851918) (lf 1745107) (lf 1745107)) (lf 974903)) (node (node (lf 117110136316053) (lf 10200776728) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642742935) (lf 112162668904506) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007643) (lf 8560036937906308562980) (lf 1007643) (lf 1007643)) (lf 3440925)) (node (node (lf 10551960982613777399822) (lf 11543085084) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1614019) (lf 1826976) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 134152364916786) (lf 1990819) (lf 1990819)) (lf 3359063))) (node (node (node (lf 40134926016521) (lf 954870333990141982) (lf 40134926016521) (lf 40134926016521)) (node (lf 15637749927) (lf 9298077834343338311710) (lf 15637749927) (lf 15637749927)) (node (lf 1695823) (lf 8560027915313891016712) (lf 1695823) (lf 1695823)) (lf 1957999)) (node (node (lf 927828394321764486) (lf 756683904920027152) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 100617462112403) (lf 7379562419573154644020) (lf 100617462112403) (lf 100617462112403)) (node (lf 729159) (lf 1098966279941685268) (lf 729159) (lf 729159)) (lf 8255266875)) (node (node (lf 10268893331) (lf 98966247473176) (lf 10268893331) (lf 10268893331)) (node (lf 105565331456152) (lf 123158187999296) (lf 105565331456152) (lf 105565331456152)) (node (lf 1810525) (lf 93469628776486) (lf 1810525) (lf 1810525)) (lf 3326247)) (node (node (lf 123705863954585) (lf 1135007169977434140) (lf 123705863954585) (lf 123705863954585)) (node (lf 7822338331541218279556) (lf 14966620196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 7674728344649111994430) (lf 16443613413) (lf 16443613413)) (lf 3309923)))) (node (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 1008919572671741980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259970569) (lf 1728560) (lf 57729259970569) (lf 57729259970569)) (lf 15503777959)) (node (node (lf 6198790635083801870468) (lf 918834390481076278) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926672416805) (lf 7600923341861002149928) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523123217) (lf 127552476479496) (lf 44535523123217) (lf 44535523123217)) (lf 16846315699)) (node (node (lf 936836693155233928) (lf 7822239221555506102288) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12148170917) (lf 7379535399074901999670) (lf 12148170917) (lf 12148170917)) (node (lf 2023623) (lf 93469226172458) (lf 2023623) (lf 2023623)) (lf 1843393)) (node (node (lf 10268876937) (lf 116558433779736) (lf 10268876937) (lf 10268876937)) (node (lf 4362592315) (lf 1004393985495842824) (lf 4362592315) (lf 4362592315)) (node (lf 778271) (lf 855777391849898026) (lf 778271) (lf 778271)) (lf 3440961))) (node (node (node (lf 11074084997) (lf 13087408144) (lf 11074084997) (lf 11074084997)) (node (lf 3691323431) (lf 6862963501421172195358) (lf 3691323431) (lf 3691323431)) (node (lf 8560226109437932765320) (lf 14966980688) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906726091)) (node (node (lf 13758505099) (lf 1008913531800387648) (lf 13758505099) (lf 13758505099)) (node (lf 4228210727) (lf 138549740404776) (lf 4228210727) (lf 4228210727)) (node (lf 14027448465) (lf 882793497424855054) (lf 14027448465) (lf 14027448465)) (lf 139104664461525)) (node (node (lf 29139004465157) (lf 756688302966538264) (lf 29139004465157) (lf 29139004465157)) (node (lf 11437512780695877238806) (lf 7822347328837284118582) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564368585) (lf 15570567272) (lf 14564368585) (lf 14564368585)) (lf 3522833)) (node (node (lf 12550627475) (lf 819747494782369820) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 936826793389326350) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 13959299120) (lf 1925349) (lf 1925349)) (lf 3359055))) (node (node (node (lf 13355786375) (lf 100066497314844) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 100066161770526) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947140) (lf 6272532570977943535624) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15906726061)) (node (node (lf 5301854223) (lf 14228676692) (lf 5301854223) (lf 5301854223)) (node (lf 3288670225) (lf 7084369478396991160372) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 104463134605326) (lf 1744981) (lf 1744981)) (lf 135805928259766)) (node (node (lf 954862087250813074) (lf 7084261376612771282968) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12282405033) (lf 123157785346106) (lf 12282405033) (lf 12282405033)) (node (lf 1810635) (lf 11006246948) (lf 1810635) (lf 1810635)) (lf 3359007)) (node (node (lf 88521357615247) (lf 900818886352863260) (lf 88521357615247) (lf 88521357615247)) (node (lf 46734412161093) (lf 122608701145156) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 127556503011396) (lf 7852597349) (lf 7852597349)) (lf 3391835))) (node (node (node (lf 79791760605869320014209030) (lf 954870334661230632) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128104447385737) (lf 116558836432926) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929465358) (lf 7010510420318724866056) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16040960233)) (node (node (lf 44531361898505) (lf 1008885487810871312) (lf 44531361898505) (lf 44531361898505)) (node (lf 102816619585683) (lf 8265006135112823734324) (lf 102816619585683) (lf 102816619585683)) (node (lf 974931) (lf 9932505108) (lf 974931) (lf 974931)) (lf 16846315707)) (node (node (lf 10671546515) (lf 9297978751853001097240) (lf 10671546515) (lf 10671546515)) (node (lf 11584834533905444192282) (lf 123158724870216) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510321693) (lf 936839987327270950) (lf 6510321693) (lf 6510321693)) (lf 3162419)) (node (node (lf 123705863905425) (lf 927843783054671900) (lf 123705863905425) (lf 123705863905425)) (node (lf 1630279) (lf 1044957720103157796) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 8781587035567761784900) (lf 16443547813) (lf 16443547813)) (lf 3342697)))) (node (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 14227767324) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527523827993837576) (lf 122608297689136) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 13282128667113555558440)) (node (node (lf 7379454317793767399558) (lf 1008906383028650038) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15906218149) (lf 105564391079976) (lf 15906218149) (lf 15906218149)) (node (lf 53331750395921) (lf 7674701293364533772296) (lf 53331750395921) (lf 53331750395921)) (lf 7852679253)) (node (node (lf 10403094675) (lf 9297996761853464100880) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573477) (lf 102266795671606) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777753) (lf 1310768) (lf 1777753) (lf 1777753)) (lf 3293443)) (node (node (lf 14563877001) (lf 756691601501437980) (lf 14563877001) (lf 14563877001)) (node (lf 4362592287) (lf 14966390792) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 114360618450986) (lf 1843297) (lf 1843297)) (lf 3547567))) (node (node (node (lf 1613957) (lf 878301993096364056) (lf 1613957) (lf 1613957)) (node (lf 88859811120682653817520134) (lf 7527082316872943042590) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 15973736558) (lf 1663051) (lf 1663051)) (lf 16040943787)) (node (node (lf 13758734481) (lf 12885450816) (lf 13758734481) (lf 13758734481)) (node (lf 7449600043) (lf 100067101294636) (lf 7449600043) (lf 7449600043)) (node (lf 15101206733) (lf 738668407435853838) (lf 15101206733) (lf 15101206733)) (lf 1135041812513980628)) (node (node (lf 83418980840614172431630340) (lf 837753097467166744) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282388631) (lf 9298113876334496874550) (lf 12282388631) (lf 12282388631)) (node (lf 14564270233) (lf 1044939577892864062) (lf 14564270233) (lf 14564270233)) (lf 3375385)) (node (node (lf 1279072873654468628) (lf 918826688060915740) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 175926223028272) (lf 14161182740) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925351) (lf 16375513136) (lf 1925351) (lf 1925351)) (lf 3539279))) (node (node (node (lf 11208417415) (lf 116561319460892) (lf 11208417415) (lf 11208417415)) (node (lf 26940786647049) (lf 102265185058846) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980293) (lf 738678308946083848) (lf 13758980293) (lf 13758980293)) (lf 15906676909)) (node (node (lf 113809185431687) (lf 15033983072) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737416605713) (lf 8264961099116549947444) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400632852) (lf 130851414065166) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1693418338862825560)) (node (node (lf 1237015) (lf 8264898033328603856920) (lf 1237015) (lf 1237015)) (node (lf 12282306713) (lf 7822338327135587500096) (lf 12282306713) (lf 12282306713)) (node (lf 1826971) (lf 97867541135396) (lf 1826971) (lf 1826971)) (lf 3490079)) (node (node (lf 105014032031887) (lf 1135006070465789980) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681115943859833552900) (lf 127558315409512) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 129756331606096) (lf 7315693637) (lf 7315693637)) (lf 3408225))) (node (node (node (lf 110510650499207) (lf 837764099630121004) (lf 110510650499207) (lf 110510650499207)) (node (lf 3959775243) (lf 94569274638376) (lf 3959775243) (lf 3959775243)) (node (lf 113813078204559) (lf 765686706665242632) (lf 113813078204559) (lf 113813078204559)) (lf 1958097)) (node (node (lf 1225023080250851336) (lf 6715326490739862650896) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 6863008549520194945170) (lf 109963242962996) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 974871) (lf 134150351650836) (lf 974871) (lf 974871)) (lf 14020088513050675347548)) (node (node (lf 12282159239) (lf 9297996766251510611992) (lf 12282159239) (lf 12282159239)) (node (lf 105015911276715) (lf 9298167931624653324364) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389369933) (lf 104464745218086) (lf 8389369933) (lf 8389369933)) (lf 3522869)) (node (node (lf 1008911880453079184) (lf 918839882200645660) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503794375) (lf 122606686961702) (lf 15503794375) (lf 15503794375)) (lf 7449944167) (lf 3342701))))) (node (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 12885426204) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 1044957720237375526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16577798375)) (node (node (lf 92918464454789) (lf 819754099167117364) (lf 92918464454789) (lf 92918464454789)) (node (lf 1053936882281627786) (lf 8264961092519480180776) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092566125265038) (lf 882780298319101960) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1990771)) (node (node (lf 10805715087) (lf 8264898028930557345808) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 8265096207105371308084) (lf 1482805) (lf 1482805)) (node (lf 2023641) (lf 1044925284241702948) (lf 2023641) (lf 2023641)) (lf 16980599029)) (node (node (lf 1261056275853262856) (lf 7822320290746845429784) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1126004372998078634) (lf 138552290541646) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980386013) (lf 130853024677926) (lf 16980386013) (lf 16980386013)) (lf 3359035))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 6862945487022662680606) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912455614601) (lf 134154579509296) (lf 114912455614601) (lf 114912455614601)) (lf 15638012073)) (node (node (lf 1400971) (lf 918836589504331834) (lf 1400971) (lf 1400971)) (node (lf 7449485355) (lf 109962437656616) (lf 7449485355) (lf 7449485355)) (node (lf 14027448525) (lf 81373390077966) (lf 14027448525) (lf 14027448525)) (lf 7852564533)) (node (node (lf 1220629) (lf 109960827043856) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 105565330604086) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288969) (lf 129753110380592) (lf 6510288969) (lf 6510288969)) (lf 3178761)) (node (node (lf 3959660571) (lf 918821190502694940) (lf 3959660571) (lf 3959660571)) (node (lf 106115691405471) (lf 1004392886386851854) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457315920) (lf 7674701312056231444522) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424585))) (node (node (node (lf 1006706695) (lf 13087473688) (lf 1006706695) (lf 1006706695)) (node (lf 1035927981128999074) (lf 98966650126366) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 13758980235) (lf 1044957721847988286) (lf 13758980235) (lf 13758980235)) (lf 68726792478797)) (node (node (lf 112161729937546) (lf 13691543628) (lf 112161729937546) (lf 112161729937546)) (node (lf 7449600015) (lf 102266124582956) (lf 7449600015) (lf 7449600015)) (node (lf 14027399313) (lf 93468018163726) (lf 14027399313) (lf 14027399313)) (lf 2023543)) (node (node (lf 117110136283283) (lf 954846689523630104) (lf 117110136283283) (lf 117110136283283)) (node (lf 16577388711) (lf 8265006138411358617658) (lf 16577388711) (lf 16577388711)) (node (lf 680011) (lf 91270471270436) (lf 680011) (lf 680011)) (lf 3522841)) (node (node (lf 1302559) (lf 900814488306286620) (lf 1302559) (lf 1302559)) (node (lf 12953575585) (lf 14966587440) (lf 12953575585) (lf 12953575585)) (node (lf 1925315) (lf 1044949469739221040) (lf 1925315) (lf 1925315)) (lf 3473749))) (node (node (node (lf 13745036271621) (lf 1597468) (lf 13745036271621) (lf 13745036271621)) (node (lf 92919941079177) (lf 9298023791147809767454) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832738501) (lf 6125057697579801018376) (lf 14832738501) (lf 14832738501)) (lf 130307497500845)) (node (node (lf 7600770206283894702214) (lf 7084234350616960499728) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 92484965266054652776169490) (lf 7527109350565335220276) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9003002018649834406036) (lf 9002947934765865107470) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8389615723)) (node (node (lf 3691175955) (lf 7822230218754297856024) (lf 3691175955) (lf 3691175955)) (node (lf 105565331554472) (lf 8265096213702441074752) (lf 105565331554472) (lf 105565331554472)) (node (lf 1663131) (lf 129753378816036) (lf 1663131) (lf 1663131)) (lf 3309861)) (node (node (lf 8191210140077751713934) (lf 927841584031383580) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 1004396186398179364) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 130857722298476) (lf 16443580645) (lf 16443580645)) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 1008918473160097820) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 1004407181917274154) (lf 57729796874309) (lf 57729796874309)) (lf 16040911047)) (node (node (lf 110511187435657) (lf 1135014320561684532) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131685) (lf 9297996775047603634216) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412365) (lf 104462731952136) (lf 53331750412365) (lf 53331750412365)) (lf 16443662515)) (node (node (lf 10805715081) (lf 9297969740255699828752) (lf 10805715081) (lf 10805715081)) (node (lf 64324987297813) (lf 123157382692916) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827015) (lf 855775199403425830) (lf 1827015) (lf 1827015)) (lf 1139548161054703836)) (node (node (lf 10268893321) (lf 113259898847256) (lf 10268893321) (lf 10268893321)) (node (lf 9224227823600260169882) (lf 138553498501216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232471756) (lf 7674728331454972461094) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 878307490117713936) (lf 4630814725) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 9297915704756752678942) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595131529) (lf 14161576004) (lf 128106595131529) (lf 128106595131529)) (lf 7315742763)) (node (node (lf 11476885643) (lf 13087752250) (lf 11476885643) (lf 11476885643)) (node (lf 4228259855) (lf 116559507521576) (lf 4228259855) (lf 4228259855)) (node (lf 114912858284177) (lf 87970460073998) (lf 114912858284177) (lf 114912858284177)) (lf 139104664576213)) (node (node (lf 46731190542357) (lf 123154966773776) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437260579116744491030) (lf 8265060179407863906358) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5973286937) (lf 12751994942) (lf 5973286937) (lf 5973286937)) (lf 3440913)) (node (node (lf 10671579283) (lf 1134993975837704220) (lf 10671579283) (lf 10671579283)) (node (lf 864796144299327646) (lf 14161133582) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 8302034753247350751392) (lf 11945787440) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3440973))) (node (node (node (lf 9597689991) (lf 98959536447516) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 7822239229252087496734) (lf 1384489) (lf 1384489)) (node (lf 8634004080183119200394) (lf 1099000917779185732) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13429788191944442740780)) (node (node (lf 2080514063) (lf 13826023502) (lf 2080514063) (lf 2080514063)) (node (lf 4362477613) (lf 123156845821996) (lf 4362477613) (lf 4362477613)) (node (lf 1728707) (lf 855761998687109134) (lf 1728707) (lf 1728707)) (lf 7986896951)) (node (node (lf 117110136283269) (lf 6198817661073102192664) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322663) (lf 113262180548666) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584825608356753915930) (lf 9002758795676143108132) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3473693)) (node (node (lf 10551960982613777367054) (lf 819754091852234780) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630403) (lf 116011228725310) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 114361960628286) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424599))) (node (node (node (lf 40134926082057) (lf 1135014319085289502) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402121) (lf 112160789856286) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028331806735) (lf 6272640657369000624136) (lf 61028331806735) (lf 61028331806735)) (lf 16040943823)) (node (node (lf 927828394254614662) (lf 810727101253779472) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 133602945179827) (lf 7527136372163099492404) (lf 133602945179827) (lf 133602945179827)) (node (lf 974937) (lf 90169885884436) (lf 974937) (lf 974937)) (lf 16980599027)) (node (node (lf 10671562903) (lf 7084369463003828371480) (lf 10671562903) (lf 10671562903)) (node (lf 105565197238424) (lf 138551351017536) (lf 105565197238424) (lf 105565197238424)) (node (lf 6510321749) (lf 7010528451209908797478) (lf 6510321749) (lf 6510321749)) (lf 3359023)) (node (node (lf 106113677910161) (lf 12214255644) (lf 106113677910161) (lf 106113677910161)) (node (lf 8412634141899923931268) (lf 1004407181514620964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 8560172060188781084734) (lf 15906676933) (lf 15906676933)) (lf 3178857)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 88255274414894044227608610) (lf 13825064988) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729796874249) (lf 778288) (lf 57729796874249) (lf 57729796874249)) (lf 9076870068535266164902)) (node (node (lf 7379382255801213173892) (lf 918841538581725238) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234469) (lf 7822284270745919422504) (lf 11611234469) (lf 11611234469)) (node (lf 53331750412305) (lf 129751499767816) (lf 53331750412305) (lf 53331750412305)) (lf 9224480056519836713138)) (node (node (lf 1204243) (lf 8264961079325340647440) (lf 1204243) (lf 1204243)) (node (lf 12148170901) (lf 7527109351664846848054) (lf 12148170901) (lf 12148170901)) (node (lf 1630359) (lf 11409817642) (lf 1630359) (lf 1630359)) (lf 16913268928)) (node (node (lf 14563877013) (lf 9298167903037351002136) (lf 14563877013) (lf 14563877013)) (node (lf 35738356244511) (lf 1004396184519131144) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843423) (lf 1098971775351783466) (lf 1843423) (lf 1843423)) (lf 3473729))) (node (node (node (lf 13221568645) (lf 107212584484888) (lf 13221568645) (lf 13221568645)) (node (lf 2751782919) (lf 94568603549726) (lf 2751782919) (lf 2751782919)) (node (lf 8560262138234951729288) (lf 15571083368) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726059)) (node (node (lf 13758734475) (lf 1135014321366990912) (lf 13758734475) (lf 13758734475)) (node (lf 2886000655) (lf 7822230229749414133804) (lf 2886000655) (lf 2886000655)) (node (lf 123709085556937) (lf 936836692953399310) (lf 123709085556937) (lf 123709085556937)) (lf 139104664461493)) (node (node (lf 46731190509573) (lf 774702701744455704) (lf 46731190509573) (lf 46731190509573)) (node (lf 11437512784544503480342) (lf 8265069186607118663734) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564368537) (lf 15839002732) (lf 14564368537) (lf 14564368537)) (lf 3178773)) (node (node (lf 12550627467) (lf 837761893560287260) (lf 12550627467) (lf 12550627467)) (node (lf 175926223028272) (lf 1004417075643023374) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990885) (lf 15570108464) (lf 1990885) (lf 1990885)) (lf 3408207))) (node (node (node (lf 10134610055) (lf 107214597963804) (lf 10134610055) (lf 10134610055)) (node (lf 26940786663433) (lf 7084387480700872769566) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249052440094493458500) (lf 639585917098639368) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 139104127639725)) (node (node (lf 87420906365067) (lf 15033172003) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362477585) (lf 7379517383576880857140) (lf 4362477585) (lf 4362477585)) (node (lf 64327135043605) (lf 114358739402766) (lf 64327135043605) (lf 64327135043605)) (lf 1693418338862825560)) (node (node (lf 7822230218758660702340) (lf 9297870665461944008728) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282405017) (lf 138550948364346) (lf 12282405017) (lf 12282405017)) (node (lf 2056413) (lf 855774093315014692) (lf 2056413) (lf 2056413)) (lf 3408159)) (node (node (lf 105014166282395) (lf 918833285130780700) (lf 105014166282395) (lf 105014166282395)) (node (lf 46734412128261) (lf 114359947386960) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047258181) (lf 129755526299716) (lf 7047258181) (lf 7047258181)) (lf 3490139))) (node (node (node (lf 79791760605869320014209028) (lf 1134999476013858856) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1044928033423917192) (lf 9298167906335885885470) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929432590) (lf 7674593206973476683784) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1958125)) (node (node (lf 44533509398543) (lf 1134986279256293392) (lf 44533509398543) (lf 44533509398543)) (node (lf 133603213631667) (lf 9298023803242437673012) (lf 133603213631667) (lf 133603213631667)) (node (lf 679959) (lf 97866467393556) (lf 679959) (lf 679959)) (lf 16846250171)) (node (node (lf 12282159251) (lf 100065759117336) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957909034) (lf 138551887888456) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241820749) (lf 1044926379994775590) (lf 6241820749) (lf 6241820749)) (lf 3309875)) (node (node (lf 864779649745617040) (lf 1008908577555300380) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 5302198343) (lf 1071979317867429924) (lf 5302198343) (lf 5302198343)) (lf 15369543845) (lf 3178861)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 95119098552453) (lf 1135030259721961500) (lf 95119098552453) (lf 95119098552453)) (node (lf 99135754527527676485877768) (lf 127557509644336) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15638257865)) (node (node (lf 7379454317793767399556) (lf 1135007172595253302) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 129753983303844) (lf 7527172394363048755240) (lf 129753983303844) (lf 129753983303844)) (node (lf 53331750363153) (lf 8560145008904202862600) (lf 53331750363153) (lf 53331750363153)) (lf 8389566565)) (node (node (lf 12013707411) (lf 102264245534736) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 7527136373262611120182) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288981) (lf 104464342564912) (lf 6510288981) (lf 6510288981)) (lf 3318163)) (node (node (lf 7969714099905612644488) (lf 810734797835190300) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228341815) (lf 1004407179635572744) (lf 4228341815) (lf 4228341815)) (node (lf 12986944728738600517712) (lf 127554758180906) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3195205))) (node (node (node (lf 11074183301) (lf 918841536568459288) (lf 11074183301) (lf 11074183301)) (node (lf 100616656707719) (lf 7600869293167915466782) (lf 100616656707719) (lf 100616656707719)) (node (lf 5302231115) (lf 16376291444) (lf 5302231115) (lf 5302231115)) (lf 16846250155)) (node (node (lf 13758734469) (lf 13087801408) (lf 13758734469) (lf 13758734469)) (node (lf 7449436175) (lf 7379535393577343860780) (lf 7449436175) (lf 7449436175)) (node (lf 123709085556881) (lf 90169483231246) (lf 123709085556881) (lf 123709085556881)) (lf 1135041812513980596)) (node (node (lf 83418980840616371454885892) (lf 864774695634042904) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16577388723) (lf 116560447045686) (lf 16577388723) (lf 16577388723)) (node (lf 1008925627771322520) (lf 1098986071956291652) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3408153)) (node (node (lf 1279072873654468628) (lf 927833887449874460) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 175926223028272) (lf 14966489108) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990887) (lf 1071961172301299760) (lf 1990887) (lf 1990887)) (lf 3244369))) (node (node (node (lf 13356032135) (lf 138551552344092) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128485) (lf 7527136360068471586846) (lf 57727649128485) (lf 57727649128485)) (node (lf 15906480331) (lf 87970057420808) (lf 15906480331) (lf 15906480331)) (lf 16980484301)) (node (node (lf 113810124972175) (lf 16912769148) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416572945) (lf 9297978767246163886132) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704738771093) (lf 134149948997646) (lf 134704738771093) (lf 134704738771093)) (lf 206716105719896)) (node (node (lf 1677910035) (lf 9297915701458217795608) (lf 1677910035) (lf 1677910035)) (node (lf 12953493673) (lf 8265060184905422045248) (lf 12953493673) (lf 12953493673)) (node (lf 1728715) (lf 104464611000356) (lf 1728715) (lf 1728715)) (lf 3522847)) (node (node (lf 8191075032088930599054) (lf 12080021532) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111747322053) (lf 129756533358700) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 130855843250256) (lf 7315693605) (lf 7315693605)) (lf 3440993))) (node (node (node (lf 92919001325703) (lf 1008900885470511148) (lf 92919001325703) (lf 92919001325703)) (node (lf 102815948431499) (lf 7084360464600666636328) (lf 102815948431499) (lf 102815948431499)) (node (lf 131405532684431) (lf 93467615510536) (lf 131405532684431) (lf 131405532684431)) (lf 1941737)) (node (node (lf 1225023082331250702) (lf 7084261372214724771856) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 8929061901273753084066) (lf 9298077846437966217268) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 103367511432038938879508502) (lf 90170691289124) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1711436586065756268)) (node (node (lf 1253401) (lf 102264782405656) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 123158993305676) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241755165) (lf 107763280150566) (lf 6241755165) (lf 6241755165)) (lf 3359031)) (node (node (lf 8265006124671624741008) (lf 927847081589604380) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 13490512007) (lf 14161330214) (lf 13490512007) (lf 13490512007)) (lf 7047274535) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p30521 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b643c94f818b0204b47938eff03053da62988f689eff14c42c084cb025e1a8426e8f7d9e9a1b6a7acc4cb025e3d627bdc14f028e00827bcc59b02f606cc0f34f778d463b227bac1a71e4d3dce2c5870e9ee3110c2b54f6f828a00827b6c6b50d5e173a7b5c5291c0a1aa475f4f6983063aac36d4f67827215ec3548e349ecb207c4054f638ea21f944114f618dd23d7e35187009ebb155c2ac83889eb7132c7acc6a109b93b862cd8ee09def160429886a11ded3d5e3ae81ca9eab0e541dd4f5385ae0f027a8c127037d3d3e29b8f0e9dd715642a88eea9e9b38e44054f4b810a01e40104ec98b2214a42b98ec89e930ccc1bc87810f13207c3c4477f904e1dfa7a3c80b0db53c2e73f877e8f9b209c3e684fe9d730e6c75c8f0a9dcb3b941df44e78a6e139a3cdc79d0f351eee40087ba9e8b04bc3508ecc9e8738042a581c09e8301ac0c34f3f87320eea79dc1a30b2a3cea79ec12f03053cee2ba85a30fb6209c3aa8e03874a380a79cc6a30db5383e3668e0e9e6f14a42ba85a29e6b0e4c1dd4f3389923202798c2e51c313cbe0a684e69e5b13442b54f2b9bfa0082794c4b5090d3c9e09681be9e4b166c1d38e129e4715d476f4e9b899a3a6a790cedf02c21f9c0e5875f8f3a1d7a78fc585097e16ba78ec5750a563b7c0c18f1b8fbe3c6640787409e2f3ae40e54f15903e207438148078f221e6441387e50eaa1f8c0e585450b45200e40388029ddf3bbc3aa4ee38072054400b80c88ebb1d7477183bc9e270afc6dd4f1181be120a787c4cd0b12139a786c4cd09cd34a61ef84e29a2b34a468a82b91a153c2e0b48ed69e131e6476181cc9e0f13342714f058fca1f8a17ec11f05f93c0e0d381be9e0306fc77fcec10e7d3bf60d181611d6a072a77dce1b0305027e0bc83ff0a35027604e8005013d3be62ca80cf039d3bde0978e35899638d277ac2eb07093bce37487009de30bac1c44eef904e1f6a776c59b07523bae0bd81e09dd306c406b81de9d9b14942658ecc9dcf0eec772c7e31dc71f943cc4ed382723b4a770c3ab02f6384a76fc52b0b453b76374859502d20b941d083790f12207c3ab81ca9db70fec21c4ed9903e207276bc595072e06b40e54ed5904213743e2c80f0f893b4e2bd8ed18996147c26e8ecf9c763812766c4dd03063b2e3e1881f0e7d38d671a84dc9d931c042d18e2f9c5e2072763c54d0e013b1634c87009d871f943ae4ec1903e1d2a75fc6db1d7b1f8c3f288129d770e6c70a8eb987763ade3aa88270f213ad60df8755104e1d22759c16f1c251136226856a9903165c6404219805e0862758c58907be1392757c531030d38962258e248c2b029c73046138c2a184c28d4e83841618547414e9984160d9c1a3851b0c2a3a62756c03901913aae4098ea98fca1d12753c0a70181108e2f484230c51032e057856a818f031c00380ca9d4b18dc1424e9d841e3a72751c5f30d7d3a860728e9f80ae146a74ec11f063e399a74dc58309cd3a6602f82489d2f02ac1434e958ad637f422e80c89d2700140724e91841e0c6434783009d1f0ff421c4e8d80720542745c4670ad53a2630385ce9d0f0ffc0104e858a6a146a32ac6550b9d3a0e02f824a9c7f010471f4e81836e06d40104e7f904e202238cc719000539f60da8388900b18fc2b543f3879a11a41f947f78a6a139a3bac8170ee91c960c387250e8d1c7e356813f0e3e2012325c62d0bfa192c2d887f7102e1fa273dc3cd07e539e602f851a9cef01641244e5f848a091c00785bd05151ff61048e5e8e471c8c3fe476b902e1daa73ac209008617dc1174e73879e016c23f860f080d18d631986350ad539c600b827f060539be31b828685cf04641734e6d879a010c2fb83ee8e770f3402185f707e104f609e871f8e3e1cea0abc01107fe055c735c53d08711e8640387a09cd31fdc3264e678d1e0c0a732c209008617dc1164e638c8202c41444e618c7a0a1a72fc2fd05fe00242db82309903160c29985ae81db209c3aa40eb81d6003c0764c7d8d1e0c743614c6f8632316e19c836898af315c6378c7d0552320262bcc5718ea0a8c6384c57856a0a846424c5598ae315464082a518b5315615782a318a9315e6428c57057631f272ec6110c6219ca72dc3bf1cb3203440787949caf204472ac8010f51394e2cb8539098a16ba728c597099a14cc28d4c6d84b209446364e4f8b2e129422184829c4f166471344238856108c28d4e4d86fa0c142e2828a9c9718fc1434e498a3615ac723c6910da9391637b86f50b9d390e70b81e71c8306c4010443b87fa0ffc12644358876141421a4e3f879a13842f983f29c7b18ec31c856a9c771f7471cc81f0f8538de2bd84db1c6b06f4719c7c5101e1d32718c74b1c5f207c3ee4e2d887e115a715c627087138a62cc83fb0886128c2414e2787f6121a712c3fb0b2e12ac2414e238de61c3a710c44308d5387e31e828a9c3b16542988161039e061c70dc755104e1cf270cc1a706f10e1e320856a870b0e1c2b483849c2f05d40d781e69c2b16540d18e088caf195c33285ce9c2706cc0f04e118726383e17283329c1b024c21b4e0b8a621b6a704c39b1c05381e0cf808d06cd38162c8851f0ade168a701c169039538062b8849d08ad37fe2b88591093a167e295859e9bfb0294054856a9bf7047c1804df9840608626fbc0390185) (ReplayFast.packedGroup 6 0x15ec7e648198b223c72403c591100d205e2ca8efc82af00140ab480f8b36390a406c4cb1c6d200629e900e8fff15bc76847f98b023c9a3fac20f1c991fb62cc8f288433178c10c47eb8b223cda04fc59b013d1fa61068e5e8fcb083475247d984ae31b23cec0191ce10b9e10382e6839b16540e645a78b22169a174c20705d10f661e583d887b70f2c1ed43dd87960f7210bc203042d11ce2c9847289bb132c26e44d9899613622d2c5910b4907462ca81d0839316540e441cf8b2a073a23cc59308f111de2c9847688e3164c23844758b2611d210dc2030435085610182148f1b1e743c6477d8f3a1df22a7c7e50a9d1c863f287208e671f9439947518fca1d423e8c8190fa11e7e40c879e8ec720643b147d790321fe23d8c8010f611cc6400873089ff203c27f47d5901e20323d2c81f0f491eb640f87ac8f9f209c3e74787904e1e1a3b7c8270edd1e3e3c787f48f471e3c3d143f98fb20fe2394c7d90e511ce63ff87388b63205c2d84719902e1c622d8c7e90b611f4e3f685b08fa31fac2d8454f8fae153a3e7c7d30a9d1e963ea854e89ff1f3c27f47218fa213fa1fcc7a507f1000e39080028e371c6c001423d840a08f2811c169039716540e550218a5616862c885a09a5314d42c48d28a03f05bc0f0501d8d9a382a704c5951c11355e2c58d569e3f165c78f4fed8a7a3fb217ec20f05f93ace2cd8eb29d2f083474b4e77841639da30ac20d0c2931f62fa8c7c9ccf083c733443b841610ea725c20d1c95387e1068e1e84630824118422f841208ba1f8c3cd07e11a5e2688696824b134c092422b841208aa116c209045908a610482288497082c125424d84160932141c20d050516be2cb85ae8493082c12442478416091a122c20b048913ae26684ea89cb133427244e9899a13a2227c3d1089d0fb61e683ec87df0f341f744838b32120a203c3cf080d0a2e106828a850b08341424289841a0a22143c20d050d12162cc84848903166424044878b32121a244c59909110c0e1078302860b083c1824301841e0c0217fc20f05fd37ee1078dfa83cb166c0f241df8b36077a709c59b1c2507862cd81e083c7166c0f144b78a7212da7bcc3ab1ef1398e1068e629c2f166c70b501b82da067a80cc0370129079e2cd81e6a02f0ff428d50138392152c239500787f612bc21c4fdd82ca167e2958591030e3c6c2cf47258e4a1f9a7cfced500413c8e0b283369aaf133435a8d569e0704cc7ee441d8c361072774c6070c513b7e2cc83fb0a353b562cd8ee88fc7018c1e984328e831aac3a044b78b2e161425b85ae8f8716447cf47b38b023c0a3d4c6ab20251d163f287b28e83132c2c087408e871f2441147418e0204e476a46dd8b223b7c3f187df0fca203c40987411fdd138e2c88f22830b01bc30d8184883b13340378531200e13f427c81870e861d1440087e50f52204c20e86e107a61a6427141858a6204bc7ac86dd0f8613f440f873f03091b7629886a11eb23d3436e501581ae036c0104f598a6216047ac4fef8a6201bc30d8fee8eab209c3aa8e02a02716047e645a38b22168a808c1a31c05403e263808f033e145c21c500d8d9a1b6a805c6e91d9140267808180a00f1334298861b200a1b7c27d8811102620043f287a90e8a10740c083d3024e1392802c53100de186c0c38eab0dbd400e0f68ee0a003165c0f68eb2903b207c40e87009fff167438b4ffd8b2a05840e54ffb8af604bc7814ff9872a0ef273fc1271e191ed673f87b49fef1bc437785ce9feb12a42354e338ab215a438747a7901e1e9a26dc4cb025e3c0c71984da9fe73c6c0c04e1d8e82203c3ca83ba8f57035470e47478e8e106c3ce87aa8ea71e743a94ff18af604bc0c08eff1e053fbe7eb81869fdb05bc0f48feb811e067a7f4cebd0dbd3f9e0d78e409e23166c1fd84af1e213f9636686de9e5f14dc7974fe3817600827f0c4cb09b53f7e0968fb19f620f027eec6a91d993f6e0978ecc9eaf16547ab4fd98b2a0efc3c88795104e203c3aa880d03963f5e27e86de9fab3b043c947838eb2203c3c18f969fa70fdc20f4fd19f761cb271ac57b1c693f3e3cc83c09f9b04e471a471d80061f6438e4fcb8aea068c790c5951e413cbe35c8f2e9cc308347304fc982c2060a273c4cd0b16139a7e3c08f1f8b131c08a4fc380d2061a7e0c7dd0e97207c3a581c09ea33d440cf4e038b2a380a7dfc53d011e045405180c9007a00e42198fbd8a2e067a7cdc7111f351f263f287c88e6b1e7439a4fbb904e1ed27dcc6f31de139be01880c0831308347374181831213c40c04fb78efe1e427dac54d1f67150c0df4fb183063c643ca4faf89e213bc19b4fad8996148c09c86a90af61372694c4cd1a513ac62668eb09f57186c296806d07ee125420f4fa98fce3e9e3cd83c09f4b0e641db4fa38b223b9c79b4fa185a63e4a7cfc1651e393e4e2c88f929aaf0f9427147f7899a162c35c87f6990b32146b982531aad3e763bf87da9e7b149479e4f2f899a162c7974f9b94fa2b245678f998b223cdc3f187e50f320b4c1e04f97846a0cda7cac4ad1c4d3e4e7728f369f230b4c1df477190021dc27c7c165066a096c0c34f8d8cbe16343874f8b82c23c5a7c4c1611f0f0e7478bc5951e2d3e162668f2e9ecb1b6c7b2881c9daf0e5c0b083bb1d6e3b5a784c59505ae033c78483bc9f07)) (q (ReplayFast.packedGroup 6 0x3742414a3f947a123c51f504b8c32412a7a3d07706ca1c548b391a523061aa42b781331e8d460e83b91a506ca460c1ac8f6b127546ae2e286c2a2f302448bc51a99a5a33ac1848d00a34b1c4c1b2871522ce41dc8c18359234a1a8c2b985a30fbe1f5436d86cd13d1469e3668f64a34b460c50d51a3835e05d40f047ff8d561ffa828c56f20a140ce0d790329dbb06b476e51a18f0a3b0c0e85077a3061c541b2894923061c541ac8a1920ee05944f55077a2a241da8cfc161224d460e8c183c9233e0d641b28715132a459c354857b0272454c852519f825a33aa8cec61d00e2466e39487f2a33305948935197835e15aa8cac0a7232700c40614475891e10fc23a4f698d323da283dc52320f5383e7079185215d45f6099917ca1af14e486b51918d2a0c02823c179208d463e0358180930f148c2968986a31b1b344f7518b8e421b7a7bec6a11ef9462626280910a7210e28c3c53100d641827becf7d09b1383e0b48e0ea30b3b0c3c2518386ca0d7c0aa51818d46402a707c3a11c1d45fe2b98f64a2fb15e4766477b8d9a4512188c4dd0ef60c428bdc6490e0545e631384c7086945de3668b449ecb1a8c7b251758d461a845835173851e0a546d04293852636e28b8c5bf0d8545be01f916d8bea08c28b5c3a5073e29728b3c52922cd45a6330829e9df7058477d8ffca2cf148c2988990a2cb1824303851aa2c71eb422c514ba29634ea8b0c5f1053a08c28afc6cd123545760b28182a2b71aa42bb90a4a2b30f547f051578d9a2cfa8aac6db1d7a16828a9c6cd12ed45463668b42a29f14c43ea8f190dbe13f40c1514d8712392c1c2504f87aa413a8a5cd2d061634028a4c29b031143f605390fca28f0a042e751458a461a842bc90a4a28705947b4477b8f921dea7b2cf651ec145060d3913f8b02070289ec3fb095a10e289dc39b02d244e640383baa26f15d43f58e31218d445688a8430a26b04b40c151338cbe388277cc1691df138ee71d8faca26301a40c0415b8b1a197c235415582b600240aa512f825e2062896c6a10db544ae0d2871ca253373c07b8db0a24f04b440c40038f46000a892c03b0181448e0558020a24304bc81d47558eaa1f6a88fce3109c5447617985cea2371a3c3615119814e0a1a39ec77f0e79445e2538484a22b00dc73d511387a215aa888c0d50391443e813910d9d7a3812885c56f0b41442635090689df30e9477c51078c8202c4143510587460732881c1b31f7144062f890ff807608c287ec5b5050d43ee31885cea1f306b41d18ffc9fbb01a47ee50f78f461da287ac5ef07dd43ce0d880e103bd43c67dd8472a1df410440550ed8346072a875c4bd190143a6203851aa1cf034482f504f8aee38b482784d8a1cb161425e85aea1c713f436b50e18d5604e467e47218e42204a86fc74901da3eec86ed0b10391436e06781cca1b316fc35f50d78c4e130c21c478d86f21e3441250d5a18e38c42d150d39e0a168a868c68d0d7d433e05180c0a19b1f5436d50cb8a2a10e2864c3fb090141067608ed92081404e3ea87a72025431e0d181be8f9f10fc3e750c5807a0fb2861c03d0be60fc2794c3f71e51414682884dca183016412650bf8c363f9285ec0d308e538862538e209cd316c473450bb881e105464950b99dde168285bc2f70d2d42d62fb8e7a9ed71b347b550b39a82344412a8d048fc31eec3f050b189f611ca857c3a1035a408a856c3d30d323c1a855c1651e7942a61ef8ed0a14f159438750a59efa1372851c03d07dd1ee678c87b8a14313f42cf509f9c721372831c4ad20c5419e2bc81330d56137220dc52f0d3213ac1e990670835427612086d30c2d426e06681e6a1331ec43a75097809e025a84ac097212700440a850918f761d6a847cff70ad5423623280c4a117060c844c4fd0db5421e2359085807a0fc2841c57f1d821eb40de90818a96115a83fc039018141f67658180a0f73eb43548f7ca0f3111423542ef8da20bbc34b50778d5204cc7b450758b9e41ce224866f090141c60d982eb1ef20e241c286f71d2d1f5e32687d70fe141be0d981e6a0db005c0a8506b8b7e1af2176c17705d9209e0558e608f731d643dc8826a0d34184755901ca0cf13ec0c3506589f6106a73fc6991cfd418e1fd8482a0c305940c3505f87ee11ca3e8c7d10fe1417601b83eca0b711142b54c6d82fa31b282cc1610346072282bc0ed0fb6168a82ace3b09b1414e2ba85a303461f6c07681c8a0a338e43ee85a2a09f1ec43e3504d8efe383a825c23304ed41263ee85a0a08f05d4010504583ca410e0ef81b3075941067da870085db0bb4092503f8be60fba81ecf4d09b11b1622184808d831b142db86c0a077149435085791e8f13747668e3909fa3d1a81cc6cd0a4a132c3508579203a202440587cd1c72102c26c5037887e11ca81ac54b08e540ce0ba8124a06318441264efd8afe04bc79e83d51df940be38e87d2a05b10343e64fd79e321f542988fd71e7940ae2c08ef2a053029c0645013a0261b5a813c6a12039403e8078186a04b010c2fb8230a01f3c64807501389f21062807c7df0b4d3f3607687db0b4d3cde29885a69e5310fc2384f1d80820fba77ececb1fc13b461fd84309d4b049c7874e71806600dc2724e5f80aa146a726c6991c87049c2744e37807e13a2636c1770041209e2c99012903f) (ReplayFast.packedGroup 6 0x3c7e29d81f51e3d3f3606884971f9a07328f5c3f7092611ca8f4c68f0601479e01881050349478e3388401090147862c48443094e196c8dec3e908d5423e2c6908ea34b149c2d3464b8ba6192a8a7c4b50d09430627684fb0b423bbc0e550a982f60ea40f781e4a14314dc042814b033d41962ba90499dce168a80ac0a705153dd601b85e9085e0fba7b3c29700760322634c58b0b1a39ea633c00b0032030237ec6fd04be09641318c668dfb1bf4130825518e11bf637e8c689d273a4c0614f438bea0c8c3614d5f8012030a6a2cd9f1aca0a3c6db4ae581d6018256fc0050022054a56dc01b001a032256ccdb11abe0a546e84ad78be208b251ec7350fcd08ae2fa822a9473084c189c6a90625275601d822891131b241b5488580060daa429d0b90391213e39f877d9d8204fa39bcec120910c4e7d681390f961df418947198c7a0a1237ec25b1a891a6e88f8f748c8f0e7c11a8d0e89ff005c0ac44559bfa3f6c06043f98a463d9a0e2c03902b106ee30890c0827f06ec2a281c480070d941af800312d9028629485a280cf15042d04065824e46ca02bc6272279000e22a83d3079a000c1e48715202a14ac37e86c909aa0d7c1ac824f09fe267c4288853109e23bc4e791e50d9a05948f089d50fb61f743ef8535040e0f9c3bf87d51e323ac44eb901d1fca41840c185590ada162c24e806700ca277434d83f9066a0cdc08c8391027e468c0f181e10e6e015c38c80a1004111560018715202a14ac364835f06b2115407889cf23ca05948f089d50fbe14d43ea8f19203a39340c144558006478a0b1c5710b41000e27f835f000624420afc0e301c20082001c715202a14ac27187df1e32000c0b2818700d6206409387dd1d820f2437e86c906be460c34c864702be1154274850902c5191e8c1852b09c61f7c78c8165030e01ac40c81270fba1eb47608a3b0a6a081c3238a3c88ab1c5480a800323061a6436481651032049c22a85091e1a156478783c909fe0f140f1859f807a069222ac35f0d921c5480a83c9000614ac27187df1e3205940c3806b02be460c34c8819024e1f7476081631e1a15641e281e0834b028c06141639e4a14d457d914115c9057e0b284e30fbe162c758853515f9000e38a901509c61f743d68ec10aea0f2437e86c906be0d6451c81a502c62b6422a84d50aea138c3ee87df110a22240b18ad90006049c3f387350faa057c2ac858b15be2b6c56b806b237a167c066815d03bd2b6e27187df1e321f54295853509d21a6437086db2016186427e8ad3030e3c9403191a480073b04001908282c7138c3ef8f190f4e1f542ba852b02c50696245849d093e125c56c8ad721522b6a0b1c58902c6057c09391d3030213f403586db15ae1a6469441638a560f4c1ef8ad700d641942cf415f8a56139427585350d322b5c36d806b2141000e78c91d3037a453c0c0815f02c606942eb806700d6000a3f7c0a70185191e2ba869909d211561e98f4287f31eb42c885d50bfe0fe430e84550fde191c2d851e58a56127c03585a71e3641828f1c35f09fe23ba001c00307b51f463e8861ca3c314ac27185a30b4e23bc2b8849f13ae081c4ea51df8416082413b51dd807e13aa8edc6cd1471476601f804309c93fa67f485a0a3af16ec00585cd02a21afc78651d18d32460a27fc35f06b213fc5704bc98f1e187227fc6cd02ca1c5480a852b0dfa1644364835f148e277c0f78575230620642718699024e1f743ef87ad0faa3c6436f818723a22f2427f51d180c618641fa840d15fa14d4103900709d210e45808b0507a6122c716514387be45e2758c7d51e324742103c5351a523ac434c81272285081610282070669458e8b187dc8dfb1c5480a86c906ca0d7c1ac8ae112da0f243898b1102d21b3429485730b461f6c3ee87df01da1eb43ea8f191fca061c30c806313be068c0e480cd23ae244408a84c1098e2c0437e8afca3af018c03580d115fa2c148eac535227942a631385352151151e3ad87bb0eb2165406883f709fe151c23951d38a62060a8e8c531203a39fc0c151cf8a66160c8e3868f1bf647228a1c6cd228547362f686bea39714cc2c191c59e0e471478651c98d7e17cc27251c79e1a3c1c08f91c5808205428e1c5570ab20e2a715c4c71c55470600280c2a37f184c12651bd893603f28ddce172372079c40785670806120a8dcc51702f2120c8dbc44b004146d624384850a2e159c0f351b38a6a3ac28d8c1ef1c81458629a8438a02b0d7c5874fdb807200f42724e41a34639027a3c5e504ed390680a8969a34607940f181791c81021e043807b00411f4e01d91608d933d1c38a835f0d9225a4583835915ba1c4c58685790d4205947ed89da8883028c07443f98a8e10fc22087cd0fa6012c1fc50278a56168a364c35f1e8e1b2458546fd893215cc29585910b3e103420a87cd0a8e115a364c9690a560d7c7a38359049e15bc70287dd0fbe38e476c87d523621a8481386db09b213743708885111213f436486cb02621bf420784150b3d1bf62eb861d0fde1fc42d8879f0dce0f6432386fca36325a43898f4706be0d6456f8165225e27728b3c0910229443630e878f0ed125a61af87131e8e1c541b2835912d2259c4b2896b22ce1b34350910d0db546be2b2846aa35b06cc0f151a58a12145c21b5183a03a3af427150778806))) (q (q (ReplayFast.packedGroup 6 0x156c2cd8c050711178661681ff0aba156c01d8315045a43f41c6402383fe29f42888c2d076a0c1c28785970aa2140c38b8dab000a008c7ed8031007a00e4626867f0e161a0421c832905d6092c2fd86510bc2086c3b4878f186a30dc30e8417081e2e82328cbf917ea2eec5f88bf309ae103c5514511985a0ed40ff850f0a22165c6cb800b001a00c401d803917ca29f438b8c4d0ca219dc33f870b0cb2185c88e83289b2f365c6d5c3b50b2e1c5c6d58c19189a07fc32f8bed051e40a46064d9783fe29f41da85970e2e365c6d5c31506420c8c6d54c2d876a166c1d88c2c9b5707fc2ad85510e1e0ca432c822c98a30a3c5f64c4f80160322626cc3b18320a545f64ad780762b5a616c3b506370c6c6164c4784da1a122f0c5d10bc617842ef8c4f18a200f41f94c45814e0a0a610c5eb181f00ec1164c09821e07f25f3c3b517cd301e0fd8bcc980b0d041d94c018c16091a5f7c68905d12fa63058341048d2ee62f38628974706b47fe4b9f8bd609d45cec03504592e6e17583b28ecf01c43948766972b2e7412e8bec97272e4c5d1825d17e92e4e12f8b9285c3093c5e0825104be2f0c1708bdc95432fa45cd826118410f0e305824a85c3182c029824a83ff0b84127859b183207fc5508247048a0f0c3058053053247ca550c1ff18320b842cd82991542301412c82ad0542311c6268df3181d2a861548c0087870ac48fd8daa85330f141d941ff86a60d5c14c81ff0aba156c18a8341071239745fe429983fe156c28885970a26154418a832306a20a6455041ff98320b846038b9f03fe09445dc41ff85c230641e1835706a62e7c5ca85970b362f0c08781fe87870b8460c8b9f180e166c5f7825118120f0c1d98c44878730641708b9f17de09446038c09078631161588c0497df0b8460c8b9f180e2ee25cfc24f173e091c122860b00a62fbc5fa8b9384c62e4a5f7c24f04be09746224b9f849e0d4c1a08dc106362fbc12f825d188e30745cf4bfd97a20c6e2cd831b17522ff28fdc611048d47e60a182eca3ef016412251f3973e098c6234bfd86362d225f2cb9517fa2e6c1298be8972b2e54128825717252e565ca825d17c939762cb859b03f537062ae855b1de1365e5f68c1904a23002624c05304910f0e1e18bc71782093c128825f04ba2f0c622c247048a182c0298ba2984b014c1224c1d80a630463058248980f301c14f8df323e62fda603c5990cea39745fbcbf718222f9412f8c06982309641288bf497ef2fa4610825517f92ee65f282ad17ed2aae06a8aaa975728c41d28a8a954b2ee45d582b115492eae5d58c1c97732ee462682af18492fee1b181fa97cf2f445e2c5970b3607f214cc29917671c3c38b4bab85660ab45d98d9718092ea61d18a68972f014c54fc61104911dce2cd83b08637166c1ce839514b90b8660c8be7172e16642cd82e101e203cc5fd80eb0cfa2ee2170c28d18322f9c5cb8307153e009c10a87630ee60c6c5d48063175647cc6f9827705c20ed45e2863d0b3219cc2fd85c11be647cc14d8307051a009c10a87690f1e1d843b5855b0b2e154433e87170e1e30446248c47188a177c61ec4170c393046053820d0aba166c1d9832b06ae0c9417689090b2e166c05c802103f6011411e8bc2978b166c5d8c39d14612eae5f38c3c97530a7c2cc859b1752028c07780eb00b2041c5e182a117892e5e5f38c19063616642cd8bb1053e2ea40518ba701de2e5c02c82a117292ea62cc8c111cba37045d582a1175137061528dc0982330441528bb8974f16642cd8ba6a21703c40754bb197ce306405385990b3630f45ce91f318020aac5d8804f01dd2f9e60c910b17cd47d61aa83b2a2170ab41598bb10b32166c07581071b2e2f0a5fdc5990b3603c407c91f497cf2f9c60c45fd8bfa18725f3c5990b360a9c15682b317f62eac02c80a301dd2eb607880c29543166c55083b2974f04140754aa585862ff46cb82c717592a7e18d910b153e2f9c5f48679054e2fda550d1f707612a7e18d910b153e0d845f385970b362f040fe810717d20a945d34a9f8b2e166c8fc835f17ea166428785970b36140c5e081f9017a044c0878bf308722e4c20b8aa51542123c54f51f983f62f02885c31b17d2442c6cb8ba723e60acc5fb51f38b323722885c5990b36442c5d380eb020e2f02885cbe505562fa26e4c63d1b9137ce2cc863d0c0a19ca6d6c0ab1c3d0c6e14b831a837b068c2ba81bc863730646d6821d1be60c6c8f9910aa3ef15742ad91f6a3eb03ac5db51f38b322ab44848113017a041c554848f176d442e10e859715650c6e6f9821d23e60c6c0d685990b2e2acc556849722162a2c8fa87db01da07341cb8353153947d62cb8ab30a52169a885c597156606b41d085290b2e2acc2cc8fcd15590c7628f910a863708742cc855d0ab6165c2a8850315662ab45488497071a0e2c175831b063a0e445458f0d02d247d455751f785d60e328fac51f22163bbc0e751f3843a166c5184df3854a30326e4c6110ce537061558bfa9b5b087414b8bc5178e0a9c5f18bc7054a0a845d28bc30c2239da6cbc5990b36365a6d5c5990b360a8c1578c111772365e055805901dd0cc61988dc11b2e0af46e44331866237cc1538daa86630a8c1588dac865f0cc427e832ea3e3017c02c8482a3df1c4c33551ed885239b23d1c7a30e55) (ReplayFast.packedGroup 6 0x9641dc52cd8d4240f2965c39b02d24a9a964cfbd09014b1e1fd84af241145ee2be917a97130c1c8ba86a917114b1635b86b10b9d1f8e73687e307dd4b0e72d86da9f070e5c7798f8307754b06320844ea57f124471644f79c8a15aa279c0d1087e15f42ca81ad072e1ba40e684f30eae13dc3d252bd8faa4222873c49b087e439a95dc6cd23fd442681c9108867b0cf428d4e9b8a663a6a255c53907f612ac219475d82c21d7295cc21d06d94ade113829e9d0f0f3c74352b5873a4ace16783be8fc717bc14f4721899614c43f186db07ea1c82958c5331fb649ea88ac4ab07f614e488a922a8fc714c436d880b102638e475484d90fc6061a856c7d50f4e1b848568418a44f1e541df47b980d603441fb87b91d5d3aae3708eab1d5d13ce2ca843f01a2124491381c909e61e943ab52af896641da38dc6270d0906a62598c80809b01340d481ab0e361ce409d46d9887e1b62956c39b16854aae16c83c0a44348841dd52a3a54600825cdc38d17360e2a954c1cf066e0aac1df475d85ae1d72953c57d2461199635a86650e1d4a9635a86590e1d060e36685310f221e543bf87d51e320ccc80e830d03054a8e636823f00f60374950c40300c14a7e2dd85cd0d7d4a760378186a53700ec92850d98b66436294cc16124611e363c68ef2a52f16e42e586bea42f17042e586d5242d429629190a48913122433e8482a523028c9485295874a2d0a949c29707194a4602780e4a16b010c85a528f86424a3601f822ea517100c0105257807e495a944c0a301c94a1e2da85b70df14a1608f8302a50739b463c52818d161afc2d986d4a4ff1a4c36a527d848a091c02e8612a4f714cc74d903f06ed49e62148e7107dd49de058828aa4eb0ffc6d55273823e0c5c1805271823e0e22937c5231eb549b634686f8a4d716d42e286bea4d303442395267809e0252932c99507aa262a931c5b50b8a1af21a5c03d1cf50d261a583490a354986281856aa4bf17b42f784eaa4bb0ffc21c525b8d46492292cc0630229058e2478162a4af17c4118525581ba0452062c0a70189494e13f838aa4a317d411742e982320ba2927c59907f636aa81ec61b0aee0f5481e524d8a5215c43549054a49738bc77952498a52168c3ef87d51e32422a82ac49907aa41542d052478bea1afa922c6490dfd490e0b0911ca483434435f82f7071146ae2da91aa89bb1aa426e523f8c3210d291ec27b06f548ee2b89026a47317d438752379f923c6c81352359ce2067a919c39b072e2c728b7d16f14b948c61dd8f170f26153476c8f5ea4433e0c37f515ba2b613f4910522f9f060ef2916c005000e0392915c53909563b6a914cd2f0b5a373a3aec0cf073a1d740e75227887e03440e49225a12211ca7dbc3bf1f6e0cca16ec2dd0781488e1718328a44315dc781521f8da61004728521d9a3a16b46da4e1b872e05845d18e1b1d5d486e29886de96d31b345934af795ee1a8c3508af295ef2bdc3548b68a4330a242da8230a42f0f3c267851aa42b02cc05c8020a03714dc0a2901aa07b148c81e521385e2483a908c5b50b7a18a2907c16d024948360b88060a41736cc6de84d719e93ef62828fbc9ab30ffc0304c51811e3564628516f872e45ba904c4390866481e2f48e7aa40b013c018809890b714f40cf809306cd215626185ae8db3132c2bb87a480ef216c42e802080eb215c42a8020800301d4000807689df1b6427786e0a07b40f4370520382e202040cf52018a7212ac2d751ff8afa0f547be515b8a6204cc8ad51fd8a0a16ba8f9c4c722cd46de25985af0a0a1424241917d8ace077a8acc57722b145be1c98a54a2c71aac8be51498afe070289ac165226944762988fc2a0d314c48344f09873a3c22149c28f0525440e2988fe4a0c314c48304f67814e3d9a4c3c531130d43f60558282a0cf0eac8814f458a4a419a10cc203043137060b78dc086ef14cc1bb4ed1864e45ba6abc5351aad3a162c08f449cbb148c3a04e0d8eba07326f9c487090a100c8db4dc183d63c926d5c4cd1d091d063d4854d0e81365e0d9859b0de616342b54d778366077a6a6c51f21a9223e21f91ea9117353444586a1111d35662e085b90fb218a26a6c6a90d46234263cc5330b063c1a5fcc3cd07a2161425f846a97eb0f342e585b90a6e1394783814d0d7d1f662638bf88dfb1bf45fa87d91a9a097463c4c51879a0f3c29e8436988313040ad4c3786fe15aa61ac6d50a3530c680a829e985b14f41e683cf0c4e3832606c6f30ad5301e253815b879a0f440ad4bfb8ae2123c21f916306392fe61e683cf011e14f42194bf58dfa322c6ac82531aed2fce46588c107aa23525f8c0d90896120a5f6c4ad1da10dde2c184e486eb0ddc2a683748e0b00140a846ff8dfe150c3824bbf8b2e166c0fc4bbb978e2e941598be2974314445c9cc1918a23032550c55107922f3254dcc0115410fce01e85ef07e5154660c855117da07fc0118ac90aa20a3c6268511181915462cb859b0aa22fec5e645518a0607fc732855106421394191802316d62efc62084d718612a5e54b86a115351786107820d07191446053914885c3190c2e740238b2e008c1da83630b36301a011c5110bc2008c61683b50ca20c64175836d172606641708bc697270ed4550855b0b2e154438b867f0e1d2a865c98aa0954716f414346518aba)) (q (ReplayFast.packedGroup 6 0xe744cd81610a623ff477d8759025e3c645c68eaf0a66160c7998855126201ac5bb44bf897e32022a3c15d12cd13ce1cb9064860b00b451142e780f2485211bc5790d423bca102d299077506ae3ed877f01da2cf209ec5b9004104a61ce8fca809b07240c380cd24b100b689d802d009a04a417389fa825304a43ae8357040a12f4094875d005a01341ab82050962132411b81ad072e3ae409e81aa846f278424584c90962130c11b42e78d4215e47c1423793ea23c42a389f2827b14ec2c1814d06ee3c342f99279033e057478b404d805a04a43ae8ebb009a1a841ab8b1d0b023e0a026c02d1d7604a43ae8357027a081425e804c840b3204370404d9d7604a43ae84b1009a06ae2798b2c827b13246408b3e809b160429d817f060e160c0a683771e1a17cc34c86b324f2406c1828f83027900b6094817f0eba0c1c0d58237005a0d5c4f7402d8d4215e429184cb0b2a1b341cd8169201a3df48a28809079600b4076877f0f9a38240e78205009908de094853b21ca1d7409481ab0a461a840d183571d7615e411b8b3303821d343a987c5104a136437f84531a6508de1ab84c909160d8c48d8a8b05be48720d5c1ab143a04a429d90e5046d06ae64084bd035508de0d581290eba3aec1ab8b3e83570dc4094853b02fe1d741838c810b0605341ab848b06ee3c342f9927920363a4409e8f3310aa28344f788f90962151c50b413d9d7634b46308ceb05ce0464012813d0eed04a609484bd096e32044c385950356058411b86e11d0a283488489ee8dc32cfc75d8a1c846f05843ae82370d423a14506922100de186c755423782c23e1c50e41ab8eba04a425e84b71902261c4ca898b129a3aec4bb81a30356186c1aa896083571a842bc8d430dc104c60e780cd022904a6094898d02c204c46408f33091612c426192f682632dec7428a1282531d742ca857d0f723e240b08ed713262874350903b026204a44ec853909861c8442a86cd0aae15644fd89ef05d62194430830707120e441aa89c505a63d5c68d834103560b9c6858777046e1c724ecca1d0d4228344ec903d24430d544e24f8783463e1a7c4c94d03463e242618995129a068c35085230afa0e7469992211e2d3e264ca86a10a4615f493284d90f961d4c0e047b999023ccc24584b109863e2497d88f9142e1ee45064f898afa2534475898f1316068c7c453039bfa113a980c05901c94bfe7ed80c29e53123479452fd887e426422b52fb873a16040d183bb25e71d2c3c9475da5e61d74588526f8a524b8a4a3c57924dd1d761da871725e64bec48889471602161425e85af0a761d744b652fb876a1c5c4a392f316023c7c875896d1616058474289dea5e70ed49798716a5f3186c27752f585be0f02979d2f321d64bd297bc92916e21ee45bc52f5a4622e3440f8a22a5e748c44a38b80a5e3142c2b552ef87be14d4743807d08654bb62bc8ef2a26f049c89b522f8dd248bc38051fd8b0a12948fe86c4a5d7131464052e98a7616ba973c3e918f145d68ba900ca5cb1b042b2855721a20fa42f6846aa5c715cc2d152dd8ae645562949154a5b31f54277454781a214b4366839b02d2151c0e747b982c21ee2918c39d24613e9e7d38814a54f04cc81d52318d460eec3ca87d5211248c42a28f16a11313c48445299a5323c5a751c4e51d463c3258cc25f1a69251e9538b1925b2251c4ef857d03464b74970c5291f82168a96ecf091219251e96c92a71632251c64085330b06215425889df0afa068c4888afd1f122c1296cc3b5128e4b5e7998716967b1b3459e52cb85ae347295ec39d03994aee7b181c0a1bf034421f90df03814a9e58c839d0d464a9c1dd92998f2a439e27892bc9fd70e747d14b199632251c5c78feb144540de7ea83c09fd715fc0d185830a663204799885509622ddc4988b871f13439c0e087530f793bf60d18f089c6b0a941bd4ced8cf212124b5c1a312cf0e740e5494792ce2c2c360894712ce25ac50e8ebb034615f43518b3f1c6a05544ca812d19d938d65b9835d155e186c2778d438e96202a4b5cb8d12cf251c360896702aa148c4b586a119da350c3a092dc9a874b644ef496b8a46288c7f58afb12d634fe0b08efc93b3148c4f792bb1419259e29189470d8240dc350896703461d0475d8e35024e44ec29d845115fa2b841ea81731a7e41740cf4967a06e251c4ef86a1259627bc506835d207a271240fc5230d52207a4a3cd4325ae251c4ec89671327068c7c449479a864b5c4c981550d821a8c6768947161304b44ca49478afa251c1ce92989327264c5848a1b25b7058409681a30afe4aa296bcd4302aa4b5c35086c119da4b6c96fc9df25bb04bc4b652db8a461d0496cd15b12994b5e2bb8feb13ba25ac09781a302c24aa678091d29fd7148c8ad86a9103e252a6a1cd4316163fac36086a31a753fae5c68d43a06e350c7f589df1d762b827f5c1730d42148c29e89df034638d478481271fd624426a1d0370d8244ec35084c31a860e7435085770a464a9c910d22109fa114c7be513b876a1c5a81bd0370d522c4281bcb110a46288c40fc1a3103d2cf61cd816925512cd6247903696330ed47ff49158a5244ea279cb3d166a24542798b18a5ab0f54291857709b145d640a879b07752e260498056961b2e248ba8b0ca5a71b4c80b52d1852e0312967c33709de) (ReplayFast.packedGroup 6 0x1342ca8aef15e62b5424c857109960f540b486cd0b421f6c3ef87cd0faa0fdc5768af1011a1b7c20684b5218a328a20cc8010b3a055c89b909f009a10647558b5d13fa38ee71d8e049d57013484f859d226e055c4008419249a2daa5e8c61b0dbd10662948aef15e612642b883d50b421f7c1ae87d50f4e29fc30d9139083120060268b61100216740ab8529009a12642b885a10fba1f7c76087d5140e2cf4026909f0a6e14a45e88699201a2c9a5e8c58b1d5520060268b61009a427c2ce8157167a162c1ae85290ae212642d087df0faa2a7430d86df09f214a424c85710b421f7c29b90ac82af01345b690d3038e427c89b8bd1246e14f404784c706ce47cc3138057014620040ab80ee97a348dc89b909f167a162c74c808f20362f441b35237a13e14f4294804d02e648dc4fe8f518aea168c3ee8ec11ea148de2b8909f011e14f40b9819f024e14a486a8d029d573aac786521d8fc21682909c3d516d547fe1b18a9ca27313e436f5137809a44b65b68d03034614a42ba85a30fb603b4701804d213e447e1ab8b26a21314a42ba85a30fb603b459390af1691434e0268b58a18f1b3477b50bf82da050c0cf509f809a261459e8711009a2db46818ffd8aea068c7e084e296270e8c5894fd587463f2a7c5c00b003a05427c4cdfd01913dce78684eb0a6a39b27adc56f02661aa49244e098bde39ea681c04d140d0e6e01385df043501360268b3d07361c4468183bb0f323c143f58e149a07068c4bc92ac87370e6c1ae8d028efb1df43c94d03967a1c4468142178bbe085a681c04d1fd60e744cc81a31f1506ae2c681aa900f1444342404d967a1c44510804d07360d74403404d967a1c440268a21073a14b44a6816122712276272903f1e190e6e59e871107362acc44e8c63834625e62ba92e0913b27141cdc89d0346013430d852d0735227659e804d0e2228841ce861b0a5a0b4c7ec8e09077d151e869879887370e741698fd88357197c711404d967a1c440268f5b03560e6c1ae89791a06227475d8546913b0d7444e808f18c62cf244ecebb1139385675d8b4297a3023c31391df17a1340e0d58a2098c7162c80d8e9917a314f404791f31c56028c743439b92f228841cd8b0f103e2e2a59dc79307810e6e1b38b3d1aae162c74c822f011e14f40b98ab3073a13341cd83431dbe0e740d18b8505a603547064979838e0d5c95683b31a5d1b860a186e08a8f2cec40f8adc83573d6c02685470356201e48a89ee835706ac29e808f02e6067c09388070a5225e44ef8a1d0fba15bc354909e900f0e7440383bf06ba0b4c4e248078a521e543cc88070faa3c1427e86db0b461a642b88e1487372f446818c6283570d5c59e8f2f13de14a40b4839b100e06ac4bc45478fd61f6c07687dd1d82023c75581a30a7a151c0cf4e998a7a3f6a681cd031d32094c6874f5b96ea3fac5064e159a52284a704c7990a8a434a026cb3d0e2201324a2c6b91d3504a634c8e9a809b04a44cc81290a6225140948161009a0e7470489371ead38262988161167a0b4c55991f3019a073c3ac8f191f92049c3fb8a211e7a2e2a504c6af216d25165878a21025a250e4278fc8926f068c5104129809a04a41ce89370f221e647048a091e0a033406a87eb1c52251249bc3bf256a0b4c49b8fa3126924de29491f3019a28243ed87eb0b4624dc2b880bd1285382629487991e0a168c2b8898c941303b40e681a3129904c611f8d58825314a4026816102520e740988807077e48ec4bc82d31426450c4e24131873a05843ed87df01da3c640c38063098e04c24c4c20f041a0e124bcc7eb1c0a2872279c6b91ee50136704804d09e6262450481a3025e25c61ce8efa89e7262c70287df1e32058479e8a0c809b01345ba8a0d131605848938afc809b2dd45b98e09167a01344b88a0d09e62d2a4b8c58b0d721a04711404d9c1225e450687eb0fb61f7c0768f191c2a068c026835512e101360b0804c9c1314a4298898892f32dcc5ba8b3d0b161ae4704865f1c462834279812912f1382659e8a0d09e61fac3ed80ed226e162c35c84eb1cda0db4704897912d705844b54e0985d60ca259ecb3d1c113d462ba81a3011e3d4259ecf5b1f122cf27cbc6e90af220727c4cf1f0e2d3e0e294875525c53d6e0168b610e2e2cf496b802d09923d6c5b48b6b0a463e0c8ff8b589f0714ec2be808f0a461a842658b690b2a2c9c806816910123e0c7be4f5b8e2e2cf429d92d7005a05cc1ae8f891eb62d645b5903d15393d6e2be808f033e049c5b585231eb61f2c3a990c7140d3e2696b802d0d422daa59ec02d167a26127c1c3d30f9a0fd42194f21a036008277bc169074a3e5a75cc5ef0bda3c1a755c12703792bb65768a7f0f722b5274fc6a320191e0e0b483a50f06380a59ecb3d1c1300b45b741538072054a6a1c7b31dfe3f2268dd1b3064a34a259ecb3d034600b468d84c919023bdc5b54d1b805a3ffc5b64b3d805a281a596c4c7087127d634c84e892cf0e844b349f3a23e45024ecc8131e0a49ba4c3c6a1201525d602d8e9e85df1acc17749678ae63c82478c573246d2196027802090c3148c89648558a5a47fa406c4c708651ee629690be8ebb4bcc1de472182c205a44ba471d87aa2032370c1b524250c167ea83ba805b00b418286e11d762d12370c75d06ae0c140d1913b005a)))) (q (q (q (ReplayFast.packedGroup 6 0x27043518235098e3f1c21980591c7e36420e1c1f3011e02f480d80b901663a1c90a9203024e05341ad84af145224dc27c92eb038615fc2c08b7c838707cc04780bd25d6406c05c80b31d0e48549018127029a0d6c257893706ca28a427c81a30e6e070c3a480ed0efe074239bcb41165e160484c873683a305a41d281d1218e2aaa39bc08f0a7a2cdc71683d3101913e62948737137a15c429489e513da279c4e780d5087e1a8c2d092dd0fb613e487849e58ae2023c29e86cd098e10e430c89d78a523fa24deca1113ae279435186cd25b924de514808f03e6406c90a84af0a7a480c0a680b901663a1c1b2835b024e4bac05e848b022a10e40668619126e14a451c8a2b0d9a1b7c404877f147e123c86389bc947f431c4df4a2b93ce123c4f24937926e2d045588a1f074a431c0b481a3234124de49b8a87138205a41d281a30b023ad40e849378c3224dc4f58add0346160435181c325b21d3249bc169074a431c3c28ec3126e0742514c08f03e6406c90a84af0a7a480c0a680b901663a1c1b2933706b64bac26680bd1a9631dc24581150866016471f8a2914a2290c53b8a2d046a1a8c6bc8d4f04ba31ea514ca3f14da1a8c515848f145229c45254a2b949a28ac538c2351b1129b6538848f14d931de04792030a7a131c7e384390866016430c8e3f24aa476c5298a2f046a31da8edc5290ae616843ef87d50dbe13bc35191daa4ab29445218a77145a1a8c11a8d90895f12bc92a5099a132070a6bacec10fba16926a5c59b01b649f49064a9b953649f263bcc771a9609746ba53379cea08bc2f5843690a7068c294857510a54cd635192dca66714a439bc5750e6e06f2998c52920a54cbe047853d10194cb60f88e52a6574c24994ca3d01fd3b167628e9aa64f175c20a80010f460f62992ce310f6504f6104813d045d4b5e01a928d8bd608ba91ac4d3099a056261ec537029648d23cfc32725191d8e2e985ff1879086e2f187630f3e4b5c10d532381560a2a990cf7b1d354c7e7d681390f961d4c09f531d809e025c98dc00701d1107e27884fb083d3e1629b8f84a63314d47ed42898c7e0a2298bc5811d823b643d993131de54c563a4881b0f6640ac989c1270251472629b858923923c3a165c23505954c46240848508060392987ce61001e09225dcd06b17714c361919250a1d3184c874530b8c7e0a12984c571093a1692932d26513194c1e08e8150a60b07b40b7904325c1040624f8100a5f70ed40265065872a419297bc49d21723be2442c88506d14bce25c83e308d619fc0188434a36f037c8db81f10aaa156424192f18a2e077a970c16f03da079296bc13307b545fe294917ea5a304bc77d5279a15e49de777926ea46715d42d14b3d839e07342788b3c8a83125c81a87db0a8122264448368a2df48cc8b751b783e246da869c1b521a542b628f90aca16f1b4485b51598a424562902c1052409480e29e9202a4d3190493b4455899a11528ebc01d23ad422e298908aa073059481c51b982ea46e2809c52d2025492e2228642a12315cc92592e28d8b110c37985e10cbe129c3628f2d0e1e17cc681454181a2125c93c85a70a8a150427681cd212249a295ac0ab26014a6624f91a4a4f3125c2d290350fb520762a6881d0f25495e01f82309da33b4492b870ea4b3134c2688300a3e703548f9524d8fc211ca478c52b11e11b1637b866f0d8940d67dd80ed01a2073c0e684fb206940be0b081ce8d8b166422184a725e21b1226ec52909b91a9e353902ea477183436a51178c46445a91bc03b25a147ce1ce81cea27314241a85137873a3e4282bc57120ae2bc2896c2d7019e333a88bc61f0b9d444e2679112a2130d745485105882a03f286ec65f097211aa86ac4d10d85434e17a920ea19b19a438744dd8ade1372381ce2f0e0542b62b784d8a01f12e43424f718c4e10c27b5c443222d13de26685990886129c8f184f69ed316647b84f5187d61392032c06516ed3d3677c8b1c9e5b166422184a723c6388432d865316b93cae24f806b201d3aae0938f689a9b11141434af1835a2bc2251c44309464322080c06b0201019e3ad80ed0f761f6c03384729a0716648f18b5c95e7125c2b885a10fb603b47dd8af289ef478427b4ca3894e110c8f1859907f641cc5ae865b07c238825aec5cf1c8a3cb259ec5450b412bce21f80d121b92bc6067910495df10043f649fd8d523eb47a684ee82af0bd4092404d82ae427c78f804d13fa2db23aac7550b410c76354831d1d7a4be2576c04d213e055c78f912c93fb27f42968d030aea168c3ee8ec115ab068c0e04a398aea43524fed09f13fa2cf40ab865f1e3e01346818b6d009a2da459e81570b1a14a42ba91090b46388c3ef8699219927f64fe909f02ae3c7c026817321a60d7456a80bd1592281c5768a9914722d9a576d09f0a7a14a47a84ad5a13e14f40b9808f033e049c1ab81571e3e013457a8af30ade35344e949fda13e2cf4797815713fa434c8a1836693fb013484f8157167a1634260865f02e6428429b88bb16b2023c1ef901b086611ac2238e86900314340b88f2a8833100428d4157967a01340ab840d8e222db20abc04d100210642068157163e3dac5ae4157881a1064400859d02ae013424c8571249a2c8c29485a10fb603b48088a00881b1064400859d02ae102489b8529213e) (ReplayFast.packedGroup 6 0x23145bf91751dcd23167c38a6f03e224a44628e391eb22dec9678ee6a5d74c4c09f52cf85be01a41e087950faa3c6488e818126264222877c6990d4243bc5bd4f098df60ed47848a6f03da3ffc5bf48c58eae1e4c3ee87eb16fe23144c681ed03ea29bc49481a31e8123167c383bb118a29ba365c73f10161a8c3659089131a04b48e9527b96c2284c0bf927b1c313ace5c086a30d960ee40168eb28d971a8c365527b96c249ec963c399166549ee4c68b6114262e048ba8aa9073a29bc2ce8f791dc2080406f8b7916c20e745378f79019a138c3f3879b0fba3b043ed8fbb07820ac496384fb08f2152c3fc927aa58f449c93dc3551601496e58087f716f545d65b08f9914253e8683387169dcf0d545544eb396663b845374e6983e23b82462c391118a0e545a648c582f60f0470981f105ae24a23c5d02b104a1e6c7aa43b98df61b2c0168a6f06560ee4554878b118a2d345bf88c99d661fac1c88ee687731bec365802d14de23245a68eb307720e447d08b7e91931b34815839310362084412877f0faa1e6c84492ce87731b34800839105a608d41dc87910f2a1dfc3ea9089066d231659986cd0df61b2c0168a6f0f162d348008391118a2dc42969174918b14ec37d86cb005a29bc0b7858101260d8c0cf8b01024e429492d8b7a8f170e4c3c5836316011b2e36581ed1e1229ba365c8c511922dfc78485290fd63b2453787dd0fbe1f9c37386e503d23b643ea879b12521bfc27786db05ba174c3658e68a4b716042c1925b0df6320401684c9098629bc4948b7102de14b461e927b024e4b1c5a68f611ec73d8c3d952c7a006400459983910d9a497e16b92c2a1df160c92d8e9b024e284c2c090ef24be1c545b0525f8b06496c2778e9b24be29bc0f68c8109862dc4296861b201a2aa41ae8b32a4bf1bec0c9802ca4b71a643518f85160149560a68e9a9e131bec7c3898d034600b489d81f51e1224a27c3c1611f0e284a4a2cb7b024e04b44a28b00a1ef059475843db8bc60f6c10cd0f70431494e29a809ca3bb010c8ee522780d6125407e4d4fa08e146a23bc3f7092a11da447c48f1a9e223a912c399243b0b5c7c94fe1825e3f8284fc1fb213d480e16783c0a3b71a84828517ba29215348bd51b78b0204b492d51a1825a04fc3a68ec11e321e4c0c080f9078145ce4058ec121e304b409f4747824e0f4c3a350e78062025c86fc00f0185436e24a905e8e8f1d1c0c050c18afe4afa20dc41b024e060284cc58b0ad541f60d9816f03d2078282dc1f525f5413e0b781e91aed413629686a1209d410e7d487ea9fe74ca42d2454f8dd2132c350854f10464bb27f4c1a30922437a7a0c39d21b53b0e78c92268e671ccc3cc4873817612ec8d98873023a4c1c05a92ef1ef53ad6230859e8f3f17d43cf4e998b120f7c23542cb85aa0b2a738c3952565395e7f985a29c333b9c2714dcd824e3a6a539c0a5018529065398a409b23083c106838e9af313441814d6b9cae3eaa47ec02d11f91e2e37486a305ca1b343c585451ebe3d9440d84f120991e2e36683791e92439c3c54a41948229126aec0ad01d129ce35186a914e529063508a409aa74c0c2b54427884e0154203480182da20026a7c57124390a4e6a791730526364a6a7cd551ace0a446a94d4b81be42a23a1c6a120561d0c4a34cf78362077a63dc08101160084740925298ef19bc8644c5182de07b46bb4c238dd248f25bec6e91c312cde82d85ce965f017c12445478ae614ac2a38f3495bb1b348bf478d8dd21e32555c0a72249196e32d85ce94ef39c444e4a71816e02fc0104a6da4be13ac78684690a6a428a526c60b1ced0b8626784d10abe15841704a4b8bd20fc21ecc45308220f62250c46f0941290e284834504950dce69783731a2d0d2e2f4834a84973a0c125805d0a3528fe0d187829473410c1d94a2b801e001c04c4a299a0234741288d0c943f0c2c6778d6b061a3572185ca1f19ee0c2c67e4a1f861e0c246e64a11801e001c04a49e78b3e479c21949e581aa05a40e749bd83e6070c7df49378bd218a2466c52f1e81230e29e8e870042020421948ab809e1102454c1af03bd229e611856a913f04cc83e8f44913315fc74d8c79024e0f4c97e813e896712cc8db489581aa0e740e690c12449221e0b881e901b6077a439c08f0a7a16241ef91b309763a642198145016a3a1a434c1190275012e0258072901b17cc8514737863e37ea27cc5e70d7d12be008801701d1070e0e186c9095e314427c817102da485227cc0b903e60d8404780bd0a7a067c0e18159002e00449638fc7078a468c07744af838607cc04780bd0a7a16ec005801d1cf60d842578159033d12be047853d0a2e20320e1c4af03e63f1c26381c306ca02f41b0835b09f21cdc434888710e621440d188778d9a1e0a39bc5cd041a08242dd820f053e198435f914a89f3037c1b088911b820d6c1b085cd041a082410585bb053e198435f87370d9a13e48bf88c310ee233424782351b011cde44f889511321a8c2478de089f3229c45488ab091e4cd2257c1f303864bac46c41c38fb207cc047901b017a14f405c80b3242a3a1c901814d06ca4cdc0e1858b265e38fc33081d1853e1c3c71186f10515070e04781f320364854257835b06ca480c0a68127017202cc74392eb017a14f4514893709f2070c4f58a1f13b6)) (q (ReplayFast.packedGroup 6 0x2354366848f0d424b7226dc4db117e233c2a78c2d10ce386e2949064985b219c1e6800d079e005446e85391ee2130c97d84c7079a0f3c29c8433108e018c7f88e1b11aa21c42c1932c8a9f219c0d38c2d0fb24c6c2c988dd0e224bb48ba88e10772153c46a531b90ce20d443c82df20853d8e10e82769df70e4c3ae4bf99ec640aa2bbc7ad1c59136e45f88cf2636230426d88668a9f15dc21f854e89b74cbc26d85cb06e2171c38886f90992165c1e688cb0b0a2fe477d867f03e214be6988d35081e34ca26dd32f09924ce429784db1dae32040f88870a6731c442bf843f034e164c423917511aa153c47044db91aa15fc1ea84daa65f4bb446592ed106a15fc0d383cd22921d3c3d890c117e60ddc0939329108e1c448ba532980d64022976c3cd001a0f4400d92eca637230446788dd0926219c0d385750a4e3f042d353038b122fd285ec48d087e0fdc85e52fd8a6e162c27252fb812a10ca97bc4b90cc63a623a1c12f0e8512fe0f884bea5df13240f88c80a5db161425e92ed08d53dc61e683cf0a72130c7b852ed8cc6030282ac51f20a94b5e3ed8162a5a3006c00a81eb02de03a40f250b9a17243b2967c1ad034e21228edc45101853f260d18f011f91444e37991129f2f07ec016486190c21a847cb880aa38314dc27251138b3606cc88951978a52476a8bac58317e9451613a92d6a13715842ad851a9f8f0e545aa4da98342426a5f7c53117dd2df62c58f068cab197432a4acd84e24c32565c14d2365110605191c108812ade0ac88c9800a4c6a441c7b108ad02860b291d31e3602823c4cec122811e0663582571a8d0bf68a682870b8a0c020c3c88114fa07bc195823505fa25a4687839f030e059453e82fd110207bc11a8883158e39040d98007229a0b8c38a86cd159e0cd43c289cd1e0a138a0c3c18712c50bf61c88a7d046a061c0f7896302ca1b3419b87850efe3c1440487b91b522b3c27189cc830f061c0b781ef1daa370453e832b06c208d436687810e2a1f647f68fc7011e049c06d91f7007245143c482fd10f62b7443f42fd82de3b5404787890656008480d82fd156d1e2643e8f2115851e060c3836114fa37045638235073e2ae4172832f0f021dfc3c4880916fa1ee44e3418783de27348cb8ad1159e061c4b18acb157a1c4c56487eb0fce1e6c79a88c9158d2b2e0c3896306ba1c4c7cd41878a56061c55e8ee1158e1c4c8ba418789c61f7c78c852b02ca3e0455c92cf14fa1f0c093812f030e2b3403787f715954b3e27187df1e323e0455c81650fce1e6c295859b00062b248ae8f35225e049c5638acd0de606cc266858b0d722bb427552c78e262b2293dc16500d614bc7618186a4b710e421a83e31d0d465e3888ad0a30b159c2355175a0ca2b22816c1650d9a440c81690609ff30b5c7fc5095a12a4c22718d3091c6204fa8b6c53b03da4392899c0cf20a543be38a8ac89b532b2c6d490ef098a12dc7df50ef959612dc0634f8782de0eb40f04da99596273438884c31902258c56891211599338e1ce8f869993332415282af1b51332667182a3199143a68ec916c9cf339e487450c989a6465a525c0bb149542567189148870f0e1c1c7503781464c427f5c58d22651cde3478736806700cc84a4d89814637da6bdc57125ed1d562ba81a30ea933c60b28ffb1dfe3cf24f2c3a513c91ff66b88ccd056e364a17ec2e51af60bfc17e87fd0d1e33c46a3830f1b113fa611a839f1af93f0e1a091fa9f0f068c29292d09f0314ac89a4f2b8a563c260b28fc289ef162427b49bd9dee461477c4197898e26f20c5c1970316146a4b4c24723ee09142e0800512d13bee00d801f0372444a759c4ad21911ea60d187a89773179c5dc44dd893a3f72099c13309b93ac603490089d2b15fc7f44bef834605847c04b7983463bea5b8d31101d52d36241867295db00f474a45e98bd2428a4a2c5371e0d1fce68b82911a391fc602485ff04b608f2394c097001e030210dc11917dd01ce3f887f304361ca4039492991de1a8c47b48c58b8a19aa38fc28d018d1b2e20480968a8f0464344830d0e3d0ee650983b9131a1b2c1da854714de1e2c77e89288f1707d402646cb8a8e29bc7f58b7e8773151c53781a30a6225c43658b710a8e29bc0b0853102fe0ee45c083b5025a1e2c5808b7f03f63cac57689288d970ee45c086cb024e04b4097925a8d9714c42a38a6f034625c22a3ca130a8e2dfc3f587dd1d8204fc1da86cb131a151c5bf917515522314509812d16020d5496348c7a06e04fa462c3b9170223143888b7e918b1b2c4c68e1914251e2e0978944830705940c146cb94261b2c494854716fe1d1e3f587e70f363d4a365c54716fe1b2c58083631f322aa2365c1e90a8e2dfc3f587dd1c7205bc1dc8b811196231c7d18fad07222dec720858b1879151e1dc871117010ee650986fb076a0ee44c6912116f61c5c1dc898d0a62151c640848b0992130c258892916e22de403583f70d961a6474d874718f11b2e1dc898d0df6151c0168a6f20d22ccc77086ca87731bec1dc8b010d463acc365c78b16990ee637d83b50e2e0d5c59990ef0771151e2a38f091319151e2c0854716021b2c0968ec11db23ed47af45478a8e2dfc4628b3302ca3a145bd85330b063ac4773c7951e7d151e37d83b5236e49ec5808b4d118a151c59948c5876a) (ReplayFast.packedGroup 6 0x29c08880c0842b1764015910d042916e6139930c8b4f00fc19082288b1f00f41f9846922c243d22b6c5891ea1153e29e808b033d12ee25d8d13054e342225dc2ad05423462193cd0d1a3a0ab469c41eb94ce1a8453140e7874e037c8d6401f9e0a4a6200ac8cf003e219c07380150fd61f6c07688bf0346035495e415b85b2410a00ac01f002a219c07381a302b607ac19388b7108612ec67188d08977210c29883cd06ee049c4b84327802a056c8ba801f10ce160400a80e702b607ac0d183cd06ee31e40938699037e1d343ea8f192116211a0f5c1c71f2e22d20adc8dd003e039c3c592ed03d5039e43380150e2a039c19388e111ba4a5c44987eb0fba3b041e68e3b1eee3ed40ad88d4864f0d84073415b8a6e390a073c8cf003e219c38a884702b62372033c16900cd005619384bb0e220c9c00f88cf002a1c4c62088b5116614a421f848f02c61f6c7dd80d52162214a00ac01f03461c4419381c7119e0f341e8801b002a039c38988b5105e07f42a785290aea034424b8cb5196e163486e85a10d0622c43f38cb90e6a44122a7c8b5116620bc2948af289771c4c42c43278e22007c46788dd0a52219c0d192330fb603b419383b918823d0441a43278aea068c21f848f1129056e0b0806781aa4cc200fc067115e007c438801b002a056c77083271ef107ae006801b0185056e438815b03d605740d98c0d108e0f348ba88a506ee31e43668eaa864f07c407441eb90e2166c90b853302b606cc606917482b721c42cd816f20a2007c29d9003242d007e46e88710b1e019c00f8dc1115d007e033801f115d01d636681650f99007e00d801500ea07bc00f80e91ef2056c00f807503de4b442d3885c803f01d40f7801b002a21b4465807503de0e9c1e6801b002a03a483785090ade007c7838699112e211a00fc3cd003e3d74748831709d101de783832709c901d61d3801b002a46b40748ee100ee222403a8015001a0d7c04d85b90b8218a403b87131dc20934792815d03d602f411686fd109621d4897883883d716742a788ce80ef3c942848ee1074e0f3400f88cb25ae15ba03ad051074e12ec34c807503de3c94284815b23b601da0adc713185901d625d9051074e06cc2e5801f0036005403a807711161bcc5fa4077919614d42b74075905212ec34c90510a52233c1e6800d003e006c00a887900ee14d469484e91e0e049c2b6815b0b421f7c3ea8f1903d6393442b807483d714a48ae882c82b7125c247883080ef12ec46780770916125c247892d1062056c350883280ef12ec006801f0036005441b80770d4207aa41bd05110f220a425d84e30fbe3c6441b892d215620b241bc4e30fbe3c642ba88790e2620dc44d8fdd06be21d241bc6a121562282414c4bb105220dc42086a1222520de34c83cd0a6a34a42748837107e049c71844bba0a2233c25d88cb0a6a15bc88888370aea4b3c4658535106e15d42b783a703de3b848ed883d064a1b348d99155091e20fa888c535074e0f3400f91111dc24b5e8ed832509ca3a447ae51db879a13a478383171eb944460f78879112f219c8c188a490af38c444b456f879a003400f8151252e13a225dd051119e12ec2b781ef0b4e21e442e482b825a49222d3c52917e638143ef88790faa407442b456f8a523b8442e856f17e6169c42b882b0d9a125c8aa485d9136460c42e45a79e4a14241d391ad1dc214a41e683cf0ade2fcc42b86cd22aa122c88844bba0a20e9c1e683cf23b64b4479291ad0a12169c41484bb2223041421945a78a52233c24b85a70fbe1f5488852d1906e15d446781ef259f20a424b8879107a1b348aa51db8a52233c006801b107e058c3ef87d5222207bc06151138e26210a888c5291dc2403441e505180ce22ba5f9c12f20a1163e4388067115e16742c787171197162c889458f8b1e444c7ff458f8b3a1c5c2c7856d119e0f442678d970a5223544658867087e123c0b187dd0fbe1eb471c8f191f5a224c83388a52156211c29e8bf308ad163e294859d0b36233c88888d51196058c3ee87df1c723c642c788671f5a224c8339217114a05bc8558846a2eb235447088672242211a888c3d1099e365c7ff50358fce3fc63cd8f3e9c9b4074726915c9fa70c047ae4c0d8b2e0f442678587181907360d181cc9f9b018c30c8fd29ee3068c3fc4eeb8a4e3ca47dd92d697eb0e244368300930f05840d1911091830e6470c487980360054436c0e91ef1136e093869917f1019e7b888dd00ce136c433871310da210c437d26f0f121f72436c4e310d715d442fc7dd10933b042e3c1a7038107ae389885e80cf219c42481eb119e171c3ec81a70a5221c446083f709260e8c06a80670399171e26d81eb03e60dc42e385cb003617042dc828b0ce621ac1d48eeb0e262fd435e8c2d066121ae0f584db02de166c3ec9217002a1704126800d0b720d941b0819d0c5208bc37e887890933dc446e41eb9ee223747f884db119e20d40f5886d10d60e8c424486b892e14a42ba85a10fb603b4578871310d521b624b852910da15d42d087db206a21c2436d2cf0a523f34424486b90d621bc981898710d907ae41a917509b607ac1b888cf0b8e006c2e080150752034c126828b01d219cc6558cad057232ea8bad2d109b53fc6006801b23b53dc638a84da985b235435088e08a9f238445288dd1196))) (q (q (ReplayFast.packedGroup 6 0x4c0f781e30d0a19c4124887d0d3219bc09e84b323be09dc1b48f7925460d0470f8c31017600f41498ac922f221fc1ca8db1157f36641528cd490ff2b145608abf07ba2b0a43ec0df041207942fa8f79036639148f49293210d092625a80df22ea004c0f781e3027a0554426808710f620ec124487b943e09dc19d8368909b083c1048a1e9077079401d8e2300421afe2aa90768493004c0f792a883cb037c104803b23764a8c1d641e38026037c8ba84b503c6453c33781e50412043c05c91b915e646ea0f2c0df22ea12d414f8c31021e08347bc8e832371078e08784b5254a1a1433886150492275437e829314f9056624c91a48027037c25a92b1027a037c8ba84b522fa004c28b817b02b215942b381e30bc20eb438981510b76173435f8209041e287c4484013896a037c8ba917d252e04f425981df0ace054478881590a0a077c2ac81e51aee1734009883b14721c4c75186c89077083410490a90e2e19dc8b48293107621ec43e887f0d362132009c0130136045209ec0df22ea12d425981e902de413c94b81df03ca159c0ac8fbd22fa0f1425a856702b23ef483b8e1f14720d7409e92bb22d21c5a95dc7170cee0a4c7cd884c9f7b021485081c51f794ac60188114a54345d40438114a373037c05c921523724a82741d1fb1d061fb2954c4b30e2d4a9683b8443247d395e2958e56a52f037c25a84850fda159c978517d81be00848dc917d20ed4a4636689d697432e8453e4a778a6e065453b4f898a6e13347ed8f88a4f31a2c36a526190ea0d7c3e9523f800a003c064519d809217fc8ce51db8a0a141c30b51bd9b460acc6635105871a159c8828e80a3231bcc1c6517587a244128b7cd011a2e0a3c68e43cf879e0f442408014a2c309cc610488985e6222273ec2f11cf9455631e8672a133029c84c5141a2221202889c3d3247d44464139107090544366b6828f1ae144161e78159002943ee7718a6c989f006462746d98b261b6241ec4991079426601880c89f7f0aac6b64e63899a426217cc5cd0da2008417c8696954b0e7c5a14159896a120a00ec00b003a0562453c4c71f7d02be73190fd05061c6455280af114d42de29b90b6a1bb0a0c87e90cd815e077a85cc44323c542de2c5902521d22df2275c58b09d52c2609c8b08a163048c0dc5093a2ca18a227fc00709fd421e2fa90fea10300d41144943825a14c44a1506b8b6641aa6afc0171abd41b61c291910715415637990518b1a4332820c52920193e0e2db822e8f1b069c3c64edd950a28c44b08bef15692e8e2c58e2295332a441cf8a8a951f0c1c1b0800301391d263a48a2d144e21bc4ce439387263cc42a383ba8e932a2c3a48a8d136e068c7c1474995161bec0e38edd13822a3c75d8a9907422e8c3a49140974703b45d1836112b93b7693c8a8a951f2a145478a9115163b745184a8f951e28bc7078a88a00f14f48034ab7895e2ada7fac4431fe91d462c092a88e8b1d443a2908122913ede16b83991f6d3fbe7d386de9a27344c5404fe1850e441c14281b70ad52c4e8b78b13073e0e9452b4b13962629227eec3931f453f0e7bd91b29f3f16048204f9798f23c7474d4f7d815603a2629cc53192632dc0798d2298a73df407b80f918a53df662f80f5195d37e61ce8a6a8bb317641308df89ea316247b441579d0231b40ab4d758aea35d409f4f478aca155c8de4f07834e160495d902a9a5b14cc8e2437386e634b275ac8c9219d3ac600290929d5704b47584e91800e41b2744c1731cff39e41a84e43910e3e7a715c61306a1382606991ea95a7380c56949d98a521a8c4ec900c9af30d6449a4d198326287a4b3c1ad12cd1a6e2ba869a9a272a1c1728a8c9a133d2c0cf4cb58d463d7c41188211d521f548454c778a663a8a625c5371d4531060b781ed03c130de02c91be985b160437185571d823b640df8e7f0e0130362f88f46980f0a7c1498ad09807088414f866701852ffe3c983bc8a8f1e1c3c84025804a151a5fac4d31af112962528443210d2fce62582ad18052fa626884cd0d792f46003828a95e709947e14ad784ce3122566c2a117fd299e085926694c709cc9464a43899a142c28084370872118485a4a09806e382230ec5d904aa1872267c605099d25c61a08c248c3b17fc30e44cf89a2133c2f290fa91ab011c079807090cb00c426784d3014621920a9c4cd09a6054a468c50124c1128607a84530941233e736879f1e0d232e1dc8b60916f3bbc57848b59dfa291a23ec5990a1611f42b547bf815603923d0c7d51e323fba1c0c381186d12861ec84110f421efc25048b38da23a22458c6a125a9146628c8a42914300a499346c58b1a1b1242ec57910b9178e28f8bf289bb14c48ae43db8ae21372017c02f07b517762928fe087b317741ec43dd8ae24152186c5e307b9086e186821a9137042475a4897820a4a4244ac44918ed222e1368be889f31a2c27c48438dea210a098c17d026100b637d802c90f300d45664875853a2b5a058c0b1258121b660380148d8b301c362485d8a463df242cc52d17a1215e2988f3890a7163486e484b812238aa421c6d1141104c604181309083160c958483f8b164a921eec02f07b920f62ba90b89073127499548378afa3b0476c9149027e15340938ec4906705bc418d0a11c8120be01890ce905b1bd485b48298062) (ReplayFast.packedGroup 6 0x1c72393c5b10e4d1496097852507321cca6aec57b1e7a3b2c2ee4cb5999a3c4c6c94bd782f235625e4cd0b1a4a096c62f4b8380622dce51580c2961b387c6d690cc958b116c231856a8493092414f4abba5360a7a4cac39512251ffe2b181de8ff315640ef47cd8e922ac23bcc1390ffd1cce70e915c8d4f03b43c38e3503990e4e87980e3004104ae4ca86eb0256264c53a412b932a0e4c375873302560dc407386a7125a080411d8ee1167d1a9e3538b8b167e3de483380cd01be2b12353c8c117151a7e10e922287271bac399812b01ce1c5a095c71106e204ac496823b05ae06cc34f8391171a2cfc1e08f790f26033476083928d3f04ac4968b8d05ae0efc3c98ec106e208ec0d98b3f07563de406683938726153437187f91de22c2a1c9c16716160e4c0348355155d08ee16b853107320594366927b077e3edc96187910f2a1dfc3ea8f19066e486c8ae8f0904761754353821a825703c426481f1096639a48ab8b3f171a05941cc85310ef20eec20487910f2a1dfc3ea8f19066e486c36d915d20c208d434f812b23391de60b2853107762e0c5b987910f2a164c1fb87cd0faa3c645eb921b082e4182399c6eb132a1bb43998e1917151cce38886ed171a0eec2c0879310922d42376c39516a11bae0738b6a8d4f2f243bc43938e6603ea1bac6630d0909f62d6868482cf16040968cb4826b0e6436682e50726384455d832f06ea1bac376816702d6422409a823b04fa1a9a55dc1a707323ecc7984a1b81b601824c8c1a71df51e263c487929103078c28d485f838e07dc016483b8c8a3c52321c4490c85039e0738a1c8cb7098c7f240e781ce20ec6e08a750cb62dec073883b10be2204496835b1b823574984488181ce196c5bd885f06b6065c5b9852709321d5459f487b90f6388a3f7c7ef053d217e38a8b8a90772d4438a865b16f615fc42f8b8a81cf1c5407343db87fa19ca0c3c00521bd039e50e871301ce264441d8b8a81cf26545c6865b16f62e2c27187dd181a26444408b0d01ce24b459f83db06be2aba073c3a7131207bc1af80e7235a468c00a80db242a061c55d499186a6286c1a98990910326544408b8b09c635763ed80ed14ea404459f48819716138c3ee8ec106a6220262dc5650ace0e22606ced91d8245ea586cb0d0e262e32586ca1d16a22e2c4f989948cb71c54228865b17152c1e30c86de932328644c881550d822c34583812d19f9196e32d8a1c8a8f151c91e4bb39d822c8e3c98ff88cb7196c584c57510bf217c3f548b7916e1faa560c39516d5293e1e48d2e9437286c4ca465b8cb62872364c1e91dc1196e5a886c91582318c52746538ca6196a527ca4f16d629d477081e90e8e24b2527cb6b149e24b49128b3e949f3e8c1c8839920fa293a525c65f0b1a1304525846a95df18f430786728e9715343a54ac18d92318c6e08a748e3712e438d46678b9e199c95b46c9943a2d4456086c90b3a2bbc579cee11ef2041c1004ac589c61f747608575158a2c2c2a58f26958b138c3f3879b0fb63eec5858b831f46449c1e084fb15892bbe560899509c61f6c0768b6b12d629d2562c2b108f12b0638989950d920d4c50dcb0b236e2e32440cb8d14ea3dc4585487b98fa0a7a364c87b132a1b245bd8a1b13d2138c3f3879b16460f0416782d711022aea50dcac114362804295903525c52b0e05a8fe2958323045b546c996a22cfc50e899515821b241d3898909c61f7c78c87d5220641845578f2b046a098c49681ef12d2342a560c99509c61f6c076901114e9220605e892c90ff07bc073487d8792347243dcb7b143a265459f8b510b1a197c8e88e229077265459f8a1d16162c244278f808ddf3c6c7954697a06a1faa23ec08f200d01de03b847c8ceb0ea4720434d869a0d3c73c40779cda01da2f6ce790c261b5223ed1d9119e49447b9430d8a7607b40b7819e843316147b441e380b6142c2b5847d1ab904f610c830c8027037c8ba813d002607bc0f186971d1a1f4c3778675010e19dc2f6482b997e0c3c65345ed81be12d48ba8f6b236a12146f98449017217b4335870b18b6287a2f6c5b7181a17b41a08301143d19d6426810f0016477c33a8f6b253e198406446ef912204f400981ef06d21a5c06f84b522ea021c0f187d30dde0d0433b91b48ddf19fc13b46bf8ce22bba34bc13d0d2e004a0f1c013027a078c34bc1ef06dd092601d928c83c7004c08781e303cb08241068293053e22020f1c0df096a078c312917503ca09a48dc90fe83cb079406f84b503c6004c0f784b30cf212142aa85651765079606f84b503ca0a3414991070c2a12120f2c1e301be45d434c84b5027a12cc0f280b90cf237ca0f2cab9159e258c4e685751055078e00981ef01be45d425a81e30d0a19c433781e5049221f408791df0d7e02e4143829315710926009810f096a037c8ba801303de078c34282490cde19c425991df04ee1afc002803d049a17e419d83470b9e1c5c37786968d7f004c0f7813d01be45d49518368849312cc104883b0e2d079625a81e30d0a19bc338801303de04f406f9175049221fc43d820903ca06cc27b803b02a2008435f8f7290f712d406f9175027a004c0f186850ce219bc124887f03de043c746887a90ff07bc259810f23be3db438b424983c6037c8ba824910fe021c2dd85cd0d8521fe25a80df22ea)) (q (ReplayFast.packedGroup 6 0xd244cd43e983e20d241f444e1962204b48b9884f21150fa64cd8531162224c4096917305ae42247d8434986920fa434c86a31d36049c2038ff087d30d2471583e902ce101e1ce8a4687d30d24715834d873a25621a4c583069214cc02081f11d224bfa1a4c1b30082160c74d8c770d321bd4347834907220e221a4c3bb0b020ed43c98ec11db21c04465854d229106de4758167122101060db80410692266c81a8a7a869301040db8349024e101c351896d15d6291c2988d42869301040db8e9b0d32101c715839d200d01060db81f10692049c020834d1a5200cc270856f2452323c1f48930869b06dc1a4812700821a641a6856f872a2d5a1a6c34d077513861c8877d07750d363ca87d51e32422c4cd40418a6606dc0f88349024e48941a6817b1d220ed425e858323ae15bc203869918f234b497380411f9e487c1b7870509c20302382c5150da241d2270c6630a66160c8e3817b097a39441a88f6d188d101e5fc8f9f10161cfc845897e869b0e441a643e981f2231a1a6c3bb0f264c5c7cf86a315d50d2625e85830a66475c2b78597099a0ddc74d8c770ada46cc972868f0d1640cc912817b1ca20d240bd835100be39e401080e1101d0d260eb845d0ad506de1da870503ee450c1da870503ee20ec299856f0b06475c48e81b706920d342c185330b2e13348e38d2d105a4b9c0da8177070d0d3674885830a66475c2b790d924d6138405e82871cfd0d267588e9103ee14cc2b7858323ae455c2cb84cd069a03bc1a48c791a5a20b49738041036a05dc05e8b37046245941b7810f04ed0d2625e85830a66165c26690d924d64b9420380bd06920a1c7ed9104836f160c29991d70ade165c1bb8e9b07d2436493581b7017a11a48438287180d2476382883b245e0e7453d4705876a14cc2b7858323ae455c0f8891d23661c148e7491d83e20ed4299856f0b06475c8ab91cf075624747bc51cf836607c441d83b50a6615bc2c191d722ae12f48e7923d24f63f3c696527ba5ca0e2291ec391245f0eec588899b03062d1241dc3b5107648bc0fb9143a2860dba917c3b50a6615bc2c191d722ae20ec8d981f1245e1c161d587051ef148be1da85330ade160c8eb9157107648bc8d9515789ee15a40d9915703ed48be09381f106e214cc2c1922f07223f3c7ed8150a45f16041dd87931d823b647da8f5f12222b8411d896c907720ec912c3b506d13fc62c083bb1c561e4c3518ec1037e068c5234e2b87761e443c9879501da3e7c3ea908921da401a41dc5830a66475c2b7883b03e206cc1d58f7909ee247648e87059d223f3c38280e8923b160c2cb83771d3624741f490d924d606da41dc5830a66475c2b783b503ee20ec8ab856909ed20ee1da81f70b0214cc2c191d70ade165c2668ff11d2248948e38d2d105a4b9c0da8177070e0e4405e8b370b7a1b4c8b282871ca20e3430786e307761e4c41d827c870f0e1c3698e2aa44b049c29984bd0b06475c2b78597099a1a6486c926b09c24b947cf80bd0f263f8473f8391077539fe73f838505ee194a7f8c5810a6612f42c191d70ade165c26683771d360fa486c926b25ca06dc48e839107761e4c76080bd15da06840e041b7836e111c5ae4e7f897a160c299846b1fb6316c17a8150923b160c2998597099a3a6c63b856d0da21a3c6368e7e91d323a448c91d112393cd68dd891297ff4c5c3c98f34902b40347f888148d4f1a9c5ff522392063aec48d521ba46224428e8c5830a6647428efc2d7078220dc3c951d1a1ee1e5479a51bba62e1e4c7aa51b98b0614cc773d0f71dcd1d468d98d29024e1a647cf41678d46059c096854d1f3e1d444059088a36b1aec1f28c78a34b1aec973517d85e240ca799c1f51e6545ee0a7856c9d1313348d98c4b0d1e3a228b4cf1b0f253f467e89226a1a70514869515d8d3237340df4bff872e4c5c5ff42198432100c7405157899a110c10c92af036a2b0a78dc5811d823b6478d8ec4a29f197c86fc4b9219b230c74c46438cde0a0432144198b321b4c20c48c3888e46cc1ef84b9028a230a7fcc43f1ff134260b781e91daa3422854cf2f0e2d151e0d385472565381e0b781e91c0d40d676b8b568f1b16043c643879c8a0e1c2e7500792b204b452341a983ea06a2752c6991d493fe6246905e9fc7052c2b64eab96ae266c5c08ab51622069c2bf8eaa96474c5c5914fcf895e385a763cec11db23b1c8a44e3187a64afa700c06300ad27d69848e31212a38043ee81270a9a0f4c76c89f50e01380698490950fba152c3d68e009f7b1a6c5884f81872a48ba59bce45166d11d62478f8108e930b6266854b087a30b42b54fb387ce13a2009cbf100253e063f085a49c6f409471b4f71876a0eb459d8d2e89b746cc26d8d289edb162469491c51ce6385a798caeb20562c423fcc7f90b5d3c6e093813e9e2b0d5c1d64f1381b63c460fa816f1daa12cc00a8f108f9f164c3e74f119e9600840a4830c9df722a40094ecb8de606cc2f08e1d002a3b2a778c4ad112a478c9624b898a7a2e22765c6e10366221c90a4ec3a2b22dd259dc399072a2c72355c6ab16753a8e1cc891a92170b5c167890a9d072d0c11a8ab29c6b126c03681028e8b1d147e7445b88b6031a70ec0df209d38461ce839914a912962c284a4965f146c3098b2e8e3b3b0c85546ab82721aac7cf45218a42) (q (ReplayFast.packedGroup 6 0x454c430897e8d4f25648908a7a86230c2c1b88311133608ec5a243118a461a84890915312ee0e6492f430b827201041da812b0a760c2c49681f509921e2c4698a75161616bc2ac83571882221c1d686e11e210c2e77e804102560c2c5bd857f076a29d41888b3f20062d440d38ac105ae1d72188c311024e04fc76087931e7d0c46020812b02722c2c2bf830d00c60d8c55792f505be1e5c4c8873116a203ec0668c508273010409c881f076a04ac3c5892d1dfa04e6388804102720c4418386c10d4e07b469d43118d520c42353c04114ea15ec7d683f90f8a15344108f5f14f50c463518b8c861714ec87281ed14e904e6020812b0a4615ec09c86a906260c441718711060e0554360830a884f13342de85c90b8a1b5428d805b084e3c821f3d14707150e1e2e786d3110101063888040836f0eec72c8e0a825301ac036896080831a9c09485830082320426181b702e630f429990e5113a1a04264835d0a66160c46784e1018d04a60208c81099204a41f38386906707a44194873879e37ca250c029094121c608390ce8a33143428c476384b61d8a2ecc0270bb120be082882e909f179c5f445dd8af617721ecc02907b120ee0738a00906b14dc7f14801895a22523dac53120591df62988e4c80e7262463d402b805601ca3a8c513100101d629880748e97082c4b4448d891a41323a2c58115a906de0208c8109921d141f3804111fa3aec0db89008e8b010464084c902520f9c02085830e8a05bc61e8c810a664394261889d029a24c4493858122be14b448f8f6512211d160208c81099204a41f388e902520f9c3a285830a663b9c79a474591ca2ffc4714387870e23aa094c04119021324353804102523b841f3802d120504a609486a787ce010464084c9126106de020802d07ce320426489028253010464083e702521324911412987ce010464085830a6604a40b78c51187a033487284c9098612c444e915f029a24441dc8927125614b47fc87b51e7104a61f3804121d6320426481b7025223aa270c5830a660a7c1f4c0a725fd0f9e02092ca86931b4c38240659d0e10e2020c065008207b453d8f331dfa24c216ec68f18950196020806506ae01040f68f3306920b747a9434d9bfa4bfa1a4d21b12050b763c98ed91d8201042c081ed116a1d2c7af4065808207b4799858305ba3e140a6869924460fa43668ebb07320b5c79f92c30f2614b441b806514d50b760208f3303da488c1f488b50d9a3aec351839905ae3cfc96187930a5a3e7c41b8a6b024e01968d983b880830d2416e899b16ae010476b8a7a808307c416e834916ae266c8e88b451262069c020856f07761e4c3ca8ec11e3245245c0806506aa2ad2032c5830a661074032913086930b741a4834d132629ea1a6c2dd069a2d140f8893106920dc411d434d85ba07c447080411ef20c7c35d91a506990d264cd82dd85ba0d241f391bb09c229721f3c1f1070f0e1c1e08f55072f0b5c48f43878f261e5498b87d51e32247c41b83b9070e1a6474d8d29024e463c5a543879f3e422409388cd23662d2a1a4c2dd069225fc4ac8397034e1ba4353931486930b740f8897f164623aa16ec041076a0d2416e81f70b5a160c29983b523720fa43a2838711961df41c88989107620d43a88ef518f220b4140827f06aa2ec420e8df907ca0f9c2e7483b981a1e4c9014835873a28da3a8c6b30d760e444c485830a663bd4140827f0b9e1d441f3c5330b2e133488b83fd08624b4c1f38c6c8efb0eec3c98ec11db24bac2c087010e9715340e0474590e213861ce84e0870f469429991b907d20bac2c18597099a1d141c889890efa1acc3a58569070e05f40bb8ac28efb14cc2c18d290ea337e41aa841d17611d2e1c889890a660bac2c18355176210746fc887307111d161dd87931e360eec3c98ec109c2160c2998fb5024e46cc535841d06aa28c21f4ca551c22138216ec1f100820d2416e8129876a232c0948f7923be20d418f86bb069b167c63c41298252477c48d41298b0614cc87b874d106e04fc40581270252407216ec1f10082469497682dd063f06cc2c185330b2e1334175817b075626241c382ef8dea0bba16ec1f125da06cc020834906e216041a683911d460c7c48583c107d21e4c3a582dc87d308ec55e431f897a0d241b883b50cc626248ab823b16720fa459591b31a523a6418f8c5a869b07c497681b30692160c29983b507761e4c3ca90f71236228c8ab8b3907d21d445954349869225641a684e1834616041dd8f170f261e5427884fd1d821f548ae86da869307c41a483b5119620dc3c98f5311d50b768b482dc869307c497681b3076a23ac4229157131e0d2434c8d2913160fa624a85830a66165c16b80d307821e443c98fbb185a417a1a4c1b30b0614cc2cb82d701a60f043c887931f763e7c61681272366436c4c5404180820d241f4899b0e8a07c40208349076a0fa44cd8533162224c45ab88cb09c204b475581a70afe1a649949009107638045bb43e987d21df40b38aeb1dae291a3bec96d0d4638ac1cbc97f072e25621f4c1f107d2059c5758b2312210fa64bf896d0d463c1a1a4c04106920fa43be8745876a2c4453d92db11950fa61a4804103e20fa434c8c790e8a1df241dc3b5162224c44658b87234222623a2c3d3076a2c4449888cb234215fc16b87448efb) (ReplayFast.packedGroup 6 0x2cb21c3c041023229e2197c0411c290c4e08c80411dfa29e2164c58d0cbe3fac25190c30e1d086e3308e2282b7005406f9174826b198c8074119861604d408c821b0fd61f9c3cd815b059239c488442c984360b240f48f70827f04fc68e42c98592086c3f587dd1d82056c2ba85c722110b2610d87eb0fce1e6c35383bb0732265210dc7eb0fce1e6c10d907d07224aca10dc7eb0fce1e6c146890b078105ae8508f20827f0a3414791011a01031e063858908a9046609a830b0082046409bcfc716aa4acc2a387930a86212208cc11906c606cc02088dd026e1b24443864a826f0104587828d0b364c7c5c5853705920104587892f263e2e2c29b84cd0232093c0d982cf051a166c8a88b4307320edc3c987951d821f5409f8127026e1bcc2c5856b1e1a441c34c90891f6e0b8c8c841378082236c46b856f171d0466189804106e20ed47d08041059e0f043c98ec1027e1e443bf88db11ae0ed48a88b431d060e640b5832f21523ebc08c8b8b103e15ec09b821b0eba44ac3bb4313876a0c4c3648366862701045598b0f04260c4c5c58537051a166c1da836705930b24379858b08a904d61c3813506161aac3a3830b06ae386c3f587dd1c7205bc45788ad15d6247c7d18fad03d20e4441886ec8d570ed41d68b3b0d4e1aac0f48d2e8d57247c7ee891a8d4f2cec90e4387826a0c2c1c387470d923e641ae89088d2f16247c24387826a0c2c3f587e70f360f0479f82d71236234c7d14135861604d4353838700822b3c5aa8fc706ae010458783bb0d2e24bc0f4835d15660b4c68e46978f263b0402081a707f22e2c29b84cd11ba23640b7859b22920ee441a914f16ea1a5c5c2841908864784253908f0e0a02dc0d7928b0a351a5e3ca87a700823eac34b46a7861604d41c3830b00822d547e38b8f0f123e4434bc35d15650e1e0d983ab0d2e1bcc6c88fb90d923de40b7859b00822b3c46e892f161e0b5c1c4838b07820bdc14087931c723eb45c584cd0a6e162c41f83868d2f0d5c164c3ab0d9206cc2cd8041125e2c3c5c782d70d461aac2c083c117161e4c26685371db23b1c7cf87010772049c37185891e1e3da48e486d11d1104d6185813503d20b247b84135859204d418545ff8b023d8209ac59b00820ed41d6892f16aa3f1c16b83b70f221e4c3ca877f0f0e3b043ea80411686236c46b81350bfe2d0c5598e830f722dd429e8c2b24fa35f2164c30b00820b245678e1d002a06cc4438041076a192c76587168c97010446c915102de07a476a83b5161e41ec5c5853721423dbc70345ff86c62c3a164c2c900820f0479f82d7122d0b2618582c900822d0c02083991b620b5c497456f8b021e543ea87931db21e443bf86a31ebe3a7c37f84ef0dce1b942968faf0ba617fc3e8452585ae0b4c48342c98f2638e40d9859b00820e4449782d7059244ec68e81db03360d8c0c98199199a2c3c0698fad170a2e2c02b86c50b163f6c44e42c99686236c46b8acf22a21e543ea87910efe1dbc1da8ab31d061ee419b832f1f5e2dd484482e30d123fbc29e86990e2e1bec33086f323221c3c13c8553059249f43258d8484731fac3f3879b240505ae11c816a862319845d1430b86160c443f587db01da0ed402081c703f601340d18f4111d50c2e188830b161225fa185c31112b201041da8af306150c46020899882d705ac19b430b8d2e25da182c04122750b9e4ec8952840b15ec40e40418e22010209cc2e702290106188804102721a9c1824139860a0814020831102720ed429d893103ea13242d78a7b1622156478a8c40860b0814020830b13362d5c2b783051ff508161888041040a1494353d05b1261149602082050a4a400c53d4525840a01041888139076a24c453d88df162222649824205840a01041858ce3133508161888041040a24c47348a7a840b0104185899b0a4a2d12020c04106160e7435081a304090106188830b027201043e286a70f9e233478f83b9061604e440a88230f92251c458812706ae3fb457e48158d420d5c79847cf86ae2442353c04106164484188857b099623ac353897f0966069c3748237072a263c40d87870f9e308c1dc80bd12c51f16350857b0a4604e41da87c516760eb429d88150d9a22048528861072e049c52e88ad115e07d48d18d08902b246c52a8ae1114607d498291a31e2501061858311118e04e429186a12242225402088cf102a22d2469c39120f9233e4759153059e0b4c42e896312c20f4c8bc80bd24c9231e18591210272231c80188cd86ae291a463c311061623ac73486a6912b225440f88b59236295457088a3209e22663708f12912b207c4bb48819cb64032188cefd06211c761cc871c903b04bc40e46538ca611aa40fc6cd1041207676684fd21490c46188881d14f60c2c2bd881f16ae2ecc2e3481fa00631445a280cd05ae3cfc3c987971d821cc409f80fb024e018c186481d86220c2c09c85230af61a8440e8a47103e0d5c52a48219f4e1b6a40fc6a10a46205240ec53b027207b487283b91e0e3b1c405900d103a2c741ab8aea903b40041c882d70eba20741de431186161a9c185831110421a848908f0712fd0c46188830b075606cc40f882193360b5c09788c6903f15ec09c86a1224225b4175881f0f263d4a40fced90e021b8c1c4431186160c443e2899b168a33c45ab47c5a242)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21621a6c3c5149d0b7629b82dc86270ad46c9421986b6068c10c42dd85ba3c3210cc31303930d9455941b781a226620c8c1b701a31c44068410d899a0d32068c3370e2a0c2c0118ac9021a008c4c2802316de1a8c0688f07169103460118b6f0f16249472e8b6b0d4605cc29d8581117e22ec0d180d111963a54763914916ca1d5c405874f0ea6487c25887b1104a1c042a4819116b206fc31183e517d9034626681730a7622fc45d8597097a20d4068921f23c21c1472282190a350646640878b124a2dbc351852d0936115c1e983770322033c85d90e30391034645f8663117612f441a90cd16b214ec87284cd0f1624945b786a302e6165c0e38b6501a212540758cd119ce4364935867319ca09f415684f91cf23312086c1a300462dbc593810d0d462da470180230eae1d647cf88370faa049c5b086db236614b45ac4337866e1c4c011840d066d0e5e1cb890500de24821cbc06b00d22a4a19bc3370e2a0e5c58743bb87923b821dbce4507cd0e5e05683370e2a0e1e0b38b8e86f3046c8e24337815a0c160118af902ce2dba056c0ad0e2602b438881b6847335ac97c41bf895a1c1492740ad815a06fc4cc835b036d06fe11c81bf060a0c9e38a830b80462be2182c715004629a40118b4900462dbc0f685ff22da206c4118b611f761f247d68b6b1902130c79984b116b2249485e8b64847306fc38a9003026d06fe38a8040815b02b40df8b8f16aa2c3c5a182e5073e1a8c3c641bf837e02b44cc8dc114f106fe05681b780462db2056c0ad0e2a008c0208a69075a4b84620853b03da15642d781b10ac605bc2cb916d0992130c258868301d2016402d804f06ce146c186827725024a0c55b410d80462da4086418395ee1b0469d40ad8e2a01040568137804629a208cc023124902b60f6816f18a245b40d9802316d202b4086c10d20f62be2086c02316d502b629d8597099a320405684b1098619f437a85ed064d02b62cb853b242e160c6408c3d0ad612c40568427089d01064c280238232264c02087eb0fce1e6c011810d06160f02020c04114f2008e0c180230fd61f9c3cd9203026e043408c853120ca2b1a09bc23900820ed47d0810d0232230455e4023830601040118137036d008e02083b503663e840db82cf078201048a880230f221e543bf8f19060a2d0c379810d023205fc0b290ab073204ac1998e6305c6441c1c64183837e060a185c2cf146d06fe3f587e70f36043419b9203157106de0868041159d060e0208a79023205fc0208183025608143548b0e8307060c0db83050de60eac0d9810d0b36398c883838a821b0de43f587db01da04644b5830b037e04341c3835505a628c21c3d04306f30de41ce8379076a010408c817f037e07ec026816103460c2c0868f5706aa14921bcc1bf008229e2185c3b5008204640bf81bf03f60de40268a4706160ed4020811902fe06fc0fd8379009a15d41828f5b025a1a6c924812b0d32162c10d8a5c86f30c2c19b830b037e04642038fcb243a23ea19bc7eb0fba3b0487881188617010408c817f076a06fc0fd830b009a29e2185c041037e0de408c853106160cdc0968b7914f10de61ce8a78866f0b5c486430b860a06dc3308041023205fc1da81bf03f60c2c34c8e230b1604ac0aa812f19d10c2e18581190a622082185c1190a62010427e8fdf161d06fe19b81190a62419418281bf0cc20cdc1858e330fd61f9c3cd810d20ce05ec1bc835515223e441c881e1020e079a1bcc11902fe01041da8201072e07841c88f92866f0c1408681bf20ce01047e383050cc204640bf804116aa069c1dd87910f261e1c7608ffb025613cc3718379066e02f42e3857f07710cde182811902fe04ac35c83070df60a3402083b5040234dc69d91490bb6193c34487fb10061ab20dfc10d02f604640bf8041076a2bcc19b81190a6241941c381191c320e443f587e70f360f043ee8ec10fb63eec2ba8aeb224e04b415882af09f606fc0d0854b03ce11e406f8b4e870f1fac3f3879b0782386c1cb4337876a010408c817f021a2bcc0db4311847e09da0dbc0411f8e04641dd87931d8243c4587410d82320434298906500822d0c08c83b50d9a06dc0bf8368861704640bf86990d72178c09541cb8d720c42086c30506160cdc0e58b1d0de6072c08c87eb0fba38e43ef857502fe01041da866109e604ac897812f1fae17740ae8e570c320f4c20a8063070e0e447088e1320de2cac100810d08690e1e3f587e70f363e4c7c882d712362cac8bc8a8a866f0c141858041168601045aa86f3023205940bf80410cc208ec279812b025e42ac102871d1aba1cfc34c82d3125e0f4c71c9055156645e47618b7e836f14c40bf83b502ca3cfc1cc8791036e1ccc3bf8699024e0ccc34f836c861704640bf830503061fac70c88c10fbe2cec57087d51e323d6c096908b02561a641884183823201045a18f3f0732060c58741cb873204643f587df1e32418403185310faa3f9430c81650d9a1f6c3bf817f076a0cdc1198f6306d904660e58fa302320e1c1858f9906ba2ec21c3c1cb0fd61f9c3cd81191c220eea197c58d0cbe110c7f58e231de24212189cb4322a21e0a0e5c32f06160c4c1c3835d00822acc020892f03460e741698e0d076e03543c88b8501da072c2788fd90c32186c23e8b74865f0cbc1c34455811e) (ReplayFast.packedGroup 6 0x1d2c4bb8fe912c1230e5488f2b163921b624e8102906f1fa441b473d91b61cf4795485f859a21f21e8c3d111851b96436885e80ef160c03b45ff82121b922fec2630bfd174e2e985fc8c871bdc32144558a7a11524a3c7150f15150e082854292873cbc85b45198a2614622edc4690bb502be98580ae918720d4461485f906a453a12dc25b233911d62b884748b970ed442f42f98b960be20f1c50f03c525068868d469257160c63b4179a3ee09140bc906e924f249424e8b60804b474c8308e050049248e4d7812f12ad1c0e298929c8d2f2c9401189ea826f04dc4d846498ae61c0c76486490d2e296a490c02313f5247624b8b5a921b19cc342490b82c602ec509488382c602ec4c6451f8a3e220a483ca65004626b2482c8cd16dd19d60f78674910704bc2a7d32525c50e4e0b790330a9e0e4a20dc06b08351ece44187b291ff071c84f46978d321a8434b80e691fb16047e0926e91f714d47d947038e0649ba479d26f2016127c03587df0f4e3c6420d48839dfe13723e3c5b322e1152e3e3854b110515be479856f00da2502479c17f00d215ba476cb01131a2fbc53748e985aa2a72354c6a10d5227720d6c1ad13e1239e02a8e4e91a715e446948e5812e014402a8e5091c7050c90748e1819e32ba46fc1a314ad098662f8d2504c233fa2bdc161034615ec0978f011e79236e3668f2291af3adc8f944f1804613c20dfc3e5037d0f3e33b83ce91a715f45bd48d19446233e91889de919b008c51148c7825620ea11dc8c10476231601189ee9183008c4a648af915e121a45ac02311f122be24285050aaa16ba456c023141922ae01189cc9153008c02689b0825304a45534767804627122ecc4170ece176242cc4090c5117b60b0852b20a50b061608858868b0d142f6489d828e1fda44cc491093a2d8a44ac1051155151e2a38a6490b3376c64984151ba521260ba88a88fcb18dc3f286f31fc11b9614e80a3211900be208802e84a7094c3728d709063041c418483f8d16491a41ec297188920de8fb91fb0dff1bfc65a483180b2076c94446e78dce355464182611b6d2056353881519052096308930e904707ec69b4705a61a010c191879f0e090a1e14682868faf043c8c9462f8ba61d8c31787d6903f029c14b9124903b149c41e481b80d6318240ac0f51b691c063808d1c8ffb014472f47478e8e1ff2405c10f1a6d201614680c0900715648c242538dca094c6aa47fb88ba3a2a3e8c76f1d411f3e22191f085830b046ea841719210ad615a87ce8583103c2088c94856b0b0466082b5198d0b0616082bb1ad91f3e66a8d7d056e36623e4c245048e003c55140778a6601da3e2d26320d619ca3dcc5851c41094e1298c8281eb03d466647b1a4a22f4455d4789929a01ac5064783801e001c04d47818f020b5c16988ec8f0326e416a88f2880f101c5024285851a0a123bbc16122c51dbe2cd8d4e83cf411c0f3475d8c1a19ca3a3c747198e0a84660474f8b6619ca3a3c2a51f7d1cfe6d6863d24d22d32394ccbf19a60c2465346a78d4e324c07b8c588e031c04658471d8e92270a382cf4325fa0dba26bcc3f185e135c5de470181e6318237fd1bd054e0a9466e46ed852a378a373c6e718d6098c6b246e784be097464a46e58f0209741288c728da3340414a8d368d5b43f474b930103662012355c40907dd17fe20a85fe8d4f03e40798cd681cb03c4072469f822634da344c2970c29193e0cc82008c9701647be45ff8052175c46a919b0bf917b61a3851a8bbb0d1c93e45db8bde428a2e3c24f149915be476893500d626ea2a3d2ad16d9150e01892668a4b034c4ff44eb89d627c41cf89e289f3281c278c39513f513ae1ca839913c111f631f932288f32a945aa445f91ce2604036895a884f109c06780d51245109e47f80d314c1103650983d51419101e350883a836f49a440240ad815a06da068c28d1c461c3c1448292815b03440568305080e10340bf81550b160a3421387090e1643ec01c846908be4c1c4688b7c88af05449839270884f0c14056817f02aa162c74880d1051a3b8c01c9307084e3b4492b86f31e8e4864089844f8fe634da213c28d189a0a4c6a684f11cc5103606880ad060a04b42278cf5025a05fc095845719f6103414a82910b1a109c677444f8b1633d423e828d052a33bc812908709d510361468cfb052a0a446778cf30076421c0538e232431101e056812d060a05fc0688711081a101c0aa847901cd101e06880ad02fe0c141468407089d13c63798288889f162c0968cf5089e11f667d870b14d911e667a844f19f6115e38586a919f9113e1468295052233bc5558cf2870f00c43944305815a0c141c38b0e884f3d9c6794387815a0c141c3440d851a08042038cea860b1c5418244079d2241fa1fcc22b1c6e08a219bc1ef1dc10c9e2db88c4839314dc81290e9128902b606880ad064e26640118b6d0e262c3c5c786a30b02237446c802316da068c06883f901ce07043a687530faa209492286ff16fe191419b8b7525f2072219bc83521bd0c9e38a8023130a1c4401181a315f21e2c1fc8b6b0a76165c1468b6f0b021a8c3a28753104a1c0437180c6836f0c9c58740d1836e034438a8b0e81a30cdc4a180d084330e94067891a836f034419b802312862be20c8c71315a103460c8833701a208640db43e79e16)) (q (ReplayFast.packedGroup 6 0x1c17e91fe8097034c24b802300262c245a4906716d222f445c87eb0fce1cd43ee87ad0fb63eec003817f05fa11dc34c869d0d4a06ac5b090c108ea2cd47fc80fd17f60f5c31686010e4e012a23bc7eb0fbe1f5429486da85fb004c0118b091692419c59387eb0fce1cd43ef87d50a52403432d869903562d8202bc41b004615d40038013161222fc45d8b49124a11dc833805716ca2da417e8b588cbb2c2400987028c8f04cc2018fe6895b12742568839020603340318f950cf23b6a2a4c53709ce2df409383d3210512ee0b781e91c8505ae0b58924818f2b2c063416b836605bc0f48ed50d924284443816b00420234370836685fb124c17e44779692387449243d18aea27d219bc49f00462c9c54e8337046a2d847b584a723f63602063c53d0dca12e469483d125ca4bdc063441b80263ffa19bc2d51c690bf61b189d70c362a720c8c7d900ad02ee05d8e4080af023c7f6853d02de07a476a83630292050c1ab805700423a1c50d417583d23e1a009c013000e370438983610322004c389800706c205d40e5c39f069906465758b1d13b22d5a0bacae123022d120adc4bb1a29015e2cd91f70ffe49f2009c35b000f001c02b8369000e015c2ce80130402056c770819082b7008c02b8984825300ec06140578e26015a080c2210b9d015e09484e30fba3b04003805721e22c4202bc129236e05d40ad812909c61f7c78c87d50fba38e43d680070aea3d6407381011602072c57091e51e56418457e8a8500c614d402b877d1c622c120e5cf79019a20e416a80031509040609484e30fba38e4003815b02ea3d64073889111260e9c0d987df002613dc5828847092e2ae40e5810123062b82080c7df112622440d984f7160a125c0e580d30fce1cd47bc810124d6436492086730bce04d49138afc82032c1406987e70e6a1f6c7dd8d2915fa4c74035810108ee0ac465041cb8b123c643d386991a52106c57e41758252004c00391b71221056e094800702b63ef45ab415b8252001c8db815a826713347a841298e260bf4094899b13b225da094c2fd025206cc0098f79019a23ac4cd87790fd63ddc35180e70fb61f742a685490dc63e7c2668fbb212a049c4c6858923663da44c590db131d04a64bf871305fa46044cd40419c76039a009c1290026001c020852b09c61f7c78c81ca8253004c003859b0aea008c02084e30fb61f747dd8e39025206cc7bc80cd01be0c2c09681750de62d948938133249213ec5b58699166a398c5b0843d1a5247ac5ac4175804646dc5b741298082004c003819080830104009c00703de004c19b81291e4a0574893412982ea1c4c0944337800e004c442817589c61f7476081ef0aea3bb40d08f27066e1c4c588815b93e62baa009c2fd000e07bc009871302b6191c0ba83a7133625dc422898f1c8214a474f8ebd110505d6389899b12fe2b744bb4013896a197428b81750025197606f8ed51df5191e0ad82fd0e2615d419b8d4b133625fc422898f0cea14a47b08e2f11050bf6003896c8397008c57c9135164d06460118af90d362d22094c4e30fbe3c6429591350d3646dc58d40fb85fa41b2003c65d0252001c0c881cb025603ec83386468e7b4ae4194470380462d22377c10b040119760c881b30046001c2cd83a901f6138c3ed877f1ffe1bcc323812b099a162c27987e523220e2c1718391164e05945b483328c8f138c3ef8f19004642ac59343a9875641c20c8c0fb000e008c271886b169104a60038ffe81f7008c4c2800786be1c4c0c8800701f60d4c4cd88a5025103ee003899b01f60e441d48ab5168a08d4323873d1261191e0b2857503de236c3c28f051d524084855906109ba1c0c24580e700c6049c5bb91b3022a2e0406f848f170d03ee32380fa8253138c55a89310dde2d1207dc575156a24c403482d50dba03ec72b8b771702049c09781288c8f07bc1a9874b168a2ad43238b568a3f19746184191800e0644003871310be2ad2094d1b301cd03ee6ff8a3d10d9001e1af851f074e0d4c0bc80070a5615d493787dd0fbe1f9c3d68e390faa3c6439a8f5901ce03ec452814f220641842b6861900c6242409482070a6a2aa43be913d093a0f4c7168aac829f3c6454587a112362cac16a913100d2049c43691b3166503ee3ee8e391eb2039c3ef8f190faa1f6c7dd83a706a605e40a780fb0ada29f448482d110f915b68308063220618644ad83c9179103ee3ef8f191516246c07d8abc829f0e9c1a98179131206cc0f7887f02b63c948d68e410a12033406b814f0ada453418c88fb11462ab45538ff9155103ee034911d02ba03ea452c3a7131207bc0ad80b91c81001e1af8006908f034c24b857505a23fca003c51f074e0d4c0bc9153108e25dc4b08235000e23ac16a83c91a15001e11a8529074e26240d981ef10fe3904792898f000e220c0ae87db0efe0cd417180b92299196e24e85291072196c07e48a391f613a47368a2881f71f9c39a87dd1d8244fc16d8da901f5147e1a983070006254c28f852b09c61f7c78c87d50fb61dfc5488b1d118608d4881906112b6247c46d861900c607bc1c8874b1791147e27187df1e321f543ee8ed90a560d4c18380030a3e153c815887d069a039c093869907222a643d0895b114a228c59582d511f646c448d495b8cb641824a9c97f06a60c1c00183c9078a) (ReplayFast.packedGroup 6 0x18c09386db0dbe1a6430c8263074609820e1c5a10aea070c5f785ed02d61b7406680631f8a2bf20e1c7eb0fbe1f544b686a310fa0bf41a6415785ce27140a78a2302ae0d4c4d8857313de25348138f9d218d055e1738057029e0dac1e28989079226c42b9894d0dba2834263857310ce25344ef88f1204e05ac35184ad024e1f7c03185350faa045427781570c32016c21c414f80ae0f241e282e7038602f40a7835b0a91053e1b0841b06b60d840a78041099a14dc1eb84db1451053e10c899f135e26944d3918d029d086610c89ed22ee282c1f38ef6843327bc4ef8a0d14261b340a7c4992669015e17380571566015c1738219138a14a40a78353057628c20a7c497156a25845f78a8480af0b9c10c805706a6053c510841f94f2454451f8b42829f0b9c10c8057083e01041a982e70a520aec4ac87eb0fce1cd43ef8f190a52053c7848902857715d415d847680af106c20f87eb0fbe3c642a785e31202255c522812d00ad178e4ac8167148d1686588919f1335153e3f587df1e32153c4b692431221153e8cf88eb0a9b0b5443e441f9362288c2b9894d083e23e2256c0e70d8212b435091971a56098c96f889f129908661b0835b043215265d5834c89b7309454d42198432106e1828a20843314a420d87eb0fbe1f5410c8a7b09b6403452a44db8d46291a10cc7eb0fbe1f543ed80ed0aea14a423b84db09fa4cc410c90ec89b714a436d86a309b511de23b893089b724444de8ae08837463426d89b1231a14a420d87df0faa1b6c49486a3137a27b220dd26f14450f5e29b841b07ad13de130825f04ba319226dc9cf133e26f447744ad81ce010470287df0faa1aa42774497933a28bc512894f236e28b220fc06902d50bf684482af26610b9e38a871305ce000c1ac8a2113de276451142e78e260b9c1af830485cf1c4c1b2800306b20b9c1b2800306b20bf2173c00705ce14ac00385750b461f7c3ea82e7025a449c3e184fd10ae294a173c2e712ad0bf629481a324661f6c076919f05f9106e73a879f24a2139400491e91eb90f5e29b8e75128a13a47ae814b1f0637ea1d1c0bd052e470c7b943a1874a2b8219bc67d1b9247c454f42cb834623f215dc361029b3ff41a981a30299065e2b6853524f905ae29581610e4a409a0a6d27705f90406288846a815f040420d816b020202bc15d83d7092e14a4256814d066e383c165890e829b02bc080816b07ae125c15d84ad032e0e8c1d08e0f02d205321d1c2bb03e602bc0cb810102d60f5c24b84ad008215d4294853716520e8c24c881d266616840ae81270fbe0d940cf87a71512018c30d841e895b2bfc7078b30892f0d6c15d43d786c20aea19bd05712310aee0b58101095905ae5ab810190de0404437804107ae14dc15d81a3015e001c24b926f066e1f6c3ef87d502d6276426d83d11225136e351859d032e2c5497c83650e91125e1ad83d78576152219bcae713b22c5a15dc36110de001c1a9897f092e3f2a0a6c81d15f502be631800714ba001c53d80af05760102057c14d015e01042c4800709b6460451d88f312a105360a68b57066e22dc05743378836053619b80410b123e1434c80af0aea053480584f706ae0cda0a6c041029a162429b84e507a646cc7c28699000e402c52c87eb093e1f743ef90131d82186430d83d7144e28d410e8663053e02dc230843d9c3e1a1219bc0af066e10f4256854d12f910f620d8337815e153c19b83530a5215d421e433793e614a419b454f8202001c4f989588a9b14ac0b0913289ef14a421e40af89ee2d5c2a684f7015e14a491987df0faa1f6c0d1836106b605ac74f8b1c8a9b040427bc041015e14dc294854d246613dc3ed80ed215e0d6c5a2454d800e29ec02080af057714dc29484f6815f153c2a68101123e3f2c3f587db01da416402083910b1202f416382bb055e02bc6c9454f92fe15362a684e30fb603b487c841b13e61536437899a8a9325fc8db8aea89ef153c7529090895b3f544cd4497a2d62c7219bc575066e168a165c0cf1df21d541d28d7b0eb6127c24b8aff0ee22bec5818b8909460b2c54144778b461f6c0768ef916890b2e33682ca88eb3b043a2443d8b461f6c0768f4c8837001c53d43d7800e44fc2a68648866f1f6c0768af112fd015e89889568083010407383371c0a1f6c07681a300ae0f5c7018ae087af1c4c073805706b64b7c8cb8b1082af02e4059815724290cde02b80e7000e1c4c5208ed3000e291a02bc36100ae1c4c0738e050fbe3c643ee8e390fb603b40d1835305fa04bc7ac84dd16890bf6701897680af1c4c1b080e7000e0d4c02b86a10bc6256202bc00700ad05ae0768ad28203001c52e40579246255c3e18a52809719543218100800f008c00380130096197402b8e1d036614dc266816f0b3622fc45d841b09ee14a43f586f31cc62d8449387dd0fbe11242a487d50d321ad4357900d0b9e1064593405780ae03c432e81b3000e012c29b80130b36008c45d841b16ca1fac2c586f31cc6125c3ed87dd087a3eec3d68e0916b2031c5b090c107a613940938d7480af005432e80070096004c01188bb02d5012e025801300462dac71d8af88097008c009841b00ae001c5b583631612004c0118b49000e012c5b281b30d8a0bf40668b6120ce1fac3f38735153a0cdc16a8b590a7a12b217ec0130046))) (q (q (ReplayFast.packedGroup 6 0x3e24010814509ca11843424213837a00bc1ae84cd0a6e05cc96991650da6146c202870b03ff250c2d9858b09ce25140a281951e3a1bf453e84690b86170456185a0805f1b4c2e185c10b6605cc29b858b099a198401784e7128a1c3c0a2855b21364b4c2028a711e3900be33080570a6e13340b984190da616fc2d981bd1e5e07fc287835d0e0a084c19d8261174e2f941ac86170cfa10e401743598a6e13340b984190b8617042df85bd0b6606f43419117005d0986109833b06ba2aec053850f0a6e13340b984190da6170c2e085bf0b7a0d6430b911707ce434c1304359814e143c29b84cd02e6106436985c30b82387c869802106b20204030421386ba2aec053855d0a1e166c29b84cd02e6106436985c30b82084c20d802106b2187c22a808115c90d662e185c10042143c2d982610cf219f45fb802f00c206645e18bc705562e92017c59b051a13545d3802f01d509862e185c10042143c2cd828d0b66135430b868304c22e9c0758be5005f041c05e83ef17b62f545e0802f17210986287806103322eea109c0570b7a19441f341ff837a133429b81730da6146c20286610b8617042de81ff053e029c01090d3202907fe797858b06ba12220dec5370b163f6a0b5c3c903fd004e389835900ae0d4c4ea801306a60d6c0b5805715a20f2458882131a0105ae4e1800707ae2a0a009c3530026039c020835b1c0a1f7471c854880270d4c1ac816b0026015c4ea81bc8027015c00989cc837b05ac02b8a7d139a0f240b580570fd61f747608a29037a0cec09391a9157105ae37d8261077605aa115c0ab220e392c2b5416b86b20d6c11583c9138a253402b816b07f2420429a8c6100de28320b5c16b03ff1b4443e416b8cfe15cc4e2894d03fe018c0b589b084570f2402b85e307f208a4115851d23ba4b8c2c487dd181a23b22f1c87d1a020a5469b85e30cfe2c622f1c6fb1db9168675382928aeb0f7c25c8432837b06f47da8f7714650f763508a0d07ba284a1bac4c106e909860578260829f001c0a7456d83463f2c81189648a9f1c2c4a2454d8b12251228fcb4514f60e9428f4549929a3d144ef451f93363f2c53d447788ee409a1ebc3d7233e28ba27bc0cf01a626a226dc86700822372256c5610ab645947fb449793be001c58740198032002c06144898a6e39d48ec9251128911e64cc8013129911de777902e836f06dc14542198e760862041c08324b9107e7228e8100420e2417d83b68837051409241cb93de072c4fd426184c227ea1f3c7b118610f5e003894f0596257a1d1c7cd015e1c721b5c9c505cb010455942bb9c4a464a122c443091108d62b08ff70c1e1dba096c5b50442147a02bc057025a093c1ac835f00061c4c0ab87130e2a0dac29889fb1446091411a82ba848b1ba438a85450ae627ac366816505ca09147a442bba34e27aa096c7150e26015c09680af05760d4c23c8e83106e0f146be42bb80ae04b40abc0af015904b64e282bb06a627bc15d835302ae04b41d181ef078a1d2c7f443a38576055c5118a2106a60e8c4f7896713610e8e1b0894c8577055c5108a2304c346044ef41cb95ba277a0abc05713f504b638a8157025a072c13082bb06be02b215dc2bb150d09861f381cb825a055c0e589c106b227aa0e5c12d00ae072c1ac800313c2460438989ec839704b40ab8057136a26dc1a989b323021c4c4e1412d8746055c02b83d708361c4c0e5835f000604b413087b3171d09860bf82608397072c546441b87ae0f9e02b8713015d0f5e510871307ae000c02b83e715ba288a1f3c9d913f10f5e0ab89c48747055c02b83d707461c4c057836a87470e8c1ac836512e50f5e389815700ae0dac05783e700060d944cb897b0d460b941eb899687cf0dac057832b1562257454683611502344c3518ab107af0e7c3c6436b86d60d7c1b08934874725741ad8a8684c309845a9436b86d60e8c4a58949127224f456e893a87470d944db89c31366270456e89b486d70d6c6bc42fd85aa322a0abc71302ad0b9e00c800b041208340618663053d055e38a815684c325ec0b38ae8846b46348bf415780ae055c130823505770d4c056426180ae08d42a688f4846b02bc2a688f882af0f1402b82610576055c2a6891682af055c11a84790792093c3a58d7c8577093c47a89eb048a08d416a83c51ae61fa48fd91f71b2a36fc15f8cce84c30f1402b8261015e0b5447c426180ae02bc4f782610792347a130c39f13f509164f5839f13ed086614e846a83ff098427b8c5d04c6341a0e1c3211ee5015e389871500ad05e612382450b7e004418040fd80d203f202bc1ff0386015c5c780ad06a637044cc83a705ce0dac7418179168605946e082e7156623741d38989043207bc7208225145108664cc8ab3125e0b540348e8518e22e2c5478a111a36464a0ffca210387015c00383a705ce27140e1835302f2001c4f78dc1129a14ac511926f0fbe1f5478c856c838737041dd836a832f27bc4ec89de80af0b9c02b8ab31442055e1828353083d053e4ac8a552332291a02bc15705ce015c51882cb1569015e0ab8041029e015c1e483c505ce070c10c81ff06a613342ba895914aa14a43f586dd0fbe29ac3ea8f19032d08661e283c900ae053c0ab81c30bc629ea0e1c5750082070c1a982cb0e4214a48bb87eb13361f7c0b588190faa) (ReplayFast.packedGroup 6 0x1ab222dc28d08b5072614681c88dcb0a3483f46dd9ec60c6a1d0c3a1063504d609a831a8437086c18d413982720c6a270c4e10635062614681888db721ec18d424984920c6a368cabb06351b2614690808d530a3462746a5851a48fa34ec28d22c11a6e14691108ceb0a348a0466b851a421a334c28d2249199e14690dc8ccb0a344174663851a21c2330cc03063519761468eb48b4f0a342d3465b851a20a232bd2f7063519561468aec8ca70a348124649851a43fa039c07306350a2614682888c8f0a3498541d183a20c6a321c28d220d18d63f1831a818b0a340624207840e0c6a30bc28d173d18561468c208c030a3438c45e3851a209a2e7c28d1cc1173614690ce8b830a3430a4589851a39922b9c79d063515b61468e4a817702ec18d429d853a0c6a10fc21f06350896112831a84630a341184297852e0c6a05fc0bf06350a06140831a816f02dc18d421d843a0c6a116c28d045908a6146822885070a3414145498cc60c6a28fc28d0cd5032614680c88443088418d4227844e0c6a059c0b3063502e605c831a84ff09fc18d44e9a0a20c6a256c669063502f605e831a88f333dc010428f981630541478bea883f37746b182951b69106e69b8d01052a34721fcc63d0109003600684ac82e700340b943dd801a107a11ac00d0469012e006804a878b003432343bb801a29c21dbc00d0ccd057e006815e872700341c941bf801a06fa1d3c00d0fa10e8e006876e83cf00340f343a1801a0eda197c00d065d0d2600683488273003409c438f801a194a18fc00d063d0dfe0068fc286d700344594087801a021a1b2c00d25890d86006904680e70034039435f801a1d421adc00d26410d4e0069116869b00347964327801a328a172c00d16b90b2e0068d02840f003490a41f3801a31b20e5c00d211d065e0068e8082d700347fb414f801a3d2a0a6c00d1ef503ee0068e4481cf003440740bb801a195a042c00d0b9d00860068020803b007401cc0390e2a2e3c51180070036004c28f40398e2a02145108305007207bc38a8a790e2a0d4c94a834c8073003438a80851442015c18d83050b02006c4cc853111b202ec093835f00722acc7e48a791c8219d474183a7059a20dc6b840bb8e2a021451083050e2a0d7c559835300361c544cc8a2122a22d0c7bf80e723662dd400d87151332059480240858e2a006c042894d08f2004c4ac8977029a27644b640858026021407d80bb0082138c00387df14aa1f54103910314d6186c1af8a30817726c41e2800d03de218c05d40fb801a006c0098529079e053c4d889ef13be072c0f78e9f074e21fc4098e41142e3c1448540858036004c2b990270fb603b40428197236e0e842b640858ae6409c3ef8f1900260b2c4f784dd221e049c07391b3141a1b741af89c4803b1c545bf8a131702001c1658a6e80370d9438a816b06d6006c1b0801c8037003400d88350a6e130438a871302d607cc02b831b016a0d841ad83f9010a406c08a8ac3077605c402d83a317560b941e280fa85cb14dc266855d0a364a042a6846905260dfc56c4085801a0d6c1b0801b0b121c54389816b032a063c7a582dd083640cc0da83a28037006c38980e703e6015c453871502d60b944e183dd1381006e00681f300ae229c29b87150e2605ac1b0835b079e170400d90f5078a0c9c41991cd074613a44a292730aae156414d838e803700342e0853706c20f3c1ad87150e2605ac0f98009010a052c68483a30a6e152400d8c4a8b8314dc02b836107f21c4c18d8293014e0324756803d09d249ac2e045c39aca1bb46db45c180ae44622a7c00d1585095654f868482d70d6c1b0824f03e6015c2e1854f0b8605ac02b831b015e2504127867f0cee351437e825904aa023c90285c08b87093c02b89d482d7093c02b89d5049e015c3e480570636170c2e6867f02d5173630a88068b871a0c08886fc8b83354465e82bf1ab5153e8fb8c250f92045434080ae8a9317142db805723dd136e52f8023134d12ee70b8f7923d112a6330831a892714ac82443cf803a22ec14fc02310c502be14f829306350076106820900ae0c6c14985bb0b921c4c3358469015e17348e6884d1f16153400e40af8e261c54428888d015e0f144c443cd8aae46ba060c00d041a448a012ce9d250a1a54387401b833e05b41e28fd2802b0594012400d892622fc02b84bb002a0f34006801b15b603042c484a9079e3fd225dc49309761c5445f44bb89b622fc249c02310cd11562078c9e883336546b982b7199d0a6e14d9028827f1fcc69b813f1a2d1016222863508d50f5e52e839d16910d663ca8fa486370c6c56789cd000e0d6451b82cb15a10eee0f484bb03ba39021acc023258d0c6e45590ee84c31094216851a84272d7c0118a0e83ff162c33241bd80be0d120b9c20d228d00be0b98537099a0d6c017861306820cec2ad855d07120c6a017c35d06b600bc4a18537099a05cc20c85c30b8216fc2de858b037a07fc109826117ca2fdc0ca842f09c909862de85bf0b82170c29b84cd02e61064017894306b60d740de8ba103fd084e2c585db0a9d07fe2cb8c4d1f3629f45f28bf703321a0c88b89c7139627242498bda837b06f4017835d099a14dc0b992d322ca1b4c28d840503fe1c1c10981bd005e133429b817322ca1b4c28d84050c1e170c2e0858b1bfa)) (q (ReplayFast.packedGroup 6 0x160c09283e9096232042c1820d088604048f091e307d6038c1e2863f01f60a1405b828a81c712c422191e3041a393c83986750156038c99181db07b904960c084b10b2e0bec22191e30e2a0ee42668533190247840fb8401024a003c3a584030f9e0e4c9888e1f0a3605cc33c881f0d161a4c13b86fd24aa346453f41258962110c200858502020fac8f091e3041a1efc242863d010a029c0108e1f028a06d409243b98302281c388818116de04dc17d84b10b0a110c08083d3030216045b586a10a4613643e587530e890bee0c0871505f62dac1dc853b0b060fa217dc7150e2206045b7852309aa0ee429d871505f606044698137140e2d843d48af9081a1f040769011223d1036350852309b222c41e98bed16b1100628b81710f7e120a1e0c04f01810ee60c0871503ee12c449283b901563a4a1dcd19518a50e4e32185cf26210bee38a8711246e0bec1c9922d0cfe1c921c9c4b1072619e424343938cf20e4a1d4cb6f140e2dac8708af8872710041fd850b0a2a145c2828711246e0bec33f8725007a13840c084b10b2e22bc0fb83930c4a2cbc5b0892507720ea49098b588773126c5ac43a99b8637d41568d8e872718643148363140e2dac4fe8af885f7147c2f2412585f6049218fc02313bd09e633c84a2830309e40c088970156008c258831f08860e4c95a881f262219e413b86fd13890e4e08380bd0bc647f218fc279030202ac7498107063d09e613c84b10c86170424242798e22060401183b50962083413c840307f604dc511802d06f60e4c7b580bd016e07dc70f86e107750e4e0118a0d076a08341dc839311f21e2c4a68ed713f609fc1e083a914390f06506840d0d42217481e922123190ea60a6884087270b5c067849b19a10dee01183b5119e04da13cc18109621c4472784830aaa49a4243867104f219e40df85af00460ed41bd817f0ede07dc1c983a911a10e4e0b0802314460ee44e283931f210ea62af8597021e1b741aa8c05049a316c02e82f318690e4e01187930f2a38e478c8eaf23a6018c093922b108228344588a1c86f7060425887110906155413c81bf0b5e008c1da8137129a288c0fa923111f2277c8968357076509e62d5853b0e22060413c831f876a22a213cc0230ede09e42e588f684f30b5c47042259a46349c2298d20837f0ed41ce813683031c4425984b1119a060429d81ed02de45b43fc85af190243cc2ac901f037e2c343c241bf83da008c106900306fa2874011918d13de1dec42e8127072610320c0c4b3004623e4466822509e20c7c0bd84b109e20c7c93491e3004609e4106894d13f61ba47aa87910f261e543c38ed91e320dec11b8545143a3bcc7628699024e31e40c081bf0f110c7e16b8023231a25344f789fb0a62220443086990e66373450e4225919a0dc411d84b1041a3de40bd80ab01c608942668533063e0b5c011894d13be14c4351882107821b1c27e87951dbe3c643c48eae863f0d6c35d831e844b1e743508f7901c60eac0d98023041a2534953903b13be049c1d482eb22fa0d541408f5d18b603044e282cb23c6089405f8e7706520ee430285e70be640f45f68a0c8f3b008c50e4637992e320c14a8c6a8bcb168438f803d0f71147e31b85e50a3d1e3635992548f0b12c429d90e50b5e479c6fb855525911df6051805900411dc60cb838c8c0b141c89c43f98c0a0fe23b7c3b5026d1d56592800713c51d462f390928e9f1d2c01880968e97013c473466b81da1f6c3ad87bb02c613b459a43d78d2a1be21a8c17b07560d421cac3d7072a2ea219dc33b02f119260c981fa8c770514010401d9622138c3ee8c0d003918064e8802315c5153e6e88d99052236c2202c39f168d0bb61b081de83df45f417683ac81b716f422281ca80a302f402882090982197c05a80db00761c4c0f7854f0ca610142b486f303ce0d541d6440580a2197c2c684048a9f1304028865f0b1a0f34202c70f064619aa0f7c58d0b1208b41e6923880a3036c2608209080a07bc424811500a2130406d803b0412088c0ef85890456200a202c4c101b610142a7861115ae18ec08a454f81b610142a786010e8d153e10484c101b618ec42481151aee0146028854e880b036c10484c1007610143a582228c7707c438b4223898202d41114405845608b42f586848447212495040db81b616342c284510ea9036e05e822301b6002411581af09a6037c260859b0b1208b420285b30bd62432115c5f1045a152206dc20901b6153a111c0db0412153c3b884c10c761a142f58223001208c405e422381b6035c3b8821d0446082401081af0b36134c115821d020e113a31dc0d701b608243b7863b017a037c3a786488c77036c31d86390ea11de60038b6c8ee31f4c06b80db04121dbe111874900411d2e0f8874a8eab007438b47518b364324104854e8e9707bc38b474986420c5481945d78bae105412d473d9d72147a393cecf21590c6e3698e50851b0a344ea422b851a08aa0ffc1ff06350f9e1f3831a82e705cc18d437586ea0c6a2d0c28d0b410f761ee831a825b04b418d421984320c6a173c2e70635012e025831a87770eec18d43b7876e0c6a392c7ef0635015e02b831a8e431cf418d43a9851a0ea21c3c28d070d1c761468e6e8e330a344124705851a4262381c28d18cd1bee1468b9c8ddb0a3460746ad851a) (ReplayFast.packedGroup 6 0x2ba0d8c0af1b6a335c6ce86a704ce0adc6c0415381c608742d580f1018e0b9c04f80b706c21524005871122da12f404b827500aa00cc13e821911ca20fc74d4135860a281a071c0c7097a45b4002800b00d1027e25e80c722da002c05f800500d303c41c388148017002c33b80050a221bfa005c09f0016001471480c701e2161425e859700d209f423592f30b8220142d081b10b12038471e867307fa09c486b40e1981630541488c38813f002c07885850cfe189c03492f30c2a1682034c4470c860382005c0c70e2a45b4005800500d23de41b640698b2e1c4425e8585018e1c548b680050a72152405b800b07ba03c417380bf00d204d430f80e30c460d841d6809f0cae0dfc93a844506d5027e2cb858522da14e405f80e3075a075c1a18339013e0a2c31f864124c615ac14b81530651027e05782e10e92027c01040e386c2079c07385630ace11ac2178bd7037a091a034c0f1018e0b9c05b8715001602fc1b080050a7212f433c806920de385c0738e1f24b6014c3a340699c5214e48b680f10b0a165c0eb80690042496c029836d1ef2387c3a340698022134c04a8e3d07b610e2005c0b70a9200147148539018e03c42c284bd0b2e189c04182e7017e1c6c010836109a606bc71e86730eba405a002c0c701e2161425e81d903aa002c2a480b700d20b9c05f80050a72189c041871b0042134c25786711c423b7c7b483e10692391a002c00b00d202fc06381db03aa07648b680f1212e00141aa85ab01c619e40dd86dc800b031c0ec81d503b6002c034916d01e2152405f909705ce02dc0f180af03060ee413b86210c4a16ac00241e3818e1c548b681d903aa076c005806906d2152405f84bd0442298c13e85ab1ce6086418d81e2843316142cb84a50432157c222875d0a35078e07882e70b0a12f42cb84cd0a66038c71e8e730ce60d2472840e3897a152434286250c4203c417380b7000a02bc05f821d14c5001606380f10b0a12f42cb80e301d2001402d81e308d60fc42668e511c9215ac31f836a83c7157c2229269074602143498c5a81c7038c2524069818e1c548b682dd00d208ec64180f10f02008c47440698b5603c4063800b05ce12f4388871522da0b7405f83dd03b607542c2859704f60b640f184330aea10e422e82790cf215ac1dc884f05e20bd41938b9900d2309a193c02305aa0ac454b8dea85eb2fcc60d42f189f21e0460d42d98e2212f4063871522da076c005854905ba03c40ea83dd05ce09ec2b28e9905b202fc3be847d016e16ac92d86790ac20eec04f8691250e1af462b833100d201bc203406980462a5c034898485b303c416c8801095d0b66005871101e2031c0ea81db22da0f7416e82e704f615842d581d90df21a4476f84ae84f702dc2c2832705b21bd437b84af04f50b6605b838b071239f414082d885bb00c453342d985e609ee25e853906a6496a005c0f10016173211dc0f1072e008c2b741c985e20bd41b4400b818e07540ed800b026703c446440e18cd202ba005c711018e45b407884bd001604cc2e68533001245ec97291ca8017031c07084bd0886478c38a80f10b0a1c442e6800b0cd21b9401e8101071e0d342688f690d2a1a341948a1f0c0209ec6d28d9909e22bda063c715018e0fa422180f10b0a12f438882d90a76439409281c90a9202dc05f82e71c4202bc20693110e76122411d8e4f08060eec0a28e9b05ba4b943b883b106ba2c4c8948cd48477133429d859708fe0e9c41f81931d35072622184bd07d2049411d84bd0886478c2c2866f0cee388405787030bee1cec20081c8881b0fa425e844323c616142a480b71c4202bc98885f70e7619bc200c78d01090b6638a82d91c9e14140fb90e485b3028c38a84bd07d2110c2c28b71245a19dc09281f70b9a0b6405743e9897a14e471483fb04f2225c21c42d99902086211dd0371ed508161838304818f081406387110e2a2dba102c711119a031e07880eb018e008c27b82d71999031e0788715084e0814075823b140e1c5407885971176031c5b585230e822be41b18a9d05aa333211dc71516b21c54078842716ca03ac25e849519ad08160788715097a07dc64083e9118e26143508205140d08de030802080df008c1ee84bd0e222714511894d0a6208dc0378d1b143a1a842bc823b017a4aac3c987951c721f5426c911309dd08ee11b8023129a10044e2406f804625344e28585141a01bc299841c80df1c440118237138a2534506806f0c3632540118a1d14462714506894d0d4201bc5dc82d3191908de11b809d05b202f211bc063004625344e28585096e08dc0188a671c52285c11d876f037e1eaa11dc02313f64cb47bc823b11f108de011871114460dc41ee82d9046d100601188f900d2008c47c82df19050fa62e5876e846f13c401189fb1f221e4c76c80bd046e027468d8a1c85b3008c4e283dd05b20fa416c84bd1b6a008c2a18ccd080219dc6dd8f6b08de285a200c0310b420fae087841a87d3008c1da8585097a00d437d858910f2169c11591a508d6111c3348051021e482c02689aa87bb1c541b7430b8616277a1e2c05706dd0ee6257877c872f0e5c22f43a997d630e414a8c14872700f44024119823223e20c1c71101c61b040c08715030604940f681550751060e0c080e30e2a060a17dc481090e076c62d40e38a66)))) (q (q (q (ReplayFast.packedGroup 6 0x4fe01d82310b6a074409f43a7874e02ba1dac0050e2d0e9e38f80a70ada3e341d1c005074300e438b439d85ee222201cc3c900710e5e2e08684871f058478143898a6e3f6c1af43878fc205621bfc3611aed0dae306927e81a300c405180d0869b07ec0288200807f00fc53143498b7e16dc0b584e88687009c2ec43338a0e432a062c461007a0312198c023143a25343bb8136864f20b4042431f962613ac0118007080a1d5218dc25d04a231d218bc317193a37b420a8df0862f0c5c64d84171bdd0c5e208845486271abc35a8084860b0aac66540398e260c1402b8313014e19a401c8f66860b0c4c18280568627015c0f3844e861742d425b873a860b144420d42f59d22153427f42f18806065a170cfc716d9023604686c885bb14a475f9298835b24fc0038982834f06b40d388de835b06b44d1414b829618ea16cc08d23250af601d85eb04610ade4f189f11c1e268a144c04d026d071608e81c485070acc66d427d9a6234e46308d351a3a17f4658427b8d6a1abc017808484f315fc290915907aa152a030cd5900c2182449b4267805e1b0a11dc6f3051108de38386f884272264109422d96ca24942488b608447029c064421782a6083e31e8631015d055e6148beb06122ef2068c04f0041005629483990029027e04f80d10b1209c41398a4281a3027c02184d3182a0a5c60582a5175e034456640e1800a42d2065c1f7231207ea04fcc15041e027c0658bcb052e038c10b8c0a8197027c01f820f0412142c28080cb01c248dc053822d021204440ab8437043309a430a40cb841e142c28080cb086e10c4088871e8197027c31380ca813f305404f8237181608244328216813f08dc10c85010a1610cc21b820904460384267809f0dfd088e2fa8209053a088a10ccc1509ae08641168113179508b610484d30a16140421984310c2e08b210cc209099a142c280892d043210cc619886501ee2eba10cc4cd125a08dc1688c0b043208242858501053a089c1528223175e219421b4237841e3d9a116c07d040d088e33d861f05c1086601d850b0a02086421b8627266d08662858501228a10c4088820f246e302c1048865182a085e1528bae841f12e42af850b0aa6140423584330862185c14e41f9899a43520f3c51100ae49841e4916e83c70c5c94241df8652287c00141d980fa14fc3fe41798ffa02520abc50d0a16134c11b40cb8be200fc11640ad8d8249042db892a803b190c32380cb0505006e18f89d280070c2c38a8002802703c440240038616015c00980030519004e00e830b00ae055c001801d0616015c056801300360e140bc82d112820c4c6d8400380060c2a0abc3c7027d02b6185871302ad0106232871e803b0c2c02b801d008208c42da81d0808300ec00ec0ad0616015c00d80f1003a0104288871f106a16820abc30b02ae277a020c30b0082277a056c497003603c40fc830b00ae006c1688d1c80270c2c38a830b0026007200dc01b0615007605689da8037244438989df015a006c02b801d12d900560b28023077e22043c887950f321dfc3ea8f191e0a0ccc36f92e30baa00520e8c0a7050d073e002871e838310fc247839d01aa19ac0e78b3d09f649320d8cf790dde3b8206dc5b501b506160df8a0682eb006c0ba4153a02a02ba07ac0290bad038e0838d8881a3082c3be40c7841a0fe204fc03b0bfd0276107868f0109025e01d829d08d20322037c0ab0d5901a606881d0806726241d0400b81f611340424005800a1c4438a8904800b00cc005817f0b0a01a40028715140e2a742c0806f14d24cb425f8b59030a231a037ca070a6205fc2c28fc90af6049c46391b30a6610745ac400580660014037406980660014034806f8e2a2492034c0330e2a281c0378069026d01be019800b02fe12fc89088c680d3167438885850e2a00cc09a8a07001605fc2bd88c70a6601a487b8355164d01a60d185810e9a0702019c00b02fe1c44019806f00d20ed448281bf06f60b3c8fa8db080d301a4005817f00de008c29880330e220ed4482886303e212fc2598223143a035c35082cf1b7a1b0493187c506aa0a1c6dd89ef1b260af444040698046001447c4033800a02f445a400b8e2a002c011800500663c7c47c40338e2a2304005c005130a3c7c4924005818e1c548b6800b130a002c00284b7097a031c38a916d16b212dc078806b1a66318424a874f16c9002e063916d000a002c25b80f1115a00cc40d88c080671d3c98e400b818e0014872850903be159c25e8d77096e320438a916d0b0a1c0403480310a9211ac1f8812d0139001607a80e3013e002c00280c70e2a45b407884bd052e205404b801102a60c1c01981d903c603dc6aa8cf5061e0c246de81b11b5d078e1838d6319f20c3c1848de10362372a0ecc3070e5220ac66f81b19cce31bc25d4153818e1c548b6800b013e03c425e8005102a025c029874f013a093c07180f5052e165c0d881d919822ebc1568cdd0c7a054a0ecc0f7055636020d8c0530a9211442cb8ccd1aaa30546dc8d710bbe085c3b48723058a19346dd862b02a716ac3ae87fc813b03c404e40f581c615240058005018e1c548b680f1097a02bc07a821d013b027411d86a7190503d60718549000a031c8b684bd078a06c40a986a701ea320a0a9c0e30a92031c8b683c5013e02dc078866102a6) (ReplayFast.packedGroup 6 0xaf4125829284eb001401a8b72849701b417e412d8072053c002883d025a1c7c25983dc825b00e40948005025a092c15e8e6d0526186c13a8b830966043c1d883951a7909d625882c0849700ec91592011c4a043c061412d82520014096824b0a7248ac88a80911c4a4bfa125c129029e12c4342883d0ce2001415e8e6d05822b5c3a34129800a0b9c17b844b025200e417382f70892159c2b28005049639b415e85eb0962082425986bf0c5209d47b38085036a0ec41ca8abf05190bde2588cec85cf0a2400281a580760692144c0390966041c14442798072167409a424b896200141fd92010cf21204243844b007608ee08380c2829f19fc0a741bd893609e20dac039071a0e2c17b83b283431bf413b829283370bcc3b8414f8962053c91582bd0bb60b020a7c4b1000a00c433b814f0336479c6af82e710e5066e25881cf029f041408788ae823b03242828bf0823300e45b040518072046200ec039003a197c1da401d80a215742b18559000a0f64057801d07f200e411d401d87b201841ec805107260e7c2ac8569007a0d7c057811d003a198c20d411d836607a433340618b8202ba00ec03907b20144230839303420e7c2ac8569007a0d7c0528005003a04740a786490229007634280af0aba158c00e81b5032e0e0c0a781df022a01840cd860b037a49e4125401d815e15742b185590039068601c80510ace0e4c1ec80af0aba158c2ac800507d210040f481a107020d741d741a180720f6456c839307d20014028840103d206841ae81bf030a25e42a34401807202bc2ae85630ab207ec1fcc1b300390fa61ec841a87270144052839287b300e42c4865300a2118401e85690ace00141ec83e90d12113c1b1834c87d300e400286850e2e1c6c2798a4a87b30294402439f88d2079211dc1fb083502d6105927d03e62cba028c39f08d202d41ec80510ada02ba028c03908d20e7c05a83d9000a014438b86f304760f761d883950a9d0f6e01c87070e2d0eb60b583a0873f0f6c40f803907b6162432983d908d2001438b86f306aa0eb42a78b3b16920e7c59343db88d200f42d043d988d20f641d4809f899a027c39d43d9807211a422e84670ad615443298c4c861f34ec680830f19d50f5601c8779140d0f2601c9044878f023c15e43c585820efe21a82bc8773024c15e412f9d8204bc7da86d8872f034c7e890bc809b00e402643438d020b0215ec8ad05790cce01c83ac866304bc2c08816857b00e45ac42018072080213cc12f04f10a4e01c829300462a72149c0390ece26e2146cdb5190610446d9428780723022141c03906622412109c0390426127448e426d80722d04528802d1649099e0118005142508ce11986dc84b7082410681e684ab21d422740158d9a0052123c465015d079e32f829303cd08c6797827b06cd08a62d985bf04cd079e25680ae827f1b840a7408d8e2a046202cc53724a500a602c80290072249402c80291169016602c8de70cfa023207ac03b017e178c057408d811a36e46ee80f719b603e464b800523cd02366dc8ddd01f2325c69b80390052193a02cc0591b7101c601e85cc80b3016409f82b11ba220c469b405999b60acc6dc40578c2a0a5a022c5e7013900a634f802900e208c46088254805301146eb880b192e01c402c8cdb00521a0c6f1867d050636e2014c80b00e201646dc8ddd19b6017c0228c97046200a402b81e70cf2379c3f6846f01ea02320f3cc971bae37742088de3086a098c0f3402980521a92022c22900e208c4022869f04a9011640582291b7201c401480f1008a016402f805d19b60efc64b8de31b72098c61d8ddd048e359c05783970685091e73690b5066636aa07ac25d1ace1a7414b82bf1b4101c66c28071192e0a346dc407180e2095c6dc40718052091c038840901ea375c12d8de3082e1a7c6ee425b805217a207ac0f101ea10446f186831bb9091e0138d671ece36841508db880e3012411880f100e21cac3c782471bc603d430e825b1bae359c2ea8e75064637a2123c2bd1b7108c66dc82311bc609b41dc4231901618641238cdb046202bc0538db90052325c1e283970b82131c6f385fd1bae428c2da8286878b091c66d80470462359c6dc824f01e20d0c6ee83bf856619f46f3428d8556336c0858d36846336e411882971b42099414642318462202c64b423184620f146eb4231846200a473684c7077d0f161188de31b720f140848cdb0cfa0a0a1e2c231077f36e434285c11b420a941238cda846308c46dc43b99b0a0af633c82ad1bcd0a361508d84850717f46f34229845236e2014c4c1005202f46dc80af072e08a633c8229048f041c69b42298506379a046ca95004626fa014c0bd00a213046ee800501e2202c64b808d051a16246eb80290822185437682291bc616cc2e8825b1b0a0d5c123408d80a200141148363011a02f2118c67904d2379c09fc2ad1b0902360bf845101e2194c046828d1bae325c12788a1027d08a601c882283cf26ec0118a9283a3197c254803b019202940f387d30aa21c7c43a82090cb2027c31391790122131c634858f0caa0ff40b5413f857a194c6ea87d31bc600ec114824f1b6e07446ed8231027e041c0878cd90582325401483d90f462352118c7d3057a378c6db8291103e367a0e8c2bd0fa6378c6db82911b3e207c15e81131a69)) (q (ReplayFast.packedGroup 6 0x15c33c86fe84bb42d474d87f70741095e1498105021e0afc5ca810704ae094c37386790c1614644458029022630041a3825d18b20abc647425d84ba358c65f8beb1ad2108c2508d60857f04140838293021e095c12986e70cf2182c28c80290226306460a8db5190633346dd84a11b6624dc211842b0bb9095e43a867f0dcd04161498d1d020a21d433f82ba820b3474149825718c2044408286851a6a09645cb8d0c820b095c63082930cf234e40828057183a28a2082c10519620afc68b42579a3a0a4c031826304ae34d4686860b0d0639dc08a41bd82de06f2111c223015d0b9608288490062166c059820706c21ffc3fe42c1882a36ca147cb93051e1c246fe42bb96323402144c67f0685093664c8dd9082a379210fcc731afe10546c141c9898e0af20dec84908f106ee640830a835306d410e8368834b3b9479b418787f60af202cc4cd006201640bc4183803a15220c0c5390579053e6e483750c9505361cf80231351051e6cd8d9d0822103c63f8d9f0c2e19fc057412982c6123c2bb87dc824b43dc3ac89e480bb08340028705020a043c02e807d024a081a02ec4c9021e01742888685020a00c4053820d023a0dfc424828b010e4842092c8490239023650b8023075d017610680a7006204140878e1f06fe0472025c05d00960a24046404b80960af4078805d0962001429c83fb13ce0aea025c40901e20174025814f000a04940e78b83011302243924125881203c487340e386e2054a02ec129057a038c0d28181000a017428e853b118e053404684b305e60bf42038d3f026d0176092805d0806142c28a8517034a060402585970b3a1c4433c81a1237e2cbc1aa813480bb053c02581250962069434d8183017212cc0a386710e7e1c4413f866f01c608342cb8679034201740c386c10bf20c9a0c3c35505d60cdc2af8c5b069e02d202ec29903760934241805d0abe316c1b5851a8307012c0928671034a00140c181870cf206841268355153d051e09480e3000a4312094c0e3096200141fd8539095600f4904412581c6069410684b1025204940d4821f028e0af440083fb0a723b6c7ca920106a64c8c1ce82fa828f06940d480e3096206040948125043e231c0468005028d06a60d28129024a060c04680e30302083425880050aaa12042428eb30a0a100c05582bd0b5205340a4c30d217e0524010414d918e051e17982fd037a101a094c1470b5204a20a3c4b3023a1c4425881a5028e190c05c92690966038c0c0820d03ea041c46388730392316c1c8847f05e60bf41988136828f12042428505020e16ba071c4b1000a320429980e309563b6c33c8f95020e167a071c4b10b061c442998c81034a060410680050b3a3f6c42080e3029a19e44398147026905362588005034a029c4208df70e220604106804b029e167434281a1035241dc0a681348353029c70f8005096232044208df7035212cc07186bf0a66160c7ed80c90aca11ec1608c7905ca1acc35d817285cb14cc2c18fdb1d1a115c08d8299069e3942160c47b0aca029c70f8005108237dc0d484b30a66160c7ed820d07de40fc2db824b086e115a125c533099a165c1ad805d1ca20d1491d41a58096053c057412d8c36092a025c0050096160c85a8555025a418c8f384aa825b04b40d282898966043c08e41a5800a04b41388b82825b04b425981a5020e04720d2c12d0962012c2d48114825b001401d80c3014612c4025808d0b52314a025c005009604b40d2421f83da4ba2096c289009504a6259811d809a04da025c04b039e012c09484b1000a00ec08e922b02590476087811d0b5d04b673682c10579012e096804b18a23de40da812d009606cc2598129029e12c434286710cde082400285970442087c172844b018500e601c8772846300e4118439580720e520e4c03903910c7e01c831e869b00e41a642e180720b8215bc039056d069e01c81a6892f00e45fe41ad807206b2116c0390459032e01c80ca836300e40d844878072149200dc039003511fe01c8904826b00e409a41ef807207ba23ec03909b511be01c890688cf00e45e241858072061222fc0390e41115601c8696826f00e409b444d807223fa224c03914d110de01c8c04884f00e4213441d807213e20f5c03903d5103601c8b12880f00e44654405807228e2200c03926090fe601c885a87d300e45b443dd807219421b3c03906cd07f601c81fc83f700e40fd41f7807207da1b4c03906d10ed601c8b26876700e458f43b1807227fa1d7c03916c90e7e01c8a60872700e4590438d80722d8a1c0c03916cd0dbe01c898286db00e44b742fd8072261217bc03914050bce01c8a0685e300e41b742e780722bd2165c039117509e601c83b084eb00e45244227807225520dac03906d9066e01c8b6c80ef00e45a4404b8252053c25886850cde04b410480770442087c025848305e20b2a025c12d0252053c25886850ce2082403b804b044203ec0da4077807204a40a784b10d0a19c4337812d0412001403b83fb0a72418c21890b50bee39d404282ef05e60ecc62d40778252053c2588685025a09d438882bd000a01dc14982e7033506d62b386890369066e01c803b0ce219bc104868904f2089c07d80851736066c2b392ae85cf00e4388802304ce24149668a1c84eb0af4094827505ce186c14942e7811a) (ReplayFast.packedGroup 6 0x2bc1068206803300dc00c8179036a1b4c0b5410581221c9203cc0310951016601884a900b101861bc8f7280b339b485a85f7041200dc0188059012201f4117889d040d016673680370bee31a485a805900c21c1c5df8535021901867368059216a14d401b85f718d21c1c5e6810c80b339b421280370bee31a48f690b504123dd4018870f1ee6156c0b580610a6a36ac02c811b043a4712030c60d0d0900c601880a7004e018438e4031804e01e40188061015e1c7c40283d9088e214c1388a2a80f3197c030871e808310d415e8079020a01046444105881e105c6434079886a01e415e40f383a6041203ccdc7191610446e2406180c2043c013406180f2113c03c80611ece106a030c4c1022e01e403080f30c860f642354117889e01e632f81170062032414d807901e60a3a08bc1170bb619fc34083c4822f045c0e8916e822f029c0c4410583aa075c07340f987d2008c8c640f58b7e13440e540f38e1a1634079802701ea3d9c087844e81eb163438f40f38e1a0182063c1f500a1031605e80c51a920a5c6b782a51986041c68740c598ea084418d81a10526189c31282bd2146362c20886831b1902961ff8131241a0da204dccff18ba03cc65440878a7a0af203cc27110e901c6135897080df2684011827480d70424011893280a7014c33c8061017a014c7ba806b23ce044405780a70fae0794226806f22ce021c13782bd109211f42378225093232dc1558d1080df01ac088844d00c202f40298f750c3202bc05387d703ca2a8403786990bce01c403e8ee907421c1c279853f03b20b945e98bdf17b2114c23e4071889a02f48f38111015e029c3eb80b903ca081c04d88491c4e11f4237814d0a52058c96c87de80df02f48f387d7017211341d08e3305da04da029c061017a479c08880af014e1f5c05c81e50d0a014c1b0837f1619014e088806b089a1a1403080bd23ce02bc05387d700de341465b8d411a460aac12f8d110526014c1aa903080df11bc03080bd08fa083c05780a703ca126424782bd029a1afc83183a10aaa0d94034406b80c202f405780a703ca04fc047806f00d6428c2da815280df02bc0538061017a1f5c8f3811103ca04e40a184d305b202e403c81bd02da023c09f8aa121620ca40ce8751087901ae03080bd23ce02bc05387d70222079409c91f9027e10f405e91e7015e029c3eb81e5017201e40de82d90786023c15e80af014e0b6414981110fae013423e846f0932089468882511a09018605780610c6e029c1f5871c80c3018c0134049862e0efa023c5290a462862020cdc3082a371a014cd1d18c2098c69a4027804e00a401e84690bb617bc1f984cd0a6a1aa406480a50152010428783fd04ba195473182a68083009c01484690e3e176c1f9853510960412015c38d00462852014c029004e0a2415e84c7005500a60138029005719fc1e240298082009e0158047004e00a410c824d01ea0af2023c07100c2118438f402b80c20b440284029804e00ec030881f0b9a1d1a013c06100a20b4405780270b8236ec0388061018a36cc6aa80a70c6e31341d480290e3e116c372846300de33d46668047009209342e186e70056174a024c68300e1009e0388061015e03146d98d55014e18dc028802904a603d415e806b049a1054209840b0e3e1b94149846319ea0e9c02480f9004e0e6c2e286870d1e1d841428daf0eea0dc4174404986ee4704100841a804f35c405785e7018e36ec30180290c5a33d46d983cb1aaa177c1018c13182e03e4361839b004e0c641b183550ec2008c6d785b106da1b3c196918a804f33d40248d55004e02bc014839b0ec21d943b58739028221a409d920b1b5e045c2f3868f018e36ec301823d05860cac3fa8ad881f3179c6aa83070612446c6d740f580e2018425c871e80e30184028881500e21c7c2e680f509461972038c06100a2205405182bd00e219a420f407180c201c40288815014603e4334863680e3014440a8071051904260d6822680c3018400e810522f20422030c223028e018434286270209018603081470446095c2c4862704d3099404b4257878a45e430a42238982131c0a3c109007a39b41114109857a0414014810909820f141468679052a095c0148295057a0afc2088ddf083e09a41568d8082130af4082802902121a0c33c828d052a0a440a3827d05720afe6ec8d6104d20ab46bf42b988223d9c20f427d852a095e635826904ae041c6304109878a0424089867d04f90abe30f82bc854f160c1d0425d8aae18cc0b5873c843f12e415e4097812e087c26384c1020a09dc736811304b9087e10f81a084bb0af46308d35082a34c210fc09704ba118425c82bd043e093664182c11b6d087e12e809708c212e415e821f0cfa0ab4126425d812e19f491b825d1ae2361c1538d6c84bb0abc15082ad1b45025e12e8096855f364c15c8dba84bb0f1412e801d0179097608282771ece1d1c0828277020e3d9c68e8d0d0542345a04bc3c500a2205401e80a30342082404b8e6d216a475429a84af00c9025e1e288150146025c0148451003a0a5c12e82af1b6e35c46da862f1b250abe07c8d810542367212ecc8318e60a8463f41c38646070a12bcc7319320b1462c425584aa45ba082c257007604140878113261a0abc1e285891cea02f4190825d1cd90abe12b8105020e))) (q (q (ReplayFast.packedGroup 6 0x14201bc023000a0462017c053000a00bc02c803708da0174220840080b304dc017803708da014c02e80eb05320144002802300b20e9477c875b0f7604640698491217a3384030c4c30579017629d859d099207d438885af0aae15641028003023a07d429d816f110e05d476a85e1027e0522029c053004601640cd8067006d016601183b4807f15040cd4037806e0af401f808d005e008c02981a3076a2e2443b829280a7012409b4037806e00fe025808c806f0124011819b076a04dc2938f3a805f014c0258005005e00dc0288059000e008c1da82fd023208b404680d3087e0174149871108fe00fc09a405d81fa1cb43978fbb1e3211cc2768f08807f008c00281190096023421f857f045a01743228459007e1eba02ec21d000a008c27091210dd500de011871105fa00dc23f405980a600bc011803108fe073c01b82fc80a700bc024c02307a900fe3ea8f19007e407498984dc806f4bbc890812a805f008c0178049026e113402880cf006e0db42f68454806f113402880cf004605a480893310eb20dbc78c8037230e0af2024c711005f00bc0fb805100460124002804b01d6109c14c8cb300a601bc1d98e950725012601781f700a2008c02480cf00b20db42f6826c80b300bc024847f202211d43ab404980a211fc011806f08de089c8c191e50d3207ac15e8d290a6a0f4423e402f88fe1604011802f089a04240b3806f08de14ac0b280a100061b342719183024e1f6c3ef86990efe1f5478c910320c21864031802708be0b8c7c7833504660a4a017c1370046068c017829310ee0ed2017c04d000a167423f802300b20af429683e9040a000c01786190c4a012440486d70d321a847cb812a8093008c0769011076900be02c8299099201740878027005e0014862820b0096132405c85db2146203405986350d0a16dc577824a805f008c017804880bb0184013810b00ba0ad2030c10f0db9016631380910196009c21d86dd06d1014e1d28136807f05fc01190ab118d00de011853109ba42ac89a812707021fdc1734025804616740128357005f0e941da402580060e8401282f3005e00c43f58e3b0fbe1bac3ea858b04361a6482083b4805f071c0d3831f056e1fac3ed80ed20460ed2012c003004a0bcc71d86ea804b0e8401884a90b1600bc01286f31086086c0ff817306ba1b42012c3a1005e14dc2c580310952000c1e7803f006e1a645be84e70e1e00940b585f71a32452a01fc8131e0a1fac179403785e6071c3f587db01da42241ca90ec803300c40b5805280031c44018800103520cac85a80430bee31a40e18e7504ca093c5318e6d0a6a102400c80370b36143c0fd843917862f745c887f1095219f43b68be117c61e3c2e94037806200040d490b5008617dc63481c31cea09945318e6d0a6a027c104801900c205ac01f80370106226c6ac403780320824021809f216a39b42fb8c690002070c531803103521c44030816b00b23dcc18986af017614d41e9803707f610846fe807b00421134032846f00d611f40a6852b0ae204a2032c1af1c7a1a1201bc535006e10e2030d0b5008617dc63480591ee639b429a809f04124b4c0f980430bee31a404f87071bf9016685a80430bee31a40e180011cda14d404f8209006238fc7488eb100c24b4c0b582f900a702ec387403f8a2637f40f94037898e0432000c019008617dc04f90b51cda31a401b80530002028c11d400180620a5c0c68f2f091209947b985b9007e0d74127817f081208246ac8059002e01941898d5f01e23fb40898e6b0a1e1a1471e81970532103462a80010e561e3c20c8073199203143b182a1060901ce6d382a11b19019629a8e8f0226030a02cc0310042081c53980a908ce1c1c73140538032010c85a8e6d0bee31a401b85351ee608240cf8707071100fe3858f72806f064c85a81451e5e010c2fb8c69091239b429a8209003200dc007803f04ca029444d8064806f42d410480190062052c059859f0e02014200cc0370032014c2fb90b51cda31a479780930911014e00c8f75006e014c71f85f3207e31a473d8429085a1094383808f1e5e0f3c049829300a21334040871103320e241fc8231045241cc0018895189206f485991a904260ce408b81bf17cd014e00c80531e5e282402c85530ac21c3a02cc019031e006401b80531e5e0fb473d85b70b662a8413083570da9014e01884a90032014c02c808f2325016600c905d0b1629da029c031016600640188053011228aa029c019032a00c401b80170032139c73d85b70006287c181830106721bcc0394019806e00c402c80790032014c73d83ed0b6e17cc04a8155015e15cc0ef4095a3260244178405380a60064178405380f2016401b803100a61c9203dc10d1abe1c1c8e240538b16006403c8059006e02441f7903f0b6e388c08780032296078c187401980f2016401b803100320fbc81f905d0b7607fc379809521ce02bc03d80a706b6014a04ac03707de16d43c1828b015d0066550807900b200dc018842d084a00642a9858b0b0e31a435b8105036a045c1948adf00a6025200cc07900b200dc0188019020a06d200cc03700b201e42168425003239ec35b870f0ac22a841aa81170652046c56f90188237043c7298052822f0cfc19e401980f213cc44e8d57099a10b45508059006e00c4082801900fa) (ReplayFast.packedGroup 6 0x7c0154009800e006c004858d004a00140778461005200348e08120801b00a40048025006202fc0918683006e1c1c23084a701de087c002800d079e017c7588105260e03c4562827707ba00e202fc00709be135401880b7017e1634002824f08a20d7c0a5807f04ee0c440a0814f0486017c93c809b0792101428d813d030a310a014c009004a00dc00280ef043e1a64014835d025b001c00d81550241048e003801b246a055a090c1052351047e16b814c8077021c29b80a0806f001c00d8f8d0ab615840518e3303560034004858d004a287c0db846105e900960068031052d0036012800703ce00ec006821f091600c494680bd00360a4c00280070c3636dc16f82f7063a20ea012c1e70d060092014c007231a0b74510402584ca09c404b400d801a14dc29981e701de1a0c0828029004a0a4a006c00d08c22df2006c58d1fb6079c01292508013087c01b80090246399c1c181e70ad2003433e8c7d08c2047a01bc009006e1bcc37880ae806f001c0048699000a16340518031079e03bc25386830242134c266925917ea31f401b837d077604b4149861b0472307c16f83b0825b001c1ae823f04ee04140d88185179d04860778005158a166c0838bcc823f1a3c2c680a300620f3c35a84e51fb63a7408f873702a202c413d81732495003600485010a061c1c00681231589003600487070a061404562800923d2399c347800d0d861c1c0518031079e0e0c0f380bf0776494411f8a630cfa476c9258312801b002438385030a0217d40f38ac502460e0c73340098b1a028c1e780a503563e3418182ff0de20024006821f025a006428286830cfa42741178152801b087c2c683cf014a06ac1818121001200447c6855b05fe2fd40028031025a006400686d30c26146c05e860f028a08bc14b835d069a056a0a6c00705e505160d080f106ba0262096c009002e00443418031028a088414980bd013204b20a2cf8d0de206ac14581e680d701ac0a24149810203220a3c15f02110516037802082871554853411182e204420a0c193020904fe24f802a8277017404a413981aa014209ac0650ffa0252064c057052501c60f283ad24960edc34580a50741015e064805700e219e40ad405780ae0324514405780e2093c02b40c980e2032409c8683026904e62e38070826b314c028412f8cfe106a064c24f183a01c668e82bb0053093c43a80c9026a04e4014829700e204ba064c1351a3a093c16d82550e32029c342803b01de032209ac1351a3904e618a8d1d049e0cec09acd0d04b234d2098c007030904be1b9812b870a0122085c065021504a610f868503060efa08ec4991dd63fe415982c703490426221810880a7060402940eda3e60d5407682930f2244da03ac6a109961b3480e906910ba2024031903907a601d41fa8090823743dc1ac40858ffa146c04c8084822f03ec1df4115893234ca059c0b32345044e2f980a08223019428d410f81ea0142029c0530b5d04363ed87df0efe1f5446d904b2205042e04a9207012104260c3848281e303c4365409981e20262074c0f101d1041e07881fc820b03c410040fd81e207da028c11500a103ee0e480508103020402840f5878e014205ec0bd00a103be260805081d712d402840df820e014206ec4c900a1036e088805081b307c402840d781ba014206ac0df00a1033e06b8050817302e402840cb821e0142062c1e900a1030e06c80508177096c07a40b3835e07ba058c22921b102be34682368153172406d40a580620d2201cc039092d028e01884ac8133102404c40a188120fc204ac4390579024e21882bc812310cc15e408f88520af2045c3df057902261f182bc810b109415e40838c4e0af2040c091057901f61f282bc80f70f8415e40798c460af203bc42f057901ce21682bc80df020415e406b81160af2033c535057901961ff82bc80bb0ff415e405b879e021202cc8c105f9013646283b48093248403b403f853e0b2a01bc0310db500be12d832e804b09c4011c26504e6025a005c5650ace02c41c54007801604dc003802318c6066a003c04b000e0232005c007011a012c02440078016008c1ea8007072200fa003c02500a2034c005846d005e013400381fd196600dc65782d505460aa41498cad195609048aa4007809a009402880d3001600bc0038f7905c23352026c00b0046009423683d501d500fe01280510016008c01f8448806f034c65d8cb3056232ba012c00b00460f540cd81370a52035422692330fb603b401281cc801700dc388859d005e008c102800300160af40268051072e0d5c17e404d806e002c15e871108fe00bc264804d019a035409b92ef00ce14ec246812a809b00dc388847f00463fe43db87bd1c721d7c45886eb25de3ccc09b905905f9002e01b871108fe16741028003087e15fc2cb859308da00bc011853909860164165805d026e068c4a3804d05fa16a44c387570eb203b40978c0d0faa1bac2669319236a4c5403b82eb05de019400586c709ea25d43d280ef0dc609fc3b8400b821601ac02d83fd01de065c005406b8a622c1c21c406782f607c43fc406580ca05f40bb820680cb0bbc17584cd25a603ec0b987711dea01f493a834f1ab1017601182cb005e39a497780770dd606443a182fc80b300dc261845108da014406984910882335a029c2bd098a)) (q (ReplayFast.packedGroup 6 0x3b5c09b4005800a0e84018800f014602dc00480bf060e163400e8005000e0b54149821d03ce01a435c86b1002600d4342807f005e01cc6e485fb04ee0d8c1928895001a041407b801f197232a410a8ca4800f00c400780a3000a002405f858d000e00ac10e846b261a050a003c0290062003c0518005016e163412d8009003a01a433c86990d721c1c164802101c60d94157801f006e01ac0034021800a0074018800f0146002405f8029016e163403480350526017400981e70b7a11140108859020200e403b83571802011c64240358026002435c80a30b1a096c007862101060d94050907880530014018800f014602dc00483070b1a096c00e86850052093c10e820f00d201fc35c801306ca00bc2fd8363064a00340828ce9003e349410a8cfe8053001400e8031001e028c149805d0d0a096c004835723f600a4020803b0df900a602e8357006a06640ca818f079202cc068400f803a003c149821f00da0b5434180290c36322a014c00f005206640644029801e017c00e400f800a0e84007811f0039003e388800f0012119405b821d08c601a435c86990916007410f8355000f001c07c801b25321f7c3f387d50e6a1b5c8068103082a1c9c014400b8016012203fc371042d01ee056804880f345f4024407382e60122038c37109e100e61b88038806700cc024402f805e0122037cd77009101ae833804880cf3de402440638dea012202dc2eb0091011e1b88332808b0eac0244035850e015a009c6b70011003e013805b006a082400e82d1000a018c2458047020e04140b780130cca003c0738391094e333408180450e621e5c1de405b8cb6091a023c01d0026029c232844e803b03bc00e40439dea0122010c2810091007605e801d0196009a00ec01d017a00840288617025d008605e8665004d007605e801d004e032c021829300420b3402040438a5e0202011c08701ea0242010c0cb0191006680d802080233b8402440018bee010c011806b0002018401140018022011c03380230002472c00b804300b600145d6400180ce008c0dd801100b603f42d485f7008600642cb8047000239d404f8209107e49ac868806b0116012c041813501e6354a035c0050d55019e070802280b7011c01181bb1cea17dc02180cb017a1aac04182688047011c00083a08023011c00885f700861aac0238e750772008a000c00900010156025805504ce12440464055823212441d7404f8ede01640468f9102c2235a023c047216a010c10e930d0bee4a3c74d80010741011e002802b80560d3410e80c880770874015805d052500ae1048047005601bc03b80f5011e001410e829d077617dc021803b1542027c0b680850d0a18342fb8209075a0e847c6835724f100ae03385f7008602847c28699043a001402380bd052617dc021861b0a5a00ec550809f01321ff402780550d8e1b5c40888131caa3c147d59299048a00aa023c0050bee010c01d821d00f2011c10e80430bee00ec550809f0412087c02d8679012a145c03280bd0ff601cc079810680b7011c10e80430456019c55085f7013e082409482af052e0d7c0388422808f010c2fb803b0412016c050804702520abc1d640478086087c14b85f70076011c10486790c7201ac09d80af014a0eda02dc21d00b501ae2b4804300ce17dc01d80471542027c104863907ae49b437c88e31f0a1a4405081110775019e2c2858d0741011e03386e1043a011c05b85f7008600ec104802102e201cc035807980b60282039d28f033d011e00280bd008e2a8404f810703661fea033c0bd043a017e149800500bb041402b405ba61a4a3c78740478de60e8a003c007008d011600384868073001c20e4029800e27a2012c0071439006e0038a208033060429980a0802300141d080098012004485c858d014600c405b8019055e01743428611003611ac04587c700d239d401282710129009603980968037004400490b90032017415780a3028611743e38067012500660048011014600c405f80bd0b6600142c683cf003e00643e381f907b60034058835f0a6e006c342862106cd006e306860f0052146a00cc005006202f400f80bf016e00442d9800901460f3c0d58f8d079a028400c8e750c421a14306801b046a00ec006401b800e107488584f704f2338200ccf8d0ab615840d58031016e004400480a303ce387c34286210c12181c178818b1e9d0046004858d01460f3c00880a503563e3400c86f1079a17dc0a94011800e00440028009014600c405e801b0d0a00942da8445041e19bc0fc801f005202a401b8d97083a373c43c81dd102900de0838d328053001c2cd910b09ee2eda012c0a30012006c3428031017e00441e7831302263fac339401f892a04fa00dc0050022001c01880bd0c321a6427788131e0a4a645104011800a028c01883cf002201e404181f900360114189805b04921a2c14b80bd016e02fc096808707ce0324083859b016a0d441b340118012028c01883cf0d0a006c18986730b323fac2218109011201ec04e805b016e02ec0e28025017a007c0084025a066051a008c1b90022039200fc0a30012006c342801f0ce5006e004858d0146006c8d5401f801200c405f83cf0d8a04240cb87cf009e025a00dc08b20f100360828d328013002414980370d32001410f80ef094e186c27782391026) (q (ReplayFast.packedGroup 5 0xe002800100960234069805504ce0b5c00190bd0f7a1cd407f4003800a0004025808d01a61c4402a82d700c2060469981ed0b520164001811b009a335c8f3802703da076c0ea800900e2373a004c005099a06042cb800b0ad6018c00480e9002e02ac02191c51d2201ea004c4cd12ea0194369809100fa00ca001c005000201540308d3303da01640c0804b011a164c133871108fe15f416b80250d42456c007903b1f02000c0228067024e016c095813300f20f0408580c0800f000416b80050002101c7d493088003001c00d800500120534000871108fe00b409b80cf007e0374640802500960234203859723ce12340138053030202e42a9855906c207840648083012e0d0461b4009800a001c000840700360374388804b190211fc0468025091a032400080fb01020142003c005080e000400480eb000e014402b8d33052612640404007801203ac0038571029a000406681bf007e04dc6998499001a11dc02c400d800a035c061818701ea021c0118095007a00641a54007800200240758115000e00040a44009811a05340098571091e00040068015019a002407d81590fba1eb471687df1e32016400e801100de01340ae8eaf082a4a4200ec14d0072124a00ac48f0002005400f400d891e15c400680cd002a03ec2d28015091e15c43ed87dd1f761eb459a8e2d07ea0f4c011400d891e10fc2b880010042056400a83f70fb61f747dd87ad08e2007471683d301b61a0c006401d8a4e0072010c00101f6043a00fc0fb1a6500760ac87df0f4e1f743d687db1f7612642b8843f002a3ca422c80cd0cda19140288fcd0d0900561c38ff88013123c6994007800203ac09c4001829a001400080c5001214a420381370ae224542d1804d0fce1e6c89b835d052500060028407001200040ac87db1f76001c08e8058800f002400081590fce1e6c003804d07323e9404680090b3a05643ef8f190faa1f6c3bf849903f6164407580d500b21ed446d82ab1769001e0008007001216740fd852900ce033406a8005011a223c2034001800e00242ce81fb0002037c0334001800a00242948407009a01642b880150732168c16782d30526020408680830002045a009c005026e070420340098036031c06c81370096016404680090a66160c00981250099004e00d814d018e0364388804b08fe04c41bd804f06aa0a4a004c14d0036031c02c80dd01b204dc0b0804b011a1c4423f85950012009400180ed001f0014203804d01f221540c08074800f00140038039029a006c29484070ae24122003c14d01b2031c003400d85660932004c00508fe234c14186eb05fa0e3c224400780b2) (ReplayFast.packedGroup 1 0x14d000e006c002804b00020b5c388805508fe02340698003026e442c01685ad19a1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30521 : (runProg 6 (evenMask 217) (s30521,get4 s30521 0) p30521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h60 h63 h64 h70 h78 h87 h88 h92 h94 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s30521 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z829 u78 78),(R Z5151 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u107 Z1827 107),(R (R Z6368 u30 30) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2587 49)⟩,⟨⟨Z176,(R (R Z4366 u63 63) u127 127),Z176,Z176⟩,⟨Z1077,Z5347,Z1077,Z1077⟩,⟨Z2043,Z6810,Z2043,Z2043⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨(R Z378 u16 16),Z4782,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1304,(R (R Z5631 u63 63) u127 127),Z1304,Z1304⟩,⟨(R u107 Z2226 107),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5012,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1507,(R (R Z5837 u63 63) u127 127),Z1507,Z1507⟩,⟨(R u45 Z2339 45),(R (R Z7533 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z922,(R (R (R Z5186 u63 63) u78 78) u127 127),Z922,Z922⟩,⟨Z1864,(R Z6476 u88 88),Z1864,Z1864⟩,(R u120 Z2661 120)⟩,⟨⟨Z194,Z4508,Z194,Z194⟩,⟨(R u23 Z1149 23),Z5383,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R Z2072 u56 56),Z6861,(R Z2072 u56 56),(R Z2072 u56 56)⟩,(R u60 Z2958 60)⟩,⟨⟨(R u65 Z446 65),Z4859,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1347 92),Z5665,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2244 43),(R (R Z7336 u16 16) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3327⟩,⟨⟨Z618,(R Z5061 u78 78),Z618,Z618⟩,⟨Z1584,Z6004,Z1584,Z1584⟩,⟨(R Z2457 u16 16),(R (R Z7601 u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4100,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z971,Z5241,Z971,Z971⟩,⟨(R u45 Z1898 45),(R (R Z6596 u30 30) u94 94),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u113 Z2726 113)⟩,⟨⟨(R (R u70 Z294 70) u78 78),(R (R Z4620 u63 63) u127 127),(R (R u70 Z294 70) u78 78),(R (R u70 Z294 70) u78 78)⟩,⟨(R u23 Z1165 23),Z5456,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u120 Z2091 120),(R (R Z7086 u30 30) u94 94),(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R Z2995 u124 124)⟩,⟨⟨Z485,(R Z4912 u78 78),Z485,Z485⟩,⟨(R u92 Z1391 92),Z5700,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2299 45),(R Z7383 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3434⟩,⟨⟨(R (R (R Z695 u6 6) u16 16) u30 30),(R Z5083 u78 78),(R (R (R Z695 u6 6) u16 16) u30 30),(R (R (R Z695 u6 6) u16 16) u30 30)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z6236 u16 16),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2513 113),(R Z7665 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3707⟩⟩,⟨⟨⟨Z139,(R (R (R Z4185 u63 63) u78 78) u127 127),Z139,Z139⟩,⟨Z1005,Z5270,Z1005,Z1005⟩,⟨(R u70 Z1982 70),(R (R (R Z6770 u16 16) u30 30) u94 94),(R u70 Z1982 70),(R u70 Z1982 70)⟩,(R u120 Z2775 120)⟩,⟨⟨Z341,(R (R Z4732 u63 63) u127 127),Z341,Z341⟩,⟨(R Z1227 u56 56),(R (R Z5597 u63 63) u127 127),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2201,Z7146,Z2201,Z2201⟩,(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩,⟨⟨(R u43 Z519 43),(R (R Z4951 u63 63) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1451 92),(R (R Z5767 u63 63) u127 127),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u109 Z2323 109),(R (R Z7454 u30 30) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3488⟩,⟨⟨Z773,(R Z5127 u78 78),Z773,Z773⟩,⟨Z1769,(R Z6280 u16 16),Z1769,Z1769⟩,⟨(R u49 Z2531 49),(R (R Z7785 u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5160 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,Z6392,Z1837,Z1837⟩,(R u113 Z2604 113)⟩,⟨⟨Z181,Z4423,Z181,Z181⟩,⟨Z1093,Z5361,Z1093,Z1093⟩,⟨Z2048,(R Z6823 u88 88),Z2048,Z2048⟩,(R u49 Z2902 49)⟩,⟨⟨(R u70 Z383 70),(R (R Z4798 u63 63) u127 127),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1315,Z5641,Z1315,Z1315⟩,⟨(R u107 Z2230 107),(R Z7307 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u128 Z3186 128)⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5024,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1515 u94 94),Z5855,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2360 109),(R (R Z7537 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3976,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z930,Z5200,Z930,Z930⟩,⟨Z1876,(R (R Z6498 u30 30) u94 94),Z1876,Z1876⟩,(R Z2678 u124 124)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4526,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u23 Z1153 23),(R (R Z5396 u63 63) u127 127),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2079,(R Z7053 u16 16),Z2079,Z2079⟩,(R u60 Z2962 60)⟩,⟨⟨Z463,(R (R Z4882 u63 63) u127 127),Z463,Z463⟩,⟨(R Z1358 u94 94),Z5678,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7340 u16 16) u88 88),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3357⟩,⟨⟨(R u45 Z631 45),(R Z5066 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1604,Z6116,Z1604,Z1604⟩,⟨(R u128 Z2477 128),Z7607,(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4124 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z985 u87 87),Z5248,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u109 Z1930 109),Z6616,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2754⟩,⟨⟨(R (R u70 Z298 70) u78 78),(R (R Z4647 u63 63) u127 127),(R (R u70 Z298 70) u78 78),(R (R u70 Z298 70) u78 78)⟩,⟨(R u23 Z1170 23),(R (R Z5472 u63 63) u127 127),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u120 Z2095 120),Z7102,(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z499,(R Z4916 u78 78),Z499,Z499⟩,⟨Z1398,(R (R Z5716 u63 63) u127 127),Z1398,Z1398⟩,⟨(R u45 Z2309 45),Z7403,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3451⟩,⟨⟨(R Z746 u16 16),(R Z5095 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u128 (R u92 Z1670 92) 128),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u128 (R u92 Z1670 92) 128),(R u128 (R u92 Z1670 92) 128)⟩,⟨(R u113 Z2517 113),(R Z7685 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3713⟩⟩,⟨⟨⟨Z158,Z4202,Z158,Z158⟩,⟨Z1019,(R (R Z5276 u63 63) u127 127),Z1019,Z1019⟩,⟨(R u70 Z1988 70),(R Z6781 u88 88),(R u70 Z1988 70),(R u70 Z1988 70)⟩,Z2780⟩,⟨⟨(R Z349 u87 87),Z4749,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1279,Z5603,Z1279,Z1279⟩,⟨Z2205,(R (R Z7176 u16 16) u88 88),Z2205,Z2205⟩,(R u45 Z3115 45)⟩,⟨⟨(R u43 Z531 43),Z4986,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R u92 Z1462 92) u124 124),Z5777,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u109 Z2327 109),(R (R Z7458 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3496⟩,⟨⟨Z808,(R Z5132 u78 78),Z808,Z808⟩,⟨Z1774,(R Z6304 u88 88),Z1774,Z1774⟩,⟨(R u113 Z2551 113),(R (R Z7792 u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,(R Z5170 u78 78),Z883,Z883⟩,⟨Z1850,Z6440,Z1850,Z1850⟩,(R u113 Z2614 113)⟩,⟨⟨Z186,(R (R Z4466 u63 63) u127 127),Z186,Z186⟩,⟨Z1099,(R (R Z5372 u63 63) u127 127),Z1099,Z1099⟩,⟨Z2053,(R (R Z6849 u30 30) u94 94),Z2053,Z2053⟩,(R u113 Z2930 113)⟩,⟨⟨(R u70 Z392 70),(R (R Z4837 u63 63) u127 127),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R Z5652 u63 63) u127 127),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u107 Z2236 107),(R Z7314 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z602,Z5042,Z602,Z602⟩,⟨Z1572,(R Z5968 u16 16),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7555,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4020,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z934,(R (R Z5207 u63 63) u127 127),Z934,Z934⟩,⟨Z1884,(R (R Z6576 u30 30) u94 94),Z1884,Z1884⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z239 65),Z4556,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1157 23),Z5410,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u120 Z2083 120),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u120 Z2083 120),(R u120 Z2083 120)⟩,Z2979⟩,⟨⟨Z474,(R (R Z4903 u63 63) u127 127),Z474,Z474⟩,⟨(R Z1382 u28 28),Z5685,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3395⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5072 u63 63) u78 78) u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R Z6136 u30 30) u94 94),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u49 Z2505 49),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4138 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z990,Z5253,Z990,Z990⟩,⟨Z1943,Z6696,Z1943,Z1943⟩,(R u120 Z2762 120)⟩,⟨⟨Z309,Z4688,Z309,Z309⟩,⟨(R u23 Z1204 23),(R (R Z5508 u63 63) u127 127),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7112 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z506 u78 78),Z4924,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1412,(R (R Z5742 u63 63) u127 127),Z1412,Z1412⟩,⟨(R u109 Z2313 109),(R Z7411 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3456⟩,⟨⟨Z750,(R Z5116 u78 78),Z750,Z750⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6264 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,(R (R Z7772 u30 30) u94 94),Z2522,Z2522⟩,Z3722⟩⟩,⟨⟨⟨Z164,(R (R Z4252 u63 63) u127 127),Z164,Z164⟩,⟨(R u92 Z1029 92),Z5296,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2017,(R Z6794 u88 88),Z2017,Z2017⟩,(R u120 Z2819 120)⟩,⟨⟨Z353,(R Z4757 u78 78),Z353,Z353⟩,⟨Z1286,Z5610,Z1286,Z1286⟩,⟨(R u43 Z2214 43),(R (R Z7206 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u107 Z547 107),Z4993,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1466,(R (R Z5795 u63 63) u127 127),Z1466,Z1466⟩,⟨(R u45 Z2331 45),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3540⟩,⟨⟨Z812,(R Z5138 u78 78),Z812,Z812⟩,⟨Z1781,Z6324,Z1781,Z1781⟩,⟨(R u113 Z2555 113),Z7803,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z906,(R Z5178 u78 78),Z906,Z906⟩,⟨Z1858,(R (R (R Z6460 u30 30) u88 88) u94 94),Z1858,Z1858⟩,Z2628⟩,⟨⟨Z190,Z4486,Z190,Z190⟩,⟨Z1128,Z5377,Z1128,Z1128⟩,⟨Z2060,(R (R Z6853 u30 30) u94 94),Z2060,Z2060⟩,Z2946⟩,⟨⟨(R u1 Z414 1),Z4847,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1337 92),Z5657,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2240 107),(R Z7329 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3317⟩,⟨⟨(R u92 Z608 92),(R (R Z5050 u63 63) u127 127),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u23 Z1577 23),(R Z5982 u88 88),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7597 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3618⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4060,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u23 Z953 23),Z5235,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1888,(R (R Z6586 u30 30) u94 94),Z1888,Z1888⟩,(R u113 Z2718 113)⟩,⟨⟨(R u70 Z285 70),(R (R Z4585 u63 63) u127 127),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u23 Z1161 23),(R (R Z5442 u63 63) u127 127),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u120 Z2087 120),(R Z7063 u16 16),(R u120 Z2087 120),(R u120 Z2087 120)⟩,Z2991⟩,⟨⟨Z478,(R Z4908 u78 78),Z478,Z478⟩,⟨(R u92 Z1387 92),(R (R Z5692 u63 63) u127 127),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u107 Z2273 107),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3417⟩,⟨⟨(R Z665 u78 78),(R Z5078 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),Z6160,(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2509 113),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4152 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z996,Z5259,Z996,Z996⟩,⟨(R Z1967 u6 6),(R (R Z6739 u30 30) u94 94),(R Z1967 u6 6),(R Z1967 u6 6)⟩,(R u120 Z2771 120)⟩,⟨⟨Z330,(R (R Z4706 u63 63) u127 127),Z330,Z330⟩,⟨Z1212,Z5590,Z1212,Z1212⟩,⟨Z2176,(R (R Z7140 u30 30) u94 94),Z2176,Z2176⟩,(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,⟨⟨(R Z510 u78 78),(R (R Z4936 u63 63) u127 127),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1444 92),(R (R Z5760 u63 63) u127 127),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u109 Z2317 109),(R Z7429 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3463⟩,⟨⟨Z755,(R Z5121 u78 78),Z755,Z755⟩,⟨Z1754,(R Z6270 u16 16),Z1754,Z1754⟩,⟨(R u49 Z2526 49),(R (R Z7779 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3756⟩⟩,⟨⟨⟨Z172,(R (R Z4312 u63 63) u127 127),Z172,Z172⟩,⟨Z1042,(R (R Z5306 u63 63) u127 127),Z1042,Z1042⟩,⟨Z2022,Z6801,Z2022,Z2022⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨Z372,(R (R (R Z4767 u63 63) u78 78) u127 127),Z372,Z372⟩,⟨Z1296,(R (R Z5616 u63 63) u127 127),Z1296,Z1296⟩,⟨(R u43 Z2222 43),(R (R Z7259 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3153 u127 127)⟩,⟨⟨(R u107 Z556 107),Z5003,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1489 u30 30),(R (R Z5822 u63 63) u127 127),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2335 45),(R Z7510 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3561⟩,⟨⟨(R Z825 u78 78),(R Z5146 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1807,Z6344,Z1807,Z1807⟩,Z2574,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3845,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5152 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1828 107),Z6370,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2588 49)⟩,⟨⟨Z177,(R (R Z4368 u63 63) u127 127),Z177,Z177⟩,⟨(R Z1089 u87 87),Z5350,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2044,(R (R (R Z6820 u30 30) u88 88) u94 94),Z2044,Z2044⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R (R Z4783 u63 63) u127 127),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1305,Z5636,Z1305,Z1305⟩,⟨(R u107 Z2227 107),(R Z7299 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5016,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1509,(R (R Z5842 u63 63) u127 127),Z1509,Z1509⟩,⟨(R u109 Z2356 109),(R (R Z7534 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3575⟩⟩,⟨⟨⟨Z35,Z3878,Z35,Z35⟩,⟨Z923,(R (R (R Z5192 u63 63) u78 78) u127 127),Z923,Z923⟩,⟨Z1866,(R Z6482 u88 88),Z1866,Z1866⟩,(R u120 Z2666 120)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4510 u63 63) u127 127),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u23 Z1150 23),Z5384,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2076,Z6863,Z2076,Z2076⟩,(R u60 Z2959 60)⟩,⟨⟨(R u65 Z449 65),Z4861,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1348 92),Z5666,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7337 u16 16) u88 88),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3328⟩,⟨⟨(R u45 Z622 45),(R Z5063 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u23 Z1586 23),Z6012,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7602 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4116,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z972,Z5242,Z972,Z972⟩,⟨(R u109 Z1918 109),Z6604,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2731⟩,⟨⟨(R (R u70 Z295 70) u78 78),Z4642,(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,⟨(R u23 Z1166 23),Z5458,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u120 Z2092 120),Z7087,(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R Z2996 u124 124)⟩,⟨⟨Z488,(R Z4913 u78 78),Z488,Z488⟩,⟨(R u92 Z1393 92),(R (R Z5701 u63 63) u127 127),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 Z2300 45),(R Z7386 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3436⟩,⟨⟨(R (R Z696 u6 6) u30 30),(R Z5086 u78 78),(R (R Z696 u6 6) u30 30),(R (R Z696 u6 6) u30 30)⟩,⟨(R u92 Z1657 92),(R Z6240 u16 16),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u113 Z2514 113),(R Z7667 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3708⟩⟩,⟨⟨⟨Z141,(R (R (R Z4186 u63 63) u78 78) u127 127),Z141,Z141⟩,⟨Z1008,Z5271,Z1008,Z1008⟩,⟨(R u70 Z1984 70),(R Z6771 u16 16),(R u70 Z1984 70),(R u70 Z1984 70)⟩,(R u120 Z2776 120)⟩,⟨⟨Z344,Z4739,Z344,Z344⟩,⟨Z1254,Z5598,Z1254,Z1254⟩,⟨Z2202,Z7147,Z2202,Z2202⟩,Z3105⟩,⟨⟨(R u43 Z521 43),(R (R Z4965 u63 63) u127 127),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u92 Z1453 92),Z5769,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u109 Z2324 109),(R (R Z7455 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3489⟩,⟨⟨Z774,(R Z5128 u78 78),Z774,Z774⟩,⟨Z1770,(R Z6284 u16 16),Z1770,Z1770⟩,⟨(R u49 Z2532 49),(R (R Z7787 u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5163 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1841,(R (R Z6414 u30 30) u94 94),Z1841,Z1841⟩,(R u113 Z2605 113)⟩,⟨⟨Z182,Z4448,Z182,Z182⟩,⟨(R Z1094 u87 87),(R (R Z5362 u63 63) u127 127),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2049,(R Z6824 u88 88),Z2049,Z2049⟩,(R u113 Z2921 113)⟩,⟨⟨Z384,(R (R Z4812 u63 63) u127 127),Z384,Z384⟩,⟨Z1316,(R (R Z5642 u63 63) u127 127),Z1316,Z1316⟩,⟨(R u107 Z2232 107),(R (R Z7308 u16 16) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u92 Z594 92),(R (R Z5028 u63 63) u127 127),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1516 u94 94),(R (R Z5856 u63 63) u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2361 109),Z7539,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3980 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z931,Z5201,Z931,Z931⟩,⟨Z1877,(R (R Z6570 u30 30) u94 94),Z1877,Z1877⟩,Z2681⟩,⟨⟨(R u65 Z232 65),Z4546,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1154 23),Z5398,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2080,(R Z7054 u16 16),Z2080,Z2080⟩,Z2965⟩,⟨⟨Z470,(R (R Z4888 u63 63) u127 127),Z470,Z470⟩,⟨Z1360,(R (R Z5679 u63 63) u127 127),Z1360,Z1360⟩,⟨(R u43 Z2249 43),(R (R Z7341 u16 16) u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3359⟩,⟨⟨(R u45 Z633 45),(R Z5067 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1610,Z6120,Z1610,Z1610⟩,⟨(R u128 Z2480 128),Z7610,(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4128 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z986,Z5250,Z986,Z986⟩,⟨(R u109 Z1931 109),Z6618,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2756 u56 56)⟩,⟨⟨(R (R u70 Z299 70) u78 78),(R (R Z4648 u63 63) u127 127),(R (R u70 Z299 70) u78 78),(R (R u70 Z299 70) u78 78)⟩,⟨(R u23 Z1173 23),(R (R Z5480 u63 63) u127 127),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7103,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z500,(R Z4919 u78 78),Z500,Z500⟩,⟨Z1399,(R (R Z5724 u63 63) u127 127),Z1399,Z1399⟩,⟨(R u45 Z2310 45),Z7405,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3452⟩,⟨⟨(R Z747 u16 16),(R Z5097 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z7699 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3715⟩⟩,⟨⟨⟨Z159,Z4224,Z159,Z159⟩,⟨(R u92 Z1023 92),(R (R Z5284 u63 63) u127 127),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1990,(R (R Z6784 u30 30) u94 94),Z1990,Z1990⟩,Z2785⟩,⟨⟨(R Z350 u87 87),(R (R Z4750 u63 63) u127 127),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1281,(R (R Z5607 u63 63) u127 127),Z1281,Z1281⟩,⟨Z2206,(R (R (R Z7179 u16 16) u30 30) u94 94),Z2206,Z2206⟩,(R u45 Z3124 45)⟩,⟨⟨(R u43 Z532 43),Z4989,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R u92 Z1463 92) u124 124),(R (R Z5778 u63 63) u127 127),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u109 Z2328 109),(R (R Z7459 u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3498⟩,⟨⟨Z809,(R Z5133 u78 78),Z809,Z809⟩,⟨Z1775,(R (R Z6314 u30 30) u94 94),Z1775,Z1775⟩,⟨(R u113 Z2552 113),(R (R Z7794 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,(R (R (R Z5171 u63 63) u78 78) u127 127),Z894,Z894⟩,⟨Z1852,(R (R (R Z6457 u30 30) u88 88) u94 94),Z1852,Z1852⟩,(R u113 Z2616 113)⟩,⟨⟨Z187,(R (R Z4468 u63 63) u127 127),Z187,Z187⟩,⟨Z1102,Z5373,Z1102,Z1102⟩,⟨Z2054,(R (R Z6850 u30 30) u94 94),Z2054,Z2054⟩,(R u113 Z2934 113)⟩,⟨⟨(R u70 Z394 70),Z4838,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R (R Z1333 u28 28) u30 30),Z5653,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨(R u107 Z2237 107),(R Z7317 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R u92 Z603 92),Z5045,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1573,Z5972,Z1573,Z1573⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4044,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z936,Z5209,Z936,Z936⟩,⟨Z1885,(R (R Z6578 u30 30) u94 94),Z1885,Z1885⟩,(R u113 Z2712 113)⟩,⟨⟨(R u70 Z276 70),Z4560,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u23 Z1158 23),(R (R Z5411 u63 63) u127 127),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2084,(R Z7060 u16 16),Z2084,Z2084⟩,Z2982⟩,⟨⟨Z475,(R Z4904 u78 78),Z475,Z475⟩,⟨(R Z1383 u28 28),(R (R Z5686 u63 63) u127 127),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2269 107),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3397⟩,⟨⟨(R u109 Z660 109),(R Z5075 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1623 u87 87) u127 127),Z6140,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2506 113),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4139 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,Z5256,Z992,Z992⟩,⟨Z1955,(R Z6732 u16 16),Z1955,Z1955⟩,(R u120 Z2763 120)⟩,⟨⟨(R u23 Z310 23),(R (R Z4690 u63 63) u127 127),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1206 23),Z5587,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7119 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z507 u78 78),Z4925,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1440 92),Z5745,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u109 Z2314 109),(R (R Z7414 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3458⟩,⟨⟨Z751,(R Z5117 u78 78),Z751,Z751⟩,⟨Z1731,(R Z6266 u16 16),Z1731,Z1731⟩,⟨(R u49 Z2523 49),(R (R Z7776 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3733⟩⟩,⟨⟨⟨Z165,Z4262,Z165,Z165⟩,⟨(R u92 Z1030 92),Z5301,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2018,(R (R Z6797 u30 30) u94 94),Z2018,Z2018⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨Z359,(R Z4758 u78 78),Z359,Z359⟩,⟨Z1287,Z5611,Z1287,Z1287⟩,⟨(R u43 Z2216 43),(R (R Z7218 u30 30) u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u107 Z548 107),Z4997,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1477,(R (R Z5806 u63 63) u127 127),Z1477,Z1477⟩,⟨(R u45 Z2332 45),(R Z7504 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3546⟩,⟨⟨Z820,(R Z5139 u78 78),Z820,Z820⟩,⟨Z1782,Z6328,Z1782,Z1782⟩,⟨(R u113 Z2556 113),Z7815,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z907,(R Z5181 u78 78),Z907,Z907⟩,⟨Z1859,(R Z6462 u88 88),Z1859,Z1859⟩,(R u60 Z2648 60)⟩,⟨⟨Z191,Z4492,Z191,Z191⟩,⟨(R u70 Z1131 70),Z5380,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2062,Z6856,Z2062,Z2062⟩,(R u60 Z2947 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z4848 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z5661,Z1341,Z1341⟩,⟨(R u107 Z2241 107),(R (R Z7332 u16 16) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3323⟩,⟨⟨(R u92 Z610 92),(R (R Z5056 u63 63) u127 127),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1578,(R Z5984 u88 88),Z1578,Z1578⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7598 u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3619⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4062,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u23 Z954 23),Z5238,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1889,(R (R Z6588 u30 30) u94 94),Z1889,Z1889⟩,(R u113 Z2719 113)⟩,⟨⟨(R u70 Z286 70),(R (R Z4586 u63 63) u127 127),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u23 Z1162 23),Z5448,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2088,(R Z7065 u16 16),Z2088,Z2088⟩,Z2992⟩,⟨⟨Z480,(R Z4909 u78 78),Z480,Z480⟩,⟨(R u92 Z1388 92),Z5693,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2275 107),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3418⟩,⟨⟨(R (R (R Z692 u6 6) u16 16) u30 30),(R Z5079 u78 78),(R (R (R Z692 u6 6) u16 16) u30 30),(R (R (R Z692 u6 6) u16 16) u30 30)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z6176,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2510 113),(R (R (R Z7657 u30 30) u88 88) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4166 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,Z5260,Z999,Z999⟩,⟨(R u70 Z1973 70),Z6740,(R u70 Z1973 70),(R u70 Z1973 70)⟩,(R u120 Z2772 120)⟩,⟨⟨Z331,(R (R Z4707 u63 63) u127 127),Z331,Z331⟩,⟨Z1213,Z5591,Z1213,Z1213⟩,⟨Z2177,(R (R Z7141 u30 30) u94 94),Z2177,Z2177⟩,(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩,⟨⟨(R Z511 u78 78),Z4942,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1445 92),Z5761,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u109 Z2320 109),(R Z7431 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3464⟩,⟨⟨Z758,(R Z5122 u78 78),Z758,Z758⟩,⟨Z1755,(R Z6272 u16 16),Z1755,Z1755⟩,⟨(R u49 Z2527 49),(R (R Z7782 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3758⟩⟩,⟨⟨⟨Z173,Z4318,Z173,Z173⟩,⟨(R u23 Z1044 23),(R (R Z5312 u63 63) u127 127),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z2034,Z6804,Z2034,Z2034⟩,(R u120 Z2872 120)⟩,⟨⟨(R (R Z374 u6 6) u16 16),Z4771,(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨Z1299,Z5623,Z1299,Z1299⟩,⟨(R u43 Z2223 43),(R (R Z7261 u30 30) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3158⟩,⟨⟨(R u107 Z557 107),Z5007,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1490 u30 30),(R (R Z5827 u63 63) u127 127),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2336 45),(R (R Z7513 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3569⟩,⟨⟨(R Z826 u78 78),(R (R (R Z5147 u63 63) u78 78) u127 127),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1815 107),Z6352,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2575,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3848,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5155 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1830 107),Z6372,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2602 113)⟩,⟨⟨Z178,Z4421,Z178,Z178⟩,⟨(R Z1090 u87 87),(R (R Z5351 u63 63) u127 127),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2046,(R Z6821 u88 88),Z2046,Z2046⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨(R u70 Z380 70),Z4789,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1306,(R (R Z5637 u63 63) u127 127),Z1306,Z1306⟩,⟨(R u107 Z2228 107),(R Z7301 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z589 u28 28),(R (R Z5020 u63 63) u127 127),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1513 u94 94),(R (R Z5846 u63 63) u127 127),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2357 109),(R (R Z7535 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,Z5195,Z926,Z926⟩,⟨Z1867,(R Z6484 u88 88),Z1867,Z1867⟩,(R u120 Z2667 120)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z4512 u63 63) u127 127),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u23 Z1151 23),Z5385,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2077,(R Z7037 u16 16),Z2077,Z2077⟩,(R u60 Z2960 60)⟩,⟨⟨Z455,(R (R Z4867 u63 63) u127 127),Z455,Z455⟩,⟨(R u92 Z1349 92),Z5667,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u43 Z2246 43),(R (R Z7338 u16 16) u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3339⟩,⟨⟨(R u45 Z627 45),(R Z5064 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u23 Z1589 23),(R Z6108 u16 16),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7603 u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3649⟩⟩,⟨⟨⟨Z88,(R (R Z4118 u63 63) u127 127),Z88,Z88⟩,⟨(R Z983 u87 87),Z5245,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u109 Z1924 109),Z6608,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2734⟩,⟨⟨(R u70 Z296 70),(R (R Z4645 u63 63) u127 127),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u23 Z1167 23),Z5459,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2093,Z7089,Z2093,Z2093⟩,(R Z2998 u124 124)⟩,⟨⟨Z489,(R Z4914 u78 78),Z489,Z489⟩,⟨(R u92 Z1394 92),(R (R Z5707 u63 63) u127 127),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2301 45),(R Z7399 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3437⟩,⟨⟨(R (R (R Z697 u6 6) u16 16) u30 30),(R (R (R Z5087 u63 63) u78 78) u127 127),(R (R (R Z697 u6 6) u16 16) u30 30),(R (R (R Z697 u6 6) u16 16) u30 30)⟩,⟨(R u128 (R u92 Z1658 92) 128),(R Z6244 u16 16),(R u128 (R u92 Z1658 92) 128),(R u128 (R u92 Z1658 92) 128)⟩,⟨(R u113 Z2515 113),(R Z7668 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3710⟩⟩,⟨⟨⟨Z146,(R (R (R Z4187 u63 63) u78 78) u127 127),Z146,Z146⟩,⟨(R u92 Z1017 92),Z5272,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u70 Z1985 70),(R Z6774 u16 16),(R u70 Z1985 70),(R u70 Z1985 70)⟩,Z2778⟩,⟨⟨(R Z347 u87 87),Z4740,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1255,Z5599,Z1255,Z1255⟩,⟨Z2203,Z7160,Z2203,Z2203⟩,(R u45 Z3111 45)⟩,⟨⟨(R u43 Z522 43),Z4979,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1456 92),(R (R Z5773 u63 63) u127 127),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u109 Z2325 109),(R (R Z7456 u30 30) u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3493⟩,⟨⟨Z775,(R Z5130 u78 78),Z775,Z775⟩,⟨Z1771,Z6296,Z1771,Z1771⟩,⟨(R u113 Z2549 113),(R (R Z7788 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5164 u63 63) u78 78) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1847,(R (R Z6416 u30 30) u94 94),Z1847,Z1847⟩,(R u113 Z2612 113)⟩,⟨⟨Z184,Z4450,Z184,Z184⟩,⟨Z1095,Z5368,Z1095,Z1095⟩,⟨Z2050,(R Z6827 u88 88),Z2050,Z2050⟩,(R u113 Z2924 113)⟩,⟨⟨Z388,Z4833,Z388,Z388⟩,⟨Z1317,Z5645,Z1317,Z1317⟩,⟨(R u107 Z2234 107),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u128 Z3198 128)⟩,⟨⟨(R u92 Z597 92),(R (R Z5035 u63 63) u127 127),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R Z1517 u94 94),(R (R Z5862 u63 63) u127 127),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2363 109),Z7540,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4004,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z932,Z5203,Z932,Z932⟩,⟨Z1878,(R (R Z6572 u30 30) u94 94),Z1878,Z1878⟩,(R u49 Z2682 49)⟩,⟨⟨(R u65 Z233 65),(R (R Z4550 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1155 23),(R (R Z5402 u63 63) u127 127),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u120 Z2081 120),(R Z7055 u16 16),(R u120 Z2081 120),(R u120 Z2081 120)⟩,Z2971⟩,⟨⟨Z471,(R (R Z4893 u63 63) u127 127),Z471,Z471⟩,⟨Z1374,Z5681,Z1374,Z1374⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3392⟩,⟨⟨(R u45 Z634 45),(R Z5068 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z6124 u88 88),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u128 Z2481 128),Z7630,(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4130 u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z988 u87 87),Z5251,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 Z1936 109),Z6620,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R Z2757 u56 56)⟩,⟨⟨Z300,Z4666,Z300,Z300⟩,⟨(R u23 Z1202 23),(R (R Z5498 u63 63) u127 127),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z501,(R (R (R Z4920 u63 63) u78 78) u127 127),Z501,Z501⟩,⟨Z1403,(R (R Z5731 u63 63) u127 127),Z1403,Z1403⟩,⟨(R u45 Z2311 45),Z7406,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3454⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5101 u63 63) u78 78) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z7703 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3716⟩⟩,⟨⟨⟨Z160,Z4232,Z160,Z160⟩,⟨(R u92 Z1024 92),Z5290,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1996,Z6788,Z1996,Z1996⟩,Z2787⟩,⟨⟨(R Z351 u87 87),(R Z4752 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1283,Z5608,Z1283,Z1283⟩,⟨(R u43 Z2212 43),(R Z7186 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u45 Z3125 45)⟩,⟨⟨(R u107 Z542 107),(R (R Z4990 u63 63) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R u92 Z1464 92) u124 124),(R (R Z5782 u63 63) u127 127),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨Z2329,(R (R Z7492 u30 30) u94 94),Z2329,Z2329⟩,Z3506⟩,⟨⟨Z810,(R Z5136 u78 78),Z810,Z810⟩,⟨Z1779,(R (R Z6316 u30 30) u94 94),Z1779,Z1779⟩,⟨(R u113 Z2553 113),Z7797,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z904,(R Z5173 u78 78),Z904,Z904⟩,⟨Z1853,(R (R (R Z6458 u30 30) u88 88) u94 94),Z1853,Z1853⟩,(R u113 Z2617 113)⟩,⟨⟨Z188,Z4482,Z188,Z188⟩,⟨Z1108,Z5375,Z1108,Z1108⟩,⟨Z2056,(R (R Z6851 u30 30) u94 94),Z2056,Z2056⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z404 u88 88),Z4843,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u92 Z1335 92),Z5654,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2238 107),(R (R Z7320 u16 16) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨(R u92 Z605 92),(R (R Z5046 u63 63) u127 127),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u23 Z1574 23),Z5976,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7570 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4048 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z941 23),Z5211,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1886,(R (R Z6580 u30 30) u94 94),Z1886,Z1886⟩,(R u113 Z2713 113)⟩,⟨⟨(R u70 Z277 70),Z4572,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u23 Z1159 23),(R (R Z5417 u63 63) u127 127),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u120 Z2085 120),(R Z7061 u16 16),(R u120 Z2085 120),(R u120 Z2085 120)⟩,Z2989⟩,⟨⟨Z476,(R Z4905 u78 78),Z476,Z476⟩,⟨(R Z1384 u28 28),Z5687,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2270 107),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3399⟩,⟨⟨(R u109 Z663 109),(R Z5076 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1625,Z6145,Z1625,Z1625⟩,⟨(R u113 Z2507 113),(R (R (R Z7654 u30 30) u88 88) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4142 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,(R (R Z5257 u63 63) u127 127),Z993,Z993⟩,⟨Z1964,Z6735,Z1964,Z1964⟩,(R u120 Z2764 120)⟩,⟨⟨(R u23 Z320 23),(R (R Z4692 u63 63) u127 127),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1207 23),Z5588,(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2155,(R (R Z7137 u30 30) u94 94),Z2155,Z2155⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R Z508 u78 78),Z4927,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1441 92),(R (R Z5746 u63 63) u127 127),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2315 109),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3460⟩,⟨⟨Z752,(R Z5118 u78 78),Z752,Z752⟩,⟨Z1742,(R Z6268 u16 16),Z1742,Z1742⟩,⟨(R u49 Z2524 49),(R (R Z7777 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3735⟩⟩,⟨⟨⟨Z166,Z4292,Z166,Z166⟩,⟨Z1031,(R (R Z5302 u63 63) u127 127),Z1031,Z1031⟩,⟨Z2020,Z6798,Z2020,Z2020⟩,(R u120 Z2867 120)⟩,⟨⟨Z360,(R Z4763 u78 78),Z360,Z360⟩,⟨Z1292,Z5612,Z1292,Z1292⟩,⟨(R u43 Z2217 43),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u107 Z551 107),Z5000,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1487 u30 30),(R (R Z5810 u63 63) u127 127),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2333 45),(R Z7506 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3553⟩,⟨⟨Z821,(R Z5141 u78 78),Z821,Z821⟩,⟨Z1784,Z6332,Z1784,Z1784⟩,⟨(R u113 Z2557 113),Z7820,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z920,(R (R (R Z5182 u63 63) u78 78) u127 127),Z920,Z920⟩,⟨Z1861,(R Z6464 u88 88),Z1861,Z1861⟩,(R Z2651 u56 56)⟩,⟨⟨Z192,Z4494,Z192,Z192⟩,⟨(R u70 Z1140 70),(R (R Z5381 u63 63) u127 127),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2064,Z6857,Z2064,Z2064⟩,(R u60 Z2949 60)⟩,⟨⟨(R u65 Z437 65),Z4857,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1342,(R (R Z5662 u63 63) u127 127),Z1342,Z1342⟩,⟨Z2242,(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),Z2242,Z2242⟩,Z3325⟩,⟨⟨(R u92 Z611 92),(R Z5057 u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u23 Z1580 23),(R (R Z5996 u30 30) u94 94),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨Z2435,(R (R Z7599 u30 30) u94 94),Z2435,Z2435⟩,Z3620⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4076,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z960,Z5239,Z960,Z960⟩,⟨Z1890,(R (R Z6592 u30 30) u94 94),Z1890,Z1890⟩,(R u113 Z2720 113)⟩,⟨⟨(R u70 Z289 70),(R (R Z4587 u63 63) u127 127),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u23 Z1163 23),(R (R Z5453 u63 63) u127 127),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u120 Z2089 120),(R Z7070 u88 88),(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R Z2993 u124 124)⟩,⟨⟨Z483,(R Z4910 u78 78),Z483,Z483⟩,⟨(R u92 Z1389 92),Z5696,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2277 107),(R Z7372 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3432⟩,⟨⟨(R (R Z693 u6 6) u16 16),(R Z5080 u78 78),(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z6198 u30 30) u94 94),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2511 113),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4168 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1001,(R (R Z5267 u63 63) u127 127),Z1001,Z1001⟩,⟨(R u70 Z1976 70),(R Z6764 u16 16),(R u70 Z1976 70),(R u70 Z1976 70)⟩,(R u120 Z2773 120)⟩,⟨⟨Z333,(R (R Z4708 u63 63) u127 127),Z333,Z333⟩,⟨Z1215,Z5593,Z1215,Z1215⟩,⟨Z2178,(R (R Z7142 u30 30) u94 94),Z2178,Z2178⟩,(R u60 (R Z3076 u28 28) 60)⟩,⟨⟨Z512,Z4947,Z512,Z512⟩,⟨(R u92 Z1447 92),Z5762,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u109 Z2321 109),(R (R Z7435 u30 30) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3465⟩,⟨⟨Z764,(R Z5125 u78 78),Z764,Z764⟩,⟨Z1756,(R Z6276 u16 16),Z1756,Z1756⟩,⟨(R u49 Z2528 49),(R (R Z7783 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3759⟩⟩,⟨⟨⟨Z174,Z4326,Z174,Z174⟩,⟨(R u23 Z1056 23),(R (R Z5326 u63 63) u127 127),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z2035,(R Z6806 u88 88),Z2035,Z2035⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4772,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1301,(R (R Z5624 u63 63) u127 127),Z1301,Z1301⟩,⟨(R u43 Z2224 43),(R (R Z7263 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u107 Z558 107),Z5010,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1503,Z5830,Z1503,Z1503⟩,⟨(R u45 Z2337 45),(R (R Z7531 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3570⟩,⟨⟨(R Z827 u78 78),(R Z5149 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1818 107),(R Z6356 u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2576 49),Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5156 u63 63) u78 78) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1833,Z6384,Z1833,Z1833⟩,(R u113 Z2603 113)⟩,⟨⟨Z179,Z4422,Z179,Z179⟩,⟨(R Z1091 u87 87),Z5358,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2047,(R Z6822 u88 88),Z2047,Z2047⟩,Z2893⟩,⟨⟨(R u70 Z381 70),Z4794,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1307,Z5638,Z1307,Z1307⟩,⟨(R u107 Z2229 107),(R Z7302 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u128 Z3185 128)⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5023,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1514 u94 94),(R (R Z5852 u63 63) u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2358 109),(R (R Z7536 u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z927,Z5197,Z927,Z927⟩,⟨Z1870,(R Z6486 u88 88),Z1870,Z1870⟩,(R u120 Z2673 120)⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4522,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u23 Z1152 23),(R (R Z5389 u63 63) u127 127),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u120 Z2078 120),(R (R Z7044 u30 30) u94 94),(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R u60 Z2961 60)⟩,⟨⟨Z459,(R (R Z4875 u63 63) u127 127),Z459,Z459⟩,⟨Z1353,(R (R Z5671 u63 63) u127 127),Z1353,Z1353⟩,⟨(R u43 Z2247 43),(R (R Z7339 u16 16) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3351⟩,⟨⟨(R u45 Z628 45),(R Z5065 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1601,Z6112,Z1601,Z1601⟩,⟨(R (R Z2460 u16 16) u64 64),Z7606,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4120 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z984 u87 87),(R (R Z5246 u63 63) u127 127),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u109 Z1925 109),Z6612,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2742⟩,⟨⟨(R (R u70 Z297 70) u78 78),(R (R Z4646 u63 63) u127 127),(R (R u70 Z297 70) u78 78),(R (R u70 Z297 70) u78 78)⟩,⟨(R u23 Z1168 23),(R (R Z5463 u63 63) u127 127),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u120 Z2094 120),(R (R Z7098 u30 30) u94 94),(R u120 Z2094 120),(R u120 Z2094 120)⟩,Z2999⟩,⟨⟨Z495,(R Z4915 u78 78),Z495,Z495⟩,⟨(R u92 Z1395 92),Z5712,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2306 45),(R (R Z7402 u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3439⟩,⟨⟨Z724,(R Z5093 u78 78),Z724,Z724⟩,⟨(R u128 Z1661 128),(R (R Z6248 u16 16) u88 88),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u113 Z2516 113),(R Z7673 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3712⟩⟩,⟨⟨⟨Z152,(R (R (R Z4188 u63 63) u78 78) u127 127),Z152,Z152⟩,⟨Z1018,Z5275,Z1018,Z1018⟩,⟨(R u70 Z1987 70),Z6779,(R u70 Z1987 70),(R u70 Z1987 70)⟩,Z2779⟩,⟨⟨Z348,Z4741,Z348,Z348⟩,⟨Z1275,Z5600,Z1275,Z1275⟩,⟨Z2204,Z7161,Z2204,Z2204⟩,(R u45 Z3113 45)⟩,⟨⟨(R u43 Z528 43),Z4985,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R (R u92 Z1461 92) u124 124),Z5774,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u109 Z2326 109),(R (R Z7457 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3495⟩,⟨⟨Z776,(R Z5131 u78 78),Z776,Z776⟩,⟨Z1772,Z6300,Z1772,Z1772⟩,⟨(R u113 Z2550 113),(R (R Z7791 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5167 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1849,Z6420,Z1849,Z1849⟩,(R u113 Z2613 113)⟩,⟨⟨Z185,Z4464,Z185,Z185⟩,⟨Z1096,Z5371,Z1096,Z1096⟩,⟨Z2051,(R (R Z6848 u30 30) u94 94),Z2051,Z2051⟩,(R u113 Z2928 113)⟩,⟨⟨(R u70 Z390 70),Z4836,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1327,(R (R Z5646 u63 63) u127 127),Z1327,Z1327⟩,⟨(R u107 Z2235 107),(R Z7312 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u92 Z599 92),(R (R Z5041 u63 63) u127 127),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1518,(R (R Z5868 u63 63) u127 127),Z1518,Z1518⟩,⟨(R Z2381 u78 78),Z7546,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4012,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z933,Z5206,Z933,Z933⟩,⟨Z1879,(R (R Z6574 u30 30) u94 94),Z1879,Z1879⟩,(R u49 Z2688 49)⟩,⟨⟨(R u65 Z237 65),(R (R Z4552 u63 63) u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1156 23),(R (R Z5407 u63 63) u127 127),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2082,(R (R Z7056 u16 16) u88 88),Z2082,Z2082⟩,Z2978⟩,⟨⟨Z472,(R (R Z4897 u63 63) u127 127),Z472,Z472⟩,⟨(R Z1381 u28 28),Z5682,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2251 43),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3394⟩,⟨⟨(R u109 Z657 109),(R Z5071 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1621 u127 127),(R (R Z6134 u30 30) u94 94),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨Z2483,(R (R (R Z7634 u30 30) u88 88) u94 94),Z2483,Z2483⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4137 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,Z5252,Z989,Z989⟩,⟨Z1939,Z6648,Z1939,Z1939⟩,(R Z2760 u56 56)⟩,⟨⟨(R u23 Z308 23),(R (R Z4672 u63 63) u127 127),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1203 23),(R (R Z5502 u63 63) u127 127),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7110 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3015 43)⟩,⟨⟨Z505,Z4921,Z505,Z505⟩,⟨Z1404,(R (R Z5737 u63 63) u127 127),Z1404,Z1404⟩,⟨(R u45 Z2312 45),Z7409,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3455⟩,⟨⟨(R Z749 u16 16),(R Z5115 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6262 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),(R (R Z7770 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3719⟩⟩,⟨⟨⟨Z161,Z4248,Z161,Z161⟩,⟨Z1025,(R (R Z5291 u63 63) u127 127),Z1025,Z1025⟩,⟨Z2006,Z6793,Z2006,Z2006⟩,(R u120 Z2816 120)⟩,⟨⟨(R Z352 u87 87),(R Z4755 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1284,Z5609,Z1284,Z1284⟩,⟨(R u43 Z2213 43),(R (R Z7193 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u107 Z545 107),Z4992,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R u92 Z1465 92) u124 124),(R (R Z5788 u63 63) u127 127),(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨(R u45 Z2330 45),Z7493,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3536⟩,⟨⟨Z811,(R (R (R Z5137 u63 63) u78 78) u127 127),Z811,Z811⟩,⟨Z1780,Z6320,Z1780,Z1780⟩,⟨(R u113 Z2554 113),Z7798,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z905,(R (R (R Z5177 u63 63) u78 78) u127 127),Z905,Z905⟩,⟨Z1856,(R (R (R Z6459 u30 30) u88 88) u94 94),Z1856,Z1856⟩,Z2626⟩,⟨⟨Z189,Z4484,Z189,Z189⟩,⟨(R u70 Z1127 70),Z5376,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2058,(R (R Z6852 u30 30) u94 94),Z2058,Z2058⟩,Z2942⟩,⟨⟨Z406,Z4844,Z406,Z406⟩,⟨(R u92 Z1336 92),Z5655,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2239 107),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R u92 Z607 92),Z5049,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1575,Z5980,Z1575,Z1575⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7576 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4052 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z942 23),(R (R Z5221 u63 63) u127 127),(R u23 Z942 23),(R u23 Z942 23)⟩,⟨Z1887,(R (R Z6584 u30 30) u94 94),Z1887,Z1887⟩,(R u113 Z2714 113)⟩,⟨⟨(R u70 Z283 70),Z4584,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u23 Z1160 23),Z5437,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2086,(R Z7062 u16 16),Z2086,Z2086⟩,Z2990⟩,⟨⟨Z477,(R Z4906 u78 78),Z477,Z477⟩,⟨(R Z1385 u28 28),Z5688,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2272 107),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3412⟩,⟨⟨(R u109 Z664 109),(R Z5077 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z6148,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u113 Z2508 113),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4144 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z995,Z5258,Z995,Z995⟩,⟨(R Z1965 u6 6),(R Z6736 u88 88),(R Z1965 u6 6),(R Z1965 u6 6)⟩,Z2769⟩,⟨⟨Z328,(R (R Z4705 u63 63) u127 127),Z328,Z328⟩,⟨(R u23 Z1209 23),Z5589,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2175,(R (R Z7139 u30 30) u94 94),Z2175,Z2175⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z509,Z4935,Z509,Z509⟩,⟨(R u92 Z1442 92),(R (R Z5752 u63 63) u127 127),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2316 109),(R Z7426 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3462⟩,⟨⟨Z753,(R Z5119 u78 78),Z753,Z753⟩,⟨Z1749,(R Z6269 u16 16),Z1749,Z1749⟩,⟨(R u49 Z2525 49),(R (R Z7778 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3739⟩⟩,⟨⟨⟨Z167,Z4306,Z167,Z167⟩,⟨(R Z1038 u88 88),Z5305,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2021,Z6800,Z2021,Z2021⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨Z363,(R Z4766 u78 78),Z363,Z363⟩,⟨Z1293,Z5615,Z1293,Z1293⟩,⟨(R u43 Z2218 43),(R (R Z7239 u30 30) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u107 Z554 107),(R (R Z5001 u63 63) u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1488 u30 30),(R (R Z5816 u63 63) u127 127),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2334 45),(R Z7507 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3560⟩,⟨⟨(R Z824 u78 78),(R Z5143 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u43 Z1789 43),Z6340,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2558 113),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,(R Z5185 u78 78),Z921,Z921⟩,⟨Z1862,(R Z6474 u88 88),Z1862,Z1862⟩,(R u120 Z2660 120)⟩,⟨⟨Z193,Z4506,Z193,Z193⟩,⟨(R (R Z1143 u88 88) u94 94),Z5382,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2067,Z6858,Z2067,Z2067⟩,(R u60 Z2957 60)⟩,⟨⟨(R u65 Z440 65),(R (R Z4858 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z5664,Z1343,Z1343⟩,⟨(R u43 Z2243 43),(R (R Z7335 u16 16) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3326⟩,⟨⟨Z613,(R Z5060 u78 78),Z613,Z613⟩,⟨(R u23 Z1583 23),Z6000,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R Z2456 u64 64),(R (R Z7600 u30 30) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4092,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z970,Z5240,Z970,Z970⟩,⟨(R u45 Z1892 45),(R (R Z6594 u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2725 113)⟩,⟨⟨(R u70 Z292 70),(R (R Z4588 u63 63) u127 127),(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R u23 Z1164 23),Z5455,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2090,(R (R Z7073 u30 30) u94 94),Z2090,Z2090⟩,(R Z2994 u124 124)⟩,⟨⟨Z484,(R Z4911 u78 78),Z484,Z484⟩,⟨(R u92 Z1390 92),(R (R Z5697 u63 63) u127 127),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R Z2294 u124 124),(R Z7381 u16 16),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3433⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5081 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z6200 u30 30) u94 94),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),(R Z7664 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4184 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1002,Z5269,Z1002,Z1002⟩,⟨(R u70 Z1979 70),(R (R Z6767 u16 16) u88 88),(R u70 Z1979 70),(R u70 Z1979 70)⟩,(R u120 Z2774 120)⟩,⟨⟨Z335,(R (R Z4730 u63 63) u127 127),Z335,Z335⟩,⟨Z1218,Z5596,Z1218,Z1218⟩,⟨Z2197,(R (R Z7143 u30 30) u94 94),Z2197,Z2197⟩,(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩,⟨⟨(R u43 Z516 43),Z4950,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u92 Z1450 92),Z5763,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u109 Z2322 109),(R (R Z7453 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3467⟩,⟨⟨Z772,(R (R (R Z5126 u63 63) u78 78) u127 127),Z772,Z772⟩,⟨Z1768,(R Z6278 u16 16),Z1768,Z1768⟩,⟨(R u49 Z2529 49),(R (R Z7784 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3760⟩⟩,⟨⟨⟨Z175,Z4350,Z175,Z175⟩,⟨Z1076,Z5342,Z1076,Z1076⟩,⟨Z2041,(R (R Z6809 u30 30) u94 94),Z2041,Z2041⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z4774,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1302,Z5630,Z1302,Z1302⟩,⟨(R u43 Z2225 43),(R (R Z7295 u16 16) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z565,(R (R Z5011 u63 63) u127 127),Z565,Z565⟩,⟨Z1506,(R (R Z5831 u63 63) u127 127),Z1506,Z1506⟩,⟨(R u45 Z2338 45),(R (R Z7532 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3572⟩,⟨⟨Z828,(R Z5150 u78 78),Z828,Z828⟩,⟨(R u107 Z1819 107),(R (R Z6366 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2579 49),Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30521 ok30521)
