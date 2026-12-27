import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s34218 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375457) (lf 57349) (lf 57349)) (node (lf 31338833174537) (lf 9371702681051725103134) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306960629957) (lf 765699906978791436) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057823949) (lf 1153051258119880742) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 92918464454789) (lf 1144021517400522768) (lf 92918464454789) (lf 92918464454789)) (node (lf 16040583339) (lf 8855446074954330406990) (lf 16040583339) (lf 16040583339)) (node (lf 729159) (lf 846770197963816974) (lf 729159) (lf 729159)) (node (lf 68727329169461) (lf 127555966140496) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7600770206283894702214) (lf 86871082516496) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362543157) (lf 1099000915631702052) (lf 4362543157) (lf 4362543157)) (node (lf 16980386013) (lf 882795697656070180) (lf 16980386013) (lf 16980386013)) (lf 9335178535360133824700)) (node (node (lf 12550627475) (lf 113261241024556) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115943859833552900) (lf 882793497022201864) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 1099009161700474990) (lf 15906676933) (lf 15906676933)) (lf 3440927))) (node (node (node (lf 1335435) (lf 3178861) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 6862999535715749363752) (lf 1400875) (lf 1400875)) (node (lf 100949364644899552838074382) (lf 747674507715854348) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574799) (lf 140750106214442) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11476770955) (lf 13690830915) (lf 11476770955) (lf 11476770955)) (node (lf 63225878437907) (lf 116011094343692) (lf 63225878437907) (lf 63225878437907)) (node (lf 1827015) (lf 765699907515662356) (lf 1827015) (lf 1827015)) (node (lf 139104664330421) (lf 1153051259730493502) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88520417976457) (lf 7822176171160722800656) (lf 88520417976457) (lf 88520417976457)) (node (lf 105015911211163) (lf 140751649718314) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457315920) (lf 93469226237994) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141304359002353)) (node (node (lf 8191210140627843072142) (lf 12482773050) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13893181639) (lf 747672308692598792) (lf 13893181639) (lf 13893181639)) (node (lf 62129454227529) (lf 801730898994544676) (lf 62129454227529) (lf 62129454227529)) (lf 3162411))) (node (node (node (lf 10000343173) (lf 3195253) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 8855392013067104190508) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412305) (lf 1071933684510556172) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911055) (lf 9003083062545895768114) (lf 16040911055) (lf 16040911055))) (node (node (lf 112709673787531) (lf 16913031292) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325255864371) (lf 116009886548010) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777865) (lf 9002749779680795328532) (lf 1777865) (lf 1777865)) (lf 8523833403)) (node (node (lf 5704687637) (lf 9298113855443775946768) (lf 5704687637) (lf 5704687637)) (node (lf 138551150198956) (lf 134154580099188) (lf 138551150198956) (lf 138551150198956)) (node (lf 942147) (lf 12617777208) (lf 942147) (lf 942147)) (lf 3293443)) (node (node (lf 1466531) (lf 17046683712) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485877768) (lf 1062924286098341896) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175145161) (lf 1062952877159186468) (lf 16175145161) (lf 16175145161)) (lf 3473729))) (node (node (node (lf 11208302727) (lf 3473791) (lf 11208302727) (lf 11208302727)) (node (lf 103915460010125) (lf 1080977167783411776) (lf 103915460010125) (lf 103915460010125)) (node (lf 1990867) (lf 846758103335731214) (lf 1990867) (lf 1990867)) (node (lf 16175194345) (lf 134148203872312) (lf 16175194345) (lf 16175194345))) (node (node (lf 9961593097067841052682) (lf 1135014319756378152) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 134702859460757) (lf 134155385176180) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728715) (lf 103364025778196) (lf 1728715) (lf 1728715)) (lf 141304224768245)) (node (node (lf 1237127) (lf 98967321215016) (lf 1237127) (lf 1237127)) (node (lf 17114325151) (lf 630578719991365640) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 104464342712382) (lf 1876069) (lf 1876069)) (lf 3244303)) (node (node (lf 8412526037914533249156) (lf 131955220676686) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893214411) (lf 1062924286098538504) (lf 13893214411) (lf 13893214411)) (node (lf 15772246187) (lf 846770199574429734) (lf 15772246187) (lf 15772246187)) (lf 3391821)))) (node (node (node (node (lf 90119) (lf 3490145) (lf 90119) (lf 90119)) (node (lf 57728185999397) (lf 7822230222052832739358) (lf 57728185999397) (lf 57728185999397)) (node (lf 1062970472097464516) (lf 87970326118412) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127590573) (lf 103365501976618) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 756683911430455428) (lf 11544059948) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071961176328683662) (lf 122606285029384) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 679959) (lf 78070694739982) (lf 679959) (lf 679959)) (node (lf 13724936101521842143284) (lf 17181409360) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 44531361898505) (lf 102264245534736) (lf 44531361898505) (lf 44531361898505)) (node (lf 34638576115755) (lf 116009617457190) (lf 34638576115755) (lf 34638576115755)) (node (lf 794719) (lf 1071946882005975076) (lf 794719) (lf 794719)) (lf 14093884496544902529118)) (node (node (lf 34636696870927) (lf 138550008840236) (lf 34636696870927) (lf 34636696870927)) (node (lf 125908377215173) (lf 1071944681372106760) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369543845) (lf 846768000416923684) (lf 15369543845) (lf 15369543845)) (lf 3178789))) (node (node (node (lf 7158066364012550996100) (lf 3162479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 9371783751342576058408) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 999912930287337614) (lf 6567806579146423091212) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 132507192090831) (lf 855781789896474674) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 11476885643) (lf 14228676692) (lf 11476885643) (lf 11476885643)) (node (lf 92487031319405306755432466) (lf 1062965519932293132) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1777753) (lf 882793497827508244) (lf 1777753) (lf 1777753)) (node (lf 17248985321) (lf 140753058463824) (lf 17248985321) (lf 17248985321))) (node (node (lf 720655664502898824) (lf 1080943082922835984) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9224227824150620029098) (lf 1098994319501459506) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1013431976714764448) (lf 1044928582776586282) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 141304358904033)) (node (node (lf 123156108132496) (lf 116560715481146) (lf 123156108132496) (lf 123156108132496)) (node (lf 13893165191) (lf 8781397851398063046664) (lf 13893165191) (lf 13893165191)) (node (lf 108807456308923179341512744) (lf 9002812838871671652388) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3309867))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 15906218155) (lf 1144013269854847028) (lf 15906218155) (lf 15906218155)) (node (lf 44535388905489) (lf 103363488907276) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946281) (lf 12617121848) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112711552868493) (lf 878304192522305566) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638464533) (lf 14161510560) (lf 31339638464533) (lf 31339638464533)) (node (lf 1007691) (lf 801722101290909716) (lf 1007691) (lf 1007691)) (lf 16980598971)) (node (node (lf 98966046916740) (lf 98966650126366) (lf 98966046916740) (lf 98966046916740)) (node (lf 35738356244511) (lf 116011630723140) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990885) (lf 127554087092280) (lf 1990885) (lf 1990885)) (lf 3178761)) (node (node (lf 88255274414894044227608610) (lf 123158724870216) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128106595147913) (lf 103363220471816) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 882795692287361060) (lf 1925227) (lf 1925227)) (lf 3178821))) (node (node (node (lf 11208417415) (lf 10939924496) (lf 11208417415) (lf 11208417415)) (node (lf 1400999) (lf 7600977402648716738632) (lf 1400999) (lf 1400999)) (node (lf 102762974726248130400632900) (lf 103364831592462) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248952557) (lf 1099008059235991608) (lf 17248952557) (lf 17248952557))) (node (node (lf 113809185431691) (lf 918841538850160698) (lf 113809185431691) (lf 113809185431691)) (node (lf 1098981675319574676) (lf 950357388916310052) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1663131) (lf 1098981673104474132) (lf 1663131) (lf 1663131)) (lf 139105067180221)) (node (node (lf 1261038683465875464) (lf 112161460944936) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 21475369022) (lf 846754804398145544) (lf 21475369022) (lf 21475369022)) (node (lf 7047258149) (lf 107762877595716) (lf 7047258149) (lf 7047258149)) (lf 3440913)) (node (node (lf 1324114368224616482) (lf 131955623329876) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 13893197963) (lf 8707908112678497615880) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930637) (lf 1062940778772758566) (lf 68727060930637) (lf 68727060930637)) (lf 3457359)))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 7822338308443889827870) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854107422429315212) (lf 1098966279404814348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298240007368016167084) (lf 1098971775351849002) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 900812294115631238) (lf 12482723875) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1384593) (lf 1004407179635572744) (lf 1384593) (lf 1384593)) (node (lf 974871) (lf 1062952875682791438) (lf 974871) (lf 974871)) (node (lf 139104664576181) (lf 140753059151976) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1225023080250851336) (lf 113259361976336) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 105016045559963) (lf 122608164356138) (lf 105016045559963) (lf 105016045559963)) (node (lf 1843423) (lf 801732003874881574) (lf 1843423) (lf 1843423)) (lf 141304358985919)) (node (node (lf 10551960982613777367054) (lf 109963242962996) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 117111747289221) (lf 6567779555349635563528) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040927463) (lf 1153012775078117412) (lf 16040927463) (lf 16040927463)) (lf 3309861))) (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (node (lf 129205167038635) (lf 1144006672785080360) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523156041) (lf 801717703244398604) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175194343) (lf 855787295239290930) (lf 16175194343) (lf 16175194343))) (node (node (lf 42332338626571) (lf 15033983072) (lf 42332338626571) (lf 42332338626571)) (node (lf 102816485367955) (lf 116009215361044) (lf 102816485367955) (lf 102816485367955)) (node (lf 6510288969) (lf 1098966279941685268) (lf 6510288969) (lf 6510288969)) (node (lf 140753864818904) (lf 1153052362329145452) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 10403094675) (lf 8855337954478412857360) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 129756532932664) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 140748898172970) (lf 843877) (lf 843877)) (lf 17248952545)) (node (node (lf 15033704592) (lf 139650460008506) (lf 15033704592) (lf 15033704592)) (node (lf 57729796874309) (lf 765686708812726280) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145191) (lf 1044925280483213348) (lf 16175145191) (lf 16175145191)) (lf 3227955))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884139) (lf 1080966172667019322) (lf 130304812884139) (lf 130304812884139)) (node (lf 62128917192777) (lf 1098981672567603212) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 134153036005432) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7527046280383705464964) (lf 1080971123556745246) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915996995749) (lf 122608701145156) (lf 103915996995749) (lf 103915996995749)) (node (lf 1827037) (lf 103364025581588) (lf 1827037) (lf 1827037)) (lf 16846315707)) (node (node (lf 954862087049461892) (lf 112160789856286) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564859) (lf 129749620514896) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 104466222415934) (lf 1990887) (lf 1990887)) (lf 3326217)) (node (node (lf 99517413531813) (lf 113263388508236) (lf 99517413531813) (lf 99517413531813)) (node (lf 1044953874296258756) (lf 1098981672299167752) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040960235) (lf 1098968476817162276) (lf 16040960235) (lf 16040960235)) (lf 3293509))) (node (node (node (lf 2751602697) (lf 878294295977984016) (lf 2751602697) (lf 2751602697)) (node (lf 1564839) (lf 8855365006862502707272) (lf 1564839) (lf 1564839)) (node (lf 121510330671253) (lf 140748226936846) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852679219) (lf 1062953978281427006) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671497359) (lf 131954482479168) (lf 10671497359) (lf 10671497359)) (node (lf 12819259543) (lf 116011094540324) (lf 12819259543) (lf 12819259543)) (node (lf 6510321749) (lf 9003074038853966594068) (lf 6510321749) (lf 6510321749)) (lf 141304224653501)) (node (node (lf 1261056277933621256) (lf 131952670539816) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1614019) (lf 666607517010395144) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 140750643003460) (lf 7852564549) (lf 7852564549)) (lf 3326229)) (node (node (lf 1384615) (lf 138553498501216) (lf 1384615) (lf 1384615)) (node (lf 44535388872717) (lf 1152999579327774732) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016824881924623630630988) (lf 1062952877293404198) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3473749)))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 6641602578033813061672) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644900102929465414) (lf 846766899294666764) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298240007367613317292) (lf 1044938479052324906) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2885787659) (lf 1335360) (lf 2885787659) (lf 2885787659)) (node (lf 16174653585) (lf 950340894631034892) (lf 16174653585) (lf 16174653585)) (node (lf 1777863) (lf 1071934784022380558) (lf 1777863) (lf 1777863)) (node (lf 16443547861) (lf 140753461805166) (lf 16443547861) (lf 16443547861))) (node (node (lf 9731956877) (lf 138548129792016) (lf 9731956877) (lf 9731956877)) (node (lf 138001394393267) (lf 1062965521945559082) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843297) (lf 1044926383753330726) (lf 1843297) (lf 1843297)) (lf 9445881521099197104318)) (node (node (lf 105014166282383) (lf 123157382692916) (lf 105014166282383) (lf 105014166282383)) (node (lf 8412670170696942895236) (lf 738665111048454152) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040911015) (lf 9002776810074652622884) (lf 16040911015) (lf 16040911015)) (lf 3227943))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 7527082324569524437036) (lf 1417261) (lf 1417261)) (node (lf 53331750412361) (lf 882782497342423052) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485263) (lf 140750106279986) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 81000834017446539126980612) (lf 16107724912) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8929061900174174208146) (lf 1062965520469164052) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14564368585) (lf 738671706507608084) (lf 14564368585) (lf 14564368585)) (lf 17181769944)) (node (node (lf 7748434236364146507923) (lf 8855355968876922372112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139100905971885) (lf 14161510480) (lf 139100905971885) (lf 139100905971885)) (node (lf 876647) (lf 1044932980823097394) (lf 876647) (lf 876647)) (lf 3219847)) (node (node (lf 417827) (lf 14227767360) (lf 417827) (lf 417827)) (node (lf 99135754527527676485877828) (lf 103363220275208) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175145189) (lf 855787294299766820) (lf 16175145189) (lf 16175145189)) (lf 3350935))) (node (node (node (lf 2617319431) (lf 3539325) (lf 2617319431) (lf 2617319431)) (node (lf 15906218149) (lf 927851479636181056) (lf 15906218149) (lf 15906218149)) (node (lf 101553901283135817486237712) (lf 1153049057351761932) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1657386792527921232) (lf 140750239547448) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1171471) (lf 810740296400142376) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 129756533358700) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810587) (lf 1098959680723943444) (lf 1810587) (lf 1810587)) (lf 1711436586065756268)) (node (node (lf 10671546515) (lf 131951999451166) (lf 10671546515) (lf 10671546515)) (node (lf 17114325179) (lf 720652915320127496) (lf 17114325179) (lf 17114325179)) (node (lf 1925283) (lf 129754989854828) (lf 1925283) (lf 1925283)) (lf 3293453)) (node (node (lf 125906229436549) (lf 138552156323916) (lf 125906229436549) (lf 125906229436549)) (node (lf 1044953874296258696) (lf 882780299124572168) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16846282987) (lf 9003074047650059616292) (lf 16846282987) (lf 16846282987)) (lf 3424585))) (node (node (node (lf 79791760605864921497911300) (lf 900827137522073616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1958079) (lf 9371900864724097204300) (lf 1958079) (lf 1958079)) (node (lf 8117540287063797563540) (lf 1153011674090078222) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 1044942878306795588) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 1144026468625399884) (lf 13892706443) (lf 13892706443)) (node (lf 11946737814) (lf 122606553006116) (lf 11946737814) (lf 11946737814)) (node (lf 8389369941) (lf 801730904363253796) (lf 8389369941) (lf 8389369941)) (lf 9445872513900345131228)) (node (node (lf 3959676955) (lf 102266124582956) (lf 3959676955) (lf 3959676955)) (node (lf 46734412161093) (lf 765699906710355976) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 1062977066146562152) (lf 16443580645) (lf 16443580645)) (lf 3490073)) (node (node (lf 1384489) (lf 139654889193596) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947140) (lf 846758103201513484) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873069) (lf 1044926379995037734) (lf 132507057873069) (lf 132507057873069)) (lf 3359067))))) (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 57728185999399) (lf 6862963501421172195358) (lf 57728185999399) (lf 57728185999399)) (node (lf 121509793800333) (lf 87970325921804) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104396091597) (lf 801734195918815274) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 110510650499205) (lf 10940039198) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040419471) (lf 9298239993616737894484) (lf 16040419471) (lf 16040419471)) (node (lf 974937) (lf 1153014972625010702) (lf 974937) (lf 974937)) (node (lf 13724936101522781798452) (lf 129754989428816) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1187857) (lf 92368640737296) (lf 1187857) (lf 1187857)) (node (lf 3825639465) (lf 950352991003951142) (lf 3825639465) (lf 3825639465)) (node (lf 14832804045) (lf 90170691551268) (lf 14832804045) (lf 14832804045)) (lf 9445872510601273245884)) (node (node (lf 12550627467) (lf 116559775957036) (lf 12550627467) (lf 12550627467)) (node (lf 117111747322053) (lf 87970057682952) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 140753864228980) (lf 15906676901) (lf 15906676901)) (lf 3473695))) (node (node (node (lf 1597579) (lf 3244397) (lf 1597579) (lf 1597579)) (node (lf 10994520700901422022666) (lf 7600869298665473605672) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 131405532717255) (lf 846767998806310924) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826438324303) (lf 9003074050948594499626) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13624254603) (lf 13691805772) (lf 13624254603) (lf 13624254603)) (node (lf 11289668610479358230546) (lf 122608164110348) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 1826967) (lf 801728704534691860) (lf 1826967) (lf 1826967)) (node (lf 9298262528114529304756) (lf 1062957271447371844) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 9731940489) (lf 810727102059282448) (lf 9731940489) (lf 9731940489)) (node (lf 138001528610987) (lf 116010422566962) (lf 138001528610987) (lf 138001528610987)) (node (lf 141302345474209) (lf 103365502828586) (lf 141302345474209) (lf 141302345474209)) (lf 141304359002337)) (node (node (lf 8191210140077751713934) (lf 109963645616186) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15503794375) (lf 846767998537875464) (lf 15503794375) (lf 15503794375)) (node (lf 62129453998121) (lf 8560090981101837107236) (lf 62129453998121) (lf 62129453998121)) (lf 3195179))) (node (node (node (lf 11074084997) (lf 3277173) (lf 11074084997) (lf 11074084997)) (node (lf 11611234469) (lf 8855446056262632734764) (lf 11611234469) (lf 11611234469)) (node (lf 62127843434513) (lf 1098955282677432332) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114718415) (lf 1153055656971763762) (lf 17114718415) (lf 17114718415))) (node (node (lf 112711552835723) (lf 17046986878) (lf 112711552835723) (lf 112711552835723)) (node (lf 29140480991253) (lf 122606956314666) (lf 29140480991253) (lf 29140480991253)) (node (lf 761931) (lf 1153011674492731412) (lf 761931) (lf 761931)) (lf 17114833147)) (node (node (lf 10182981059645083369476) (lf 8855446040869469945872) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1135011022429913260) (lf 17181409363) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 106994141370981130044981282) (lf 104464342564920) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326211)) (node (node (lf 1351717) (lf 112163608428616) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485861384) (lf 140746615619592) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16175145129) (lf 1071960076413943844) (lf 16175145129) (lf 16175145129)) (lf 3506497))) (node (node (node (lf 13355786375) (lf 3506559) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 1144027563506122816) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728659) (lf 738678309348737038) (lf 1728659) (lf 1728659)) (node (lf 17248952559) (lf 17180524600) (lf 17248952559) (lf 17248952559))) (node (node (lf 9961593097067841052678) (lf 1144021519279570988) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 134702322458773) (lf 17181597856) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056403) (lf 1044938477575929876) (lf 2056403) (lf 2056403)) (lf 141304224768237)) (node (node (lf 3825393673) (lf 102265856147496) (lf 3825393673) (lf 3825393673)) (node (lf 17114325151) (lf 8707493781512778776584) (lf 17114325151) (lf 17114325151)) (node (lf 7315726437) (lf 1062953976402378814) (lf 7315726437) (lf 7315726437)) (lf 3293455)) (node (node (lf 8412526040113556504708) (lf 138552290541646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15772262603) (lf 1071931485487497224) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 103365233541158) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359055)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 7600959365160463040542) (lf 57727112224777) (lf 57727112224777)) (node (lf 990904631520952460) (lf 1044923083876270092) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 130307497500845) (lf 882798990016839722) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 900799099506311300) (lf 13087637548) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1417385) (lf 950352988990685192) (lf 1417385) (lf 1417385)) (node (lf 778263) (lf 1062927584633225230) (lf 778263) (lf 778263)) (node (lf 16980549875) (lf 1062977068025610344) (lf 16980549875) (lf 16980549875))) (node (node (lf 44531361882121) (lf 9664200720) (lf 44531361882121) (lf 44531361882121)) (node (lf 11585104751532957909018) (lf 950357389318963242) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778319) (lf 1098968479770247204) (lf 778319) (lf 778319)) (lf 14093884496544902398014)) (node (node (lf 10551960965571011592206) (lf 139649520484396) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111478853765) (lf 1098966279136378888) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 747687703466000420) (lf 7449944167) (lf 7449944167)) (lf 3195173))) (node (node (node (lf 1089541) (lf 3244399) (lf 1089541) (lf 1089541)) (node (lf 10994736881380117200906) (lf 900812289283194920) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071978770998050958) (lf 765688906225369100) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194347) (lf 1062947375842525234) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624500363) (lf 15033172003) (lf 13624500363) (lf 13624500363)) (node (lf 12550840499) (lf 1098994316951322636) (lf 12550840499) (lf 12550840499)) (node (lf 6510288981) (lf 87970862989332) (lf 6510288981) (lf 6510288981)) (node (lf 17248985305) (lf 1071986461069115472) (lf 17248985305) (lf 17248985305))) (node (node (lf 1204243) (lf 1143993478645547024) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029082) (lf 1099000916571226162) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9445746397716005191840) (lf 1062942981286101034) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 17249050865)) (node (node (lf 15033704606) (lf 123157785346106) (lf 15033704606) (lf 15033704606)) (node (lf 15503777927) (lf 1153012773199069192) (lf 15503777927) (lf 15503777927)) (node (lf 13282128667113555558440) (lf 1153019372147982372) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3326251))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 103915460059301) (lf 8855355988668131672116) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192781) (lf 1044938477039058956) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946257) (lf 127555966140472) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 112711552835717) (lf 900827138461597726) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864357) (lf 14966816928) (lf 64325255864357) (lf 64325255864357)) (node (lf 614427) (lf 846774596413046804) (lf 614427) (lf 614427)) (lf 17114816755)) (node (node (lf 116558232961156) (lf 102265185058846) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956091) (lf 1062965523690389572) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876163) (lf 129753110380600) (lf 1876163) (lf 1876163)) (lf 3211529)) (node (node (lf 88255274378863047984037892) (lf 131954818023496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668906181) (lf 1044938476770623496) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 1153029267752779812) (lf 7449976939) (lf 7449976939)) (lf 3195205))) (node (node (node (lf 7305658333200028598407) (lf 9664225296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1564843) (lf 8265060189303468556360) (lf 1564843) (lf 1564843)) (node (lf 102762089264516544363790356) (lf 882793497424855054) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248952553) (lf 140753326932024) (lf 17248952553) (lf 17248952553))) (node (node (lf 87420906365063) (lf 1008913531397734458) (lf 87420906365063) (lf 87420906365063)) (node (lf 1098977826827436180) (lf 1004400584444756004) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056347) (lf 140750106034196) (lf 2056347) (lf 2056347)) (lf 141304224719085)) (node (node (lf 1261056275651919880) (lf 113260972589096) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 175926223028280) (lf 639585919246123016) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852630117) (lf 1044942876427747396) (lf 7852630117) (lf 7852630117)) (lf 3457297)) (node (node (lf 10847144904496058220550) (lf 138552693194836) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8634004080183119200394) (lf 8781695088973470040072) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930605) (lf 140748628885542) (lf 68727060930605) (lf 68727060930605)) (lf 3539279)))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 1335429) (lf 1335429)) (node (lf 11342766217) (lf 8265069173412979130398) (lf 11342766217) (lf 11342766217)) (node (lf 1062970472097415308) (lf 140748226920460) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8855504637150434525356) (lf 855787294702420010) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 900812294115631236) (lf 12483584058) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1974441) (lf 116007604191240) (lf 1974441) (lf 1974441)) (node (lf 103367511432038938879508502) (lf 1071960074937548814) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980549861) (lf 1071986466303623276) (lf 16980549861) (lf 16980549861))) (node (node (lf 1225023080250834952) (lf 116557896908816) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 138001528627387) (lf 950363986388828202) (lf 138001528627387) (lf 138001528627387)) (node (lf 1827023) (lf 91270202982438) (lf 1827023) (lf 1827023)) (lf 141304358887615)) (node (node (lf 88521357615247) (lf 112162266251316) (lf 88521357615247) (lf 88521357615247)) (node (lf 8412670172896167502018) (lf 738665109437841416) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638257863) (lf 6567806592340562624548) (lf 15638257863) (lf 15638257863)) (lf 3326245))) (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (node (lf 12550758539) (lf 7822320299542938452008) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412365) (lf 8707664920497642422284) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735759) (lf 1062952878098710578) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 42334217707533) (lf 16107044899) (lf 42334217707533) (lf 42334217707533)) (node (lf 133603213615283) (lf 122606285127700) (lf 133603213615283) (lf 133603213615283)) (node (lf 794713) (lf 140748226986004) (lf 794713) (lf 794713)) (lf 17181868264)) (node (node (lf 12013707411) (lf 9298059812248247402512) (lf 12013707411) (lf 12013707411)) (node (lf 103916399665325) (lf 134154579509304) (lf 103916399665325) (lf 103916399665325)) (node (lf 876645) (lf 97867272749106) (lf 876645) (lf 876645)) (lf 1157564759124345056)) (node (node (lf 303139) (lf 13422362688) (lf 303139) (lf 303139)) (node (lf 44535120437257) (lf 846774595607740424) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 1062939679261130788) (lf 15638257865) (lf 15638257865)) (lf 3277107))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125901) (lf 7822338323837052616762) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750363153) (lf 140750105968652) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577312605488510992464) (lf 17181409336) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 918828891648401546) (lf 1134996726899245086) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 103915996995733) (lf 14161281104) (lf 103915996995733) (lf 103915996995733)) (node (lf 1810643) (lf 81369229623316) (lf 1810643) (lf 1810643)) (lf 16846250171)) (node (node (lf 116560313360516) (lf 113260301500446) (lf 116560313360516) (lf 116560313360516)) (node (lf 12819325087) (lf 129756532932688) (lf 12819325087) (lf 12819325087)) (node (lf 1892547) (lf 107764757299268) (lf 1892547) (lf 1892547)) (lf 3178765)) (node (node (lf 99517145063557) (lf 116561923440716) (lf 99517145063557) (lf 99517145063557)) (node (lf 972888033719779464) (lf 140750105935880) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16846266603) (lf 140748494864420) (lf 16846266603) (lf 16846266603)) (lf 3342661))) (node (node (node (lf 4899086345) (lf 878300893047848976) (lf 4899086345) (lf 4899086345)) (node (lf 1368207) (lf 8855446071655795523656) (lf 1368207) (lf 1368207)) (node (lf 134705007206549) (lf 6567779558648170446862) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662515) (lf 1098982775300456510) (lf 16443662515) (lf 16443662515))) (node (node (lf 113810124972175) (lf 138551552344128) (lf 113810124972175) (lf 113810124972175)) (node (lf 12013854871) (lf 122608164306980) (lf 12013854871) (lf 12013854871)) (node (lf 6510321741) (lf 1153055654958497812) (lf 6510321741) (lf 6510321741)) (lf 141304224522429)) (node (node (lf 1269787) (lf 138549740404776) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 8559955857719852957704) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 129753110380624) (lf 7852564517) (lf 7852564517)) (lf 3375385)) (node (node (lf 15503532199) (lf 139653010145376) (lf 15503532199) (lf 15503532199)) (node (lf 51132727140365) (lf 720657313635139596) (lf 51132727140365) (lf 51132727140365)) (node (lf 110016382146554406048989228) (lf 1071960076548161574) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3490133)))) (node (node (node (node (lf 1335431) (lf 3228009) (lf 1335431) (lf 1335431)) (node (lf 128104447385737) (lf 6862963506918730334248) (lf 128104447385737) (lf 128104447385737)) (node (lf 100948774286038799349235726) (lf 7231862344203410636812) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 1062952877561839658) (lf 1957999) (lf 1957999))) (node (node (lf 2885804043) (lf 1597504) (lf 2885804043) (lf 2885804043)) (node (lf 16174620817) (lf 122606285062156) (lf 16174620817) (lf 16174620817)) (node (lf 1777815) (lf 1153051256509267982) (lf 1777815) (lf 1777815)) (node (lf 16443547829) (lf 140753864458356) (lf 16443547829) (lf 16443547829))) (node (node (lf 88520417992841) (lf 139647641436176) (lf 88520417992841) (lf 88520417992841)) (node (lf 103916399583387) (lf 1071972721200316458) (lf 103916399583387) (lf 103916399583387)) (node (lf 12986944728738600517712) (lf 1062940782262845478) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1153061708313116862)) (node (node (lf 8191075032088930599054) (lf 131953475846196) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670172895966150788) (lf 8560027915313891016712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 801730897383931940) (lf 15503777959) (lf 15503777959)) (lf 3260711))) (node (node (node (lf 4630683653) (lf 3506545) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 9371783753541599313964) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434569) (lf 76971183112204) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114718443) (lf 9002893911361545863218) (lf 17114718443) (lf 17114718443))) (node (node (lf 9887797121270329483274) (lf 16912449571) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1482805) (lf 116009483894820) (lf 1482805) (lf 1482805)) (node (lf 1777877) (lf 846766899831537684) (lf 1777877) (lf 1777877)) (lf 2056315)) (node (node (lf 1220629) (lf 9298077826646756917264) (lf 1220629) (lf 1220629)) (node (lf 103916332548268) (lf 14966816848) (lf 103916332548268) (lf 103916332548268)) (node (lf 942183) (lf 1062947379332612146) (lf 942183) (lf 942183)) (lf 3227907)) (node (node (lf 1351843) (lf 15033172032) (lf 1351843) (lf 1351843)) (node (lf 99135164195684672269221896) (lf 855758700152291336) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241481) (lf 882808892064038948) (lf 15638241481) (lf 15638241481)) (lf 3375425))) (node (node (node (lf 2617368583) (lf 3359103) (lf 2617368583) (lf 2617368583)) (node (lf 12684992653) (lf 1008916274136809536) (lf 12684992653) (lf 12684992653)) (node (lf 696403) (lf 9003074034455920082956) (lf 696403) (lf 696403)) (node (lf 132507192107241) (lf 1062957271447273528) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 43432789811215) (lf 878304193193394216) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702322573461) (lf 129757338665068) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827019) (lf 140747420925972) (lf 1827019) (lf 1827019)) (lf 1711436586065756252)) (node (node (lf 1237139) (lf 138549069316126) (lf 1237139) (lf 1237139)) (node (lf 140200551866527) (lf 630578718380752904) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990851) (lf 130854501482606) (lf 1990851) (lf 1990851)) (lf 3326221)) (node (node (lf 6641602578041397330052) (lf 139651667968076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1044953874296242312) (lf 9002893888271801679880) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040943819) (lf 1153051257985663012) (lf 16040943819) (lf 16040943819)) (lf 3457353))) (node (node (node (lf 92918464454791) (lf 918841536031588368) (lf 92918464454791) (lf 92918464454791)) (node (lf 1958031) (lf 8855446073854818779212) (lf 1958031) (lf 1958031)) (node (lf 9003002018649834406036) (lf 846767998940528654) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329415253) (lf 1062957276816310340) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671480967) (lf 1144030866671910996) (lf 10671480967) (lf 10671480967)) (node (lf 12752044182) (lf 1062972118612672548) (lf 12752044182) (lf 12752044182)) (node (lf 8389369933) (lf 90170691354660) (lf 8389369933) (lf 8389369933)) (lf 9445872513900345131196)) (node (node (lf 10671579283) (lf 11543248940) (lf 10671579283) (lf 10671579283)) (node (lf 55530505183301) (lf 801728703729385480) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638241477) (lf 1099005863165591656) (lf 15638241477) (lf 15638241477)) (lf 3522841)) (node (node (lf 31338833174565) (lf 6641584558137745408030) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886871749) (lf 8707529812508821061644) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 140748629082150) (lf 139104127639757) (lf 139104127639757)) (lf 3391835))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 9371720695450234617886) (lf 57727112241161) (lf 57727112241161)) (node (lf 130305886822541) (lf 103364831576076) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057627309) (lf 8707664936990316838954) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 110512261111941) (lf 13087522846) (lf 110512261111941) (lf 110512261111941)) (node (lf 16040386703) (lf 9298240000213807661152) (lf 16040386703) (lf 16040386703)) (node (lf 729111) (lf 9002812826777043746830) (lf 729111) (lf 729111)) (node (lf 13724904574675183108148) (lf 130854501072976) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9346855575561) (lf 94567664025616) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362543145) (lf 116011094556710) (lf 4362543145) (lf 4362543145)) (node (lf 16980353237) (lf 1044925284241702948) (lf 16980353237) (lf 16980353237)) (lf 2089087)) (node (node (lf 837756402512576650) (lf 123156845821996) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125907840344261) (lf 1044923083607834632) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 6567788577942053109796) (lf 16443547845) (lf 16443547845)) (lf 3490079))) (node (node (node (lf 1335443) (lf 3309933) (lf 1335443) (lf 1335443)) (node (lf 10994736881380184383522) (lf 9371756729744811786280) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 131405532684431) (lf 747674509326467084) (lf 131405532684431) (lf 131405532684431)) (node (lf 13503521126143666995278) (lf 1153051258388316202) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10403045515) (lf 13826023502) (lf 10403045515) (lf 10403045515)) (node (lf 11289920815357093109794) (lf 950367282910494732) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 1630359) (lf 87970862792724) (lf 1630359) (lf 1630359)) (node (lf 8523800691) (lf 140750642348100) (lf 8523800691) (lf 8523800691))) (node (node (lf 10805715085) (lf 7600896307069098344464) (lf 10805715085) (lf 10805715085)) (node (lf 102816351084699) (lf 122607492333618) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345441441) (lf 882798996190953514) (lf 141302345441441) (lf 141302345441441)) (lf 17249067249)) (node (node (lf 123705863954577) (lf 112162668904506) (lf 123705863954577) (lf 123705863954577)) (node (lf 13490512007) (lf 747672310303211528) (lf 13490512007) (lf 13490512007)) (node (lf 13282160193960349040712) (lf 8707664933691781955620) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3244331))) (node (node (node (lf 13221568645) (lf 3342709) (lf 13221568645) (lf 13221568645)) (node (lf 12684992683) (lf 954862082686713908) (lf 12684992683) (lf 12684992683)) (node (lf 53331750395977) (lf 855787292689154060) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762366017742) (lf 104466221613112) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 95117487743109) (lf 17047249022) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987412517) (lf 122607493185586) (lf 64324987412517) (lf 64324987412517)) (node (lf 1007709) (lf 846767999343181844) (lf 1007709) (lf 1007709)) (lf 16980599027)) (node (node (lf 117110136283283) (lf 92369580261406) (lf 117110136283283) (lf 117110136283283)) (node (lf 138551150149804) (lf 17181597884) (lf 138551150149804) (lf 138551150149804)) (node (lf 1892581) (lf 107762877497400) (lf 1892581) (lf 1892581)) (lf 3350935)) (node (node (lf 29140078370853) (lf 113263120072776) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147973) (lf 855787292420718600) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638012073) (lf 1098981674178215972) (lf 15638012073) (lf 15638012073)) (lf 3522881))) (node (node (node (lf 10134610055) (lf 3539327) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884109) (lf 1080987063388209216) (lf 130304812884109) (lf 130304812884109)) (node (lf 1744981) (lf 747685508603494414) (lf 1744981) (lf 1744981)) (node (lf 141303419347177) (lf 1062977062656868408) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 87420906365067) (lf 1135014320561684532) (lf 87420906365067) (lf 87420906365067)) (node (lf 846776247694688404) (lf 17181696160) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728667) (lf 1062952876085444628) (lf 1728667) (lf 1728667)) (lf 141304224768189)) (node (node (lf 3825377289) (lf 11274813480) (lf 3825377289) (lf 3825377289)) (node (lf 175926223028280) (lf 1152998479547695112) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852597349) (lf 1071961175657136190) (lf 7852597349) (lf 7852597349)) (lf 3326223)) (node (node (lf 1368103) (lf 139651802185806) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 1098953083654373384) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 91264834273318) (lf 1941613) (lf 1941613)) (lf 3408207)))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (node (lf 57728185999369) (lf 8265042151815214858270) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062962225558880396) (lf 1062937482385784844) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127393965) (lf 1044928579018096682) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7379454313395251101828) (lf 12080930868) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1417361) (lf 116011094310920) (lf 1417361) (lf 1417361)) (node (lf 974919) (lf 882808890587643918) (lf 974919) (lf 974919)) (node (lf 16443662549) (lf 1071984267280367720) (lf 16443662549) (lf 16443662549))) (node (node (lf 1224988445433233416) (lf 109960827043856) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 105016045559987) (lf 116009885696042) (lf 105016045559987) (lf 105016045559987)) (node (lf 1040479) (lf 140748495519780) (lf 1040479) (lf 1040479)) (lf 14093884496544365527102)) (node (node (lf 10551960982613777399830) (lf 102266661453876) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125907571875973) (lf 140748226887688) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 8560036937906308562980) (lf 7047274535) (lf 7047274535)) (lf 3227941))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 12550774955) (lf 927833887450071080) (lf 12550774955) (lf 12550774955)) (node (lf 1071978770998018190) (lf 846770197829599244) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140203907735783) (lf 1098976173398360114) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7453250302387237781643) (lf 15033720928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 122606285078542) (lf 12148170899) (lf 12148170899)) (node (lf 5973385289) (lf 1044923084413141012) (lf 5973385289) (lf 5973385289)) (node (lf 16443580633) (lf 140753326932048) (lf 16443580633) (lf 16443580633))) (node (node (lf 3422724115) (lf 7527172381168909221904) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150619963546) (lf 14161510456) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564941984) (lf 1071950180540858410) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17249050849)) (node (node (lf 123156108132496) (lf 131953878499386) (lf 123156108132496) (lf 123156108132496)) (node (lf 8486430125394151096454) (lf 765686707202113544) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282160193960348811304) (lf 103365099323428) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3162419))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 95119232770189) (lf 9371900851529957670964) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750395921) (lf 1062952875548573708) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856913489) (lf 129754989428792) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 774698310208405636) (lf 918841536971112478) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64325255864341) (lf 122608298491966) (lf 64325255864341) (lf 64325255864341)) (node (lf 1007643) (lf 8707664924895688933396) (lf 1007643) (lf 1007643)) (lf 17114816747)) (node (node (lf 116560313360530) (lf 10603724830) (lf 116560313360530) (lf 116560313360530)) (node (lf 69823350956063) (lf 1099000917779185732) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876131) (lf 134151156957240) (lf 1876131) (lf 1876131)) (lf 3227913)) (node (node (lf 88255274414891845003001860) (lf 138551887888456) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128106595131529) (lf 1062952875280138248) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 1044925280483409956) (lf 7315742763) (lf 7315742763)) (lf 3227973))) (node (node (node (lf 1122313) (lf 13087408144) (lf 1122313) (lf 1122313)) (node (lf 1400975) (lf 8855355999663247949896) (lf 1400975) (lf 1400975)) (node (lf 102762974726248130400632852) (lf 87970460336142) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731837160) (lf 140753863868472) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956871) (lf 1080971125435793466) (lf 9731956871) (lf 9731956871)) (node (lf 1098981675319459988) (lf 116009483042852) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9224371956932425629850) (lf 1098959680724140052) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304224719037)) (node (node (lf 1261056277933637652) (lf 116559507521576) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 21475369016) (lf 720657313366704136) (lf 21475369016) (lf 21475369016)) (node (lf 7315693637) (lf 1062957274937262148) (lf 7315693637) (lf 7315693637)) (lf 3490065)) (node (node (lf 10847144904496058220550) (lf 139652204838996) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1679437) (lf 639588116658765836) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 103365233737766) (lf 62129722466349) (lf 62129722466349)) (lf 3244369)))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 1597573) (lf 1597573)) (node (lf 15637749927) (lf 8855364983772758523934) (lf 15637749927) (lf 15637749927)) (node (lf 1695823) (lf 6567779557548658819084) (lf 1695823) (lf 1695823)) (node (lf 9298240007368015970476) (lf 882808892466692138) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1138699) (lf 12482797626) (lf 1138699) (lf 1138699)) (node (lf 1974417) (lf 122604673957896) (lf 1974417) (lf 1974417)) (node (lf 1777875) (lf 1098981672701820942) (lf 1777875) (lf 1777875)) (node (lf 16980549845) (lf 1099008064067895404) (lf 16980549845) (lf 16980549845))) (node (node (lf 79724190736521) (lf 123154966773776) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916399648939) (lf 950367284923760682) (lf 103916399648939) (lf 103916399648939)) (node (lf 2089183) (lf 103365234393126) (lf 2089183) (lf 2089183)) (lf 1153061709118554334)) (node (node (lf 105014166282395) (lf 113261777895476) (lf 105014166282395) (lf 105014166282395)) (node (lf 7822338331541218279556) (lf 846766899026231304) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257831) (lf 765702100364902436) (lf 15638257831) (lf 15638257831)) (lf 3162407))) (node (node (node (lf 2483134469) (lf 3441009) (lf 2483134469) (lf 2483134469)) (node (lf 15772115115) (lf 7822338313941447966760) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434573) (lf 9002812825677532119052) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114734831) (lf 1071960077353467954) (lf 17114734831) (lf 17114734831))) (node (node (lf 9887652990688889487364) (lf 16107462768) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550824083) (lf 950352989795991572) (lf 12550824083) (lf 12550824083)) (node (lf 729161) (lf 6272631656766815633428) (lf 729161) (lf 729161)) (lf 17181868248)) (node (node (lf 12013723795) (lf 7600977371862391160848) (lf 12013723795) (lf 12013723795)) (node (lf 139100906021045) (lf 134155384815672) (lf 139100906021045) (lf 139100906021045)) (node (lf 942181) (lf 103366039699506) (lf 942181) (lf 942181)) (lf 3187075)) (node (node (lf 319523) (lf 13690830912) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 801715505831755784) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257833) (lf 1098968476816965668) (lf 15638257833) (lf 15638257833)) (lf 3309875))) (node (node (node (lf 1105927) (lf 3473789) (lf 1105927) (lf 1105927)) (node (lf 12684992677) (lf 9371873833230728282170) (lf 12684992677) (lf 12684992677)) (node (lf 62127843385361) (lf 1153029266142167052) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792662171728) (lf 104458973855800) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 918828891447050372) (lf 1135014319085289502) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702859460787) (lf 14966587472) (lf 134702859460787) (lf 134702859460787)) (node (lf 1810635) (lf 1062930883168108564) (lf 1810635) (lf 1810635)) (lf 2072701)) (node (node (lf 1237015) (lf 116558836432926) (lf 1237015) (lf 1237015)) (node (lf 17114325179) (lf 1099008065611399276) (lf 17114325179) (lf 17114325179)) (node (lf 1990891) (lf 12617777232) (lf 1990891) (lf 1990891)) (lf 3195149)) (node (node (lf 99517413499013) (lf 123158993305676) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044945627757707400) (lf 855758701360300040) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726091) (lf 8707908128071660404772) (lf 15906726091) (lf 15906726091)) (lf 3375433))) (node (node (node (lf 40134926016521) (lf 878304191582781456) (lf 40134926016521) (lf 40134926016521)) (node (lf 1958055) (lf 8265069198701746569292) (lf 1958055) (lf 1958055)) (node (lf 134704470204565) (lf 846766899428884494) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315699) (lf 140750240579646) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892722831) (lf 1135017070347386952) (lf 13892722831) (lf 13892722831)) (node (lf 12752142502) (lf 1004407181514620964) (lf 12752142502) (lf 12752142502)) (node (lf 8389402717) (lf 747687708834709540) (lf 8389402717) (lf 8389402717)) (lf 139104664527037)) (node (node (lf 2080595987) (lf 139649252048936) (lf 2080595987) (lf 2080595987)) (node (lf 1663171) (lf 738678308946083848) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 130852622024784) (lf 6778560549) (lf 6778560549)) (lf 3408153)) (node (node (lf 1368199) (lf 138554572243056) (lf 1368199) (lf 1368199)) (node (lf 59928820162573) (lf 6051198665889813790732) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824868412175078228012) (lf 1098981674312433702) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3539285)))) (node (node (node (node (lf 1597575) (lf 3309929) (lf 1597575) (lf 1597575)) (node (lf 15637749897) (lf 774711499179786280) (lf 15637749897) (lf 15637749897)) (node (lf 100949364644900102929465358) (lf 738667310071709708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574827) (lf 1071960076816597034) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9597722763) (lf 13423370312) (lf 9597722763) (lf 9597722763)) (node (lf 131952939434128) (lf 950352989259120652) (lf 131952939434128) (lf 131952939434128)) (node (lf 1728711) (lf 738678309751390228) (lf 1728711) (lf 1728711)) (node (lf 16443416757) (lf 1153029269497610302) (lf 16443416757) (lf 16443416757))) (node (node (lf 9731956873) (lf 756683906530738192) (lf 9731956873) (lf 9731956873)) (node (lf 138001394393259) (lf 1098994318964588586) (lf 138001394393259) (lf 138001394393259)) (node (lf 12986944728738600517712) (lf 1098969579281874982) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1148555359906676926)) (node (node (lf 8191210140627843104918) (lf 138550545711156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 8781388844198808289288) (lf 1630279) (lf 1630279)) (node (lf 1071984270166769830) (lf 846774597486788644) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3539313) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964965) (lf 7527172396562072010796) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523123217) (lf 1044912086343680012) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203773452495) (lf 1098976173398556722) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9887797121270128132100) (lf 16912769148) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339638579237) (lf 122606553661476) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101272265) (lf 738671708118220820) (lf 15101272265) (lf 15101272265)) (lf 8523849851)) (node (node (lf 5704425491) (lf 8265069165716397735952) (lf 5704425491) (lf 5704425491)) (node (lf 1135011022429913260) (lf 129756533588076) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 942187) (lf 1098976176351641650) (lf 942187) (lf 942187)) (lf 3252619)) (node (node (lf 1368227) (lf 16107044928) (lf 1368227) (lf 1368227)) (node (lf 99135754491495030974873608) (lf 74772159856648) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638241449) (lf 103365099520036) (lf 15638241449) (lf 15638241449)) (lf 3408193))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 15906349229) (lf 1080973869248479296) (lf 15906349229) (lf 15906349229)) (node (lf 1745107) (lf 1153051256375050252) (lf 1745107) (lf 1745107)) (node (lf 141303419363565) (lf 127550328799288) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9961376916589078724614) (lf 900827139132686376) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 103915996881045) (lf 130856850292846) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056415) (lf 855787293226024980) (lf 2056415) (lf 2056415)) (lf 1711436586065690716)) (node (node (lf 10671546503) (lf 139648580960286) (lf 10671546503) (lf 10671546503)) (node (lf 1564831) (lf 846753704886501384) (lf 1564831) (lf 1564831)) (node (lf 1597603) (lf 134153036365940) (lf 1597603) (lf 1597603)) (lf 3162383)) (node (node (lf 8412526040113757855906) (lf 116562057658446) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663051) (lf 1153029265873731592) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1153055656032239652) (lf 16040943787) (lf 16040943787)) (lf 3490121))) (node (node (node (lf 110510650499207) (lf 1008913528579162128) (lf 110510650499207) (lf 110510650499207)) (node (lf 11476983951) (lf 9298167931624653324364) (lf 11476983951) (lf 11476983951)) (node (lf 9002984002601856041108) (lf 747675608838094862) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329415221) (lf 1071964476071067716) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13892706439) (lf 1144046259834699888) (lf 13892706439) (lf 13892706439)) (node (lf 104465551376534) (lf 1071979317867429924) (lf 104465551376534) (lf 104465551376534)) (node (lf 15101305045) (lf 103365100175396) (lf 15101305045) (lf 15101305045)) (lf 9445872513900345000124)) (node (node (lf 10671579275) (lf 109962706092076) (lf 10671579275) (lf 10671579275)) (node (lf 97926681079912863791333380) (lf 87970057486344) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 1099008062188847212) (lf 15638241445) (lf 15638241445)) (lf 3359007)) (node (node (lf 22542605918217) (lf 6862945487022662680606) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 738678309214519308) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639725) (lf 8707908129171172032550) (lf 139104127639725) (lf 139104127639725)) (lf 3490139))))) (node (node (node (node (node (lf 548869) (lf 3473761) (lf 548869) (lf 548869)) (node (lf 31338833158153) (lf 810734798640676894) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306960629901) (lf 882793497290637324) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590605) (lf 9002812842170206535722) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 110512261177481) (lf 13087604776) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040583311) (lf 9372026976508780085344) (lf 16040583311) (lf 16040583311)) (node (lf 680007) (lf 103363622928398) (lf 680007) (lf 680007)) (node (lf 112434676543674628493180980) (lf 134153036005456) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 44531361898509) (lf 98965710602256) (lf 44531361898509) (lf 44531361898509)) (node (lf 1531963) (lf 122608164323366) (lf 1531963) (lf 1531963)) (node (lf 16980353229) (lf 1062939682751217700) (lf 16980353229) (lf 16980353229)) (lf 69826975227967)) (node (node (lf 1302559) (lf 131952938975276) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 1062937482117349384) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 747687701855387684) (lf 16443547813) (lf 16443547813)) (lf 3522847))) (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (node (lf 10994736873683535806474) (lf 837761893963087912) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1071978770998051014) (lf 1153012773467504652) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140203907735787) (lf 103366038847538) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11476787339) (lf 14228414548) (lf 11476787339) (lf 11476787339)) (node (lf 11289920812058490978322) (lf 116007872626700) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 999917878626533526) (lf 103364831641620) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 8523800679) (lf 1153051260133146692) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715081) (lf 900799095143661584) (lf 10805715081) (lf 10805715081)) (node (lf 7010609527555859234970) (lf 1062965522482430002) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564942040) (lf 93469226434602) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 17249067233)) (node (node (lf 10805821584) (lf 113262180548666) (lf 10805821584) (lf 10805821584)) (node (lf 15503843527) (lf 8560036922513145774088) (lf 15503843527) (lf 15503843527)) (node (lf 13282160193960349040680) (lf 8781451909986754379812) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3260715))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 11611234445) (lf 1008905279020466228) (lf 11611234445) (lf 11611234445)) (node (lf 62127843418185) (lf 882808890453426188) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 107764756545592) (lf 1974385) (lf 1974385))) (node (node (lf 112709673787525) (lf 878296495940796446) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987412501) (lf 14966587448) (lf 64324987412501) (lf 64324987412501)) (node (lf 761883) (lf 846770198366470164) (lf 761883) (lf 761883)) (lf 16980599019)) (node (node (lf 117110136283269) (lf 94568603549726) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564735) (lf 17181696188) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 10738073656) (lf 1925349) (lf 1925349)) (lf 3547567)) (node (node (lf 88253503491431971867082756) (lf 116561655005256) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 110514274869385) (lf 882808890184990728) (lf 110514274869385) (lf 110514274869385)) (node (lf 8855486620552901755048) (lf 140750106165284) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 9663963152) (lf 13355835527) (lf 13355835527)) (node (lf 8707709974640019669132) (lf 1135039055815114816) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327135043605) (lf 765699907113009166) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175177961) (lf 1071986461069115448) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956875) (lf 900827140340645946) (lf 9731956875) (lf 9731956875)) (node (lf 1098981675319574692) (lf 950352990869733412) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056395) (lf 1071960075340202004) (lf 2056395) (lf 2056395)) (lf 139105067245805)) (node (node (lf 5973155849) (lf 109962437656616) (lf 5973155849) (lf 5973155849)) (node (lf 175926223028280) (lf 720654014831771656) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047258181) (lf 140750240350270) (lf 7047258181) (lf 7047258181)) (lf 3375377)) (node (node (lf 1324080283297005574) (lf 123159530176596) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 15772278987) (lf 140746615816200) (lf 15772278987) (lf 15772278987)) (node (lf 62129722662989) (lf 1044926379994841126) (lf 62129722662989) (lf 62129722662989)) (lf 3440975)))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 8855337962174994251806) (lf 11342766245) (lf 11342766245)) (node (lf 1062970472097464460) (lf 1071944681640542220) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368016167116) (lf 1062942977796014122) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 900812293645844612) (lf 13087703092) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1974445) (lf 122608164077576) (lf 1974445) (lf 1974445)) (node (lf 581655) (lf 103363623125006) (lf 581655) (lf 581655)) (node (lf 16443662517) (lf 1099005865044639848) (lf 16443662517) (lf 16443662517))) (node (node (lf 1225023080250851340) (lf 112159850332176) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 105016045559979) (lf 116011094589482) (lf 105016045559979) (lf 105016045559979)) (node (lf 778271) (lf 765703206855852070) (lf 778271) (lf 778271)) (lf 14093884494345342271550)) (node (node (lf 10551960982613777399822) (lf 12080119860) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377247941) (lf 6125057697579801018376) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927719) (lf 8781397866791225835556) (lf 7449927719) (lf 7449927719)) (lf 3260709))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (node (lf 11611234443) (lf 1008898681950699560) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092016033906830) (lf 9002776796880513089548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192058063) (lf 140749434191922) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1155085) (lf 15033172035) (lf 1155085) (lf 1155085)) (node (lf 16308936883) (lf 950352989393338382) (lf 16308936883) (lf 16308936883)) (node (lf 729173) (lf 1062937482922655764) (lf 729173) (lf 729173)) (node (lf 17248887001) (lf 140753461166160) (lf 17248887001) (lf 17248887001))) (node (node (lf 10134659219) (lf 7822320286348798918672) (lf 10134659219) (lf 10134659219)) (node (lf 9224218816401005428890) (lf 14160625720) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1153045214564909216) (lf 1098971778305130538) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 141304224686305)) (node (node (lf 123156108132496) (lf 138550948364346) (lf 123156108132496) (lf 123156108132496)) (node (lf 1646665) (lf 846770197561163784) (lf 1646665) (lf 1646665)) (node (lf 13282160193960214593576) (lf 90165322645540) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3195187))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125925) (lf 927843783054721082) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843418129) (lf 1071960074803331084) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722695761) (lf 130854501072952) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 918813498284261508) (lf 954870333990141982) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64324987297813) (lf 116011631378500) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608356753915930) (lf 9002812830075578630164) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114816699)) (node (node (lf 954862087049461892) (lf 109961766567966) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823216705567) (lf 127557509644368) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925351) (lf 17181179960) (lf 1925351) (lf 1925351)) (lf 3293449)) (node (node (lf 88255274414894044026257412) (lf 139651399532616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128107668906121) (lf 1071960074534895624) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960491) (lf 1062939679261327396) (lf 7449960491) (lf 7449960491)) (lf 3260741))) (node (node (node (lf 2751537159) (lf 878288798419763216) (lf 2751537159) (lf 2751537159)) (node (lf 1958059) (lf 8265069196502723313736) (lf 1958059) (lf 1958059)) (node (lf 134704738771141) (lf 1098966279539032078) (lf 134704738771141) (lf 134704738771141)) (node (lf 1990771) (lf 104466221760574) (lf 1990771) (lf 1990771))) (node (node (lf 113809185431687) (lf 1144021520219095098) (lf 113809185431687) (lf 113809185431687)) (node (lf 12819259559) (lf 122606552809508) (lf 12819259559) (lf 12819259559)) (node (lf 1810525) (lf 140747421122580) (lf 1810525) (lf 1810525)) (lf 141304224653533)) (node (node (lf 1261056277933637640) (lf 123156577386536) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 565315) (lf 846758102933078024) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1098986071956291652) (lf 7315693605) (lf 7315693605)) (lf 3522833)) (node (node (lf 1324114368157466630) (lf 131956428636256) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 59928820162629) (lf 846754804666581004) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 1044938478783889446) (lf 68726792233005) (lf 68726792233005)) (lf 3391829)))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 1138823) (lf 1138823)) (node (lf 11342749833) (lf 8855446048566051340318) (lf 11342749833) (lf 11342749833)) (node (lf 61028331806735) (lf 738667308461096972) (lf 61028331806735) (lf 61028331806735)) (node (lf 9298226494919463764140) (lf 103365502173226) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1006739467) (lf 13087752250) (lf 1006739467) (lf 1006739467)) (node (lf 11611218065) (lf 140751649439752) (lf 11611218065) (lf 11611218065)) (node (lf 1827033) (lf 140750105985038) (lf 1827033) (lf 1827033)) (node (lf 16980549813) (lf 140753327587436) (lf 16980549813) (lf 16980549813))) (node (node (lf 88520417992845) (lf 131951059927056) (lf 88520417992845) (lf 88520417992845)) (node (lf 103916399648923) (lf 1044951123436044330) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826975) (lf 882796797167697958) (lf 1826975) (lf 1826975)) (lf 1153061709118423230)) (node (node (lf 88521357582479) (lf 116560312827956) (lf 88521357582479) (lf 88521357582479)) (node (lf 8412634141899923931268) (lf 7231862342004387381256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911047) (lf 846770199440212004) (lf 16040911047) (lf 16040911047)) (lf 3211559))) (node (node (node (lf 4630618117) (lf 3457393) (lf 4630618117) (lf 4630618117)) (node (lf 8633913990596238000266) (lf 810742495222071340) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535523155985) (lf 103363488710668) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194319) (lf 1098981675117740082) (lf 16175194319) (lf 16175194319))) (node (node (lf 9887797105876965343236) (lf 16107044931) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16308986035) (lf 116011094409236) (lf 16308986035) (lf 16308986035)) (node (lf 15101272277) (lf 6567779561946705330196) (lf 15101272277) (lf 15101272277)) (lf 16376463576)) (node (node (lf 12013756563) (lf 8265060158517142978576) (lf 12013756563) (lf 12013756563)) (node (lf 139100906021037) (lf 116011631607876) (lf 139100906021037) (lf 139100906021037)) (node (lf 827459) (lf 882803394237464626) (lf 827459) (lf 827459)) (lf 3195139)) (node (node (lf 352291) (lf 13825065024) (lf 352291) (lf 352291)) (node (lf 57729796874249) (lf 9002812823478508863496) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608430249) (lf 140748494667812) (lf 128108608430249) (lf 128108608430249)) (lf 3359035))) (node (node (node (lf 1006706695) (lf 3506557) (lf 1006706695) (lf 1006706695)) (node (lf 11611185293) (lf 8855446063959214129210) (lf 11611185293) (lf 11611185293)) (node (lf 62128917192721) (lf 140746884251660) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792662138960) (lf 1062953972912341048) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 918828891648401540) (lf 1144021518340046878) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 99517816152213) (lf 127558315409512) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056413) (lf 1071938082557067284) (lf 2056413) (lf 2056413)) (lf 14020088513050675347548)) (node (node (lf 253975) (lf 123155906297886) (lf 253975) (lf 253975)) (node (lf 12819325087) (lf 1099008066416705644) (lf 12819325087) (lf 12819325087)) (node (lf 1925315) (lf 127555966599272) (lf 1925315) (lf 1925315)) (lf 3244301)) (node (node (lf 125906229502117) (lf 131955086458956) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560262138234951729288) (lf 1153025967338799112) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726059) (lf 8781695104366632828964) (lf 15906726059) (lf 15906726059)) (lf 3408201))) (node (node (node (lf 4899282953) (lf 107212047908880) (lf 4899282953) (lf 4899282953)) (node (lf 1564815) (lf 8855365009061525962828) (lf 1564815) (lf 1564815)) (node (lf 9003002018649834406084) (lf 738668409583337486) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1126034063570387122) (lf 107764756643908) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 10671480971) (lf 1144024269602144328) (lf 10671480971) (lf 10671480971)) (node (lf 12752142486) (lf 116009483239460) (lf 12752142486) (lf 12752142486)) (node (lf 6241820749) (lf 765702107344224292) (lf 6241820749) (lf 6241820749)) (lf 139104127525053)) (node (node (lf 2080595979) (lf 98967589650476) (lf 2080595979) (lf 2080595979)) (node (lf 1613893) (lf 747685508200841224) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 134151156957264) (lf 15906709733) (lf 15906709733)) (lf 3424537)) (node (node (lf 1892519) (lf 139654083887216) (lf 1892519) (lf 1892519)) (node (lf 59928551661581) (lf 666609714423037964) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091627) (lf 140750106181670) (lf 139104396091627) (lf 139104396091627)) (lf 3490135)))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 1044928033423917192) (lf 9371720700947792756776) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929432590) (lf 9002749775282748817420) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574823) (lf 1098981674580869162) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10403029131) (lf 13690830883) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 950357387305697292) (lf 1466419) (lf 1466419)) (node (lf 1728663) (lf 747685509006147604) (lf 1728663) (lf 1728663)) (node (lf 139104664461493) (lf 140750239694910) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10805715087) (lf 7600815242275805528080) (lf 10805715087) (lf 10805715087)) (node (lf 105015911276715) (lf 1099000916034355242) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585320401457348696) (lf 801734202898137130) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 17249067261)) (node (node (lf 8191210140627843104910) (lf 139650057355316) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5302198343) (lf 1153011673687425032) (lf 5302198343) (lf 5302198343)) (node (lf 1908841) (lf 7231925407792333471780) (lf 1908841) (lf 1908841)) (lf 3326247))) (node (node (node (lf 9463472261) (lf 3178869) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964941) (lf 8265060173910305767468) (lf 59926403964941) (lf 59926403964941)) (node (lf 62128917192783) (lf 1062926485121597452) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718439) (lf 9003074055346641010738) (lf 17114718439) (lf 17114718439))) (node (node (lf 9887797121270329483268) (lf 16912449603) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 31339638579221) (lf 122606687879206) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843417) (lf 8707601874500905631764) (lf 1843417) (lf 1843417)) (lf 8389615675)) (node (node (lf 46732801122323) (lf 8855364976076177129488) (lf 46732801122323) (lf 46732801122323)) (node (lf 138551150198964) (lf 129757338894444) (lf 138551150198964) (lf 138551150198964)) (node (lf 876611) (lf 140749435043890) (lf 876611) (lf 876611)) (lf 3285391)) (node (node (lf 1400995) (lf 16912449600) (lf 1400995) (lf 1400995)) (node (lf 99135754527523827993837576) (lf 1044909887320424456) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 128108474212521) (lf 1044938478649671716) (lf 128108474212521) (lf 128108474212521)) (lf 3440961))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 15906218125) (lf 1008919572671742016) (lf 15906218125) (lf 15906218125)) (node (lf 1728707) (lf 720657313769357326) (lf 1728707) (lf 1728707)) (node (lf 16175194349) (lf 129749620490296) (lf 16175194349) (lf 16175194349))) (node (node (lf 9961593089371192508422) (lf 1080971124227833896) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 134702859460773) (lf 134154579869812) (lf 134702859460773) (lf 134702859460773)) (node (lf 1826971) (lf 882808890990297108) (lf 1826971) (lf 1826971)) (lf 1711436585663037532)) (node (node (lf 1302679) (lf 94569274638376) (lf 1302679) (lf 1302679)) (node (lf 2089151) (lf 7231754255613330292744) (lf 2089151) (lf 2089151)) (node (lf 8929278100447367282850) (lf 17181409440) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211535)) (node (node (lf 8412490009117514285188) (lf 123159127523406) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302231115) (lf 1044909887320621064) (lf 5302231115) (lf 5302231115)) (node (lf 16846250155) (lf 765703199876530214) (lf 16846250155) (lf 16846250155)) (lf 3375437))) (node (node (node (lf 110512261111943) (lf 1135014318145765392) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040419495) (lf 8265096221399022469198) (lf 16040419495) (lf 16040419495)) (node (lf 9003002017000365523092) (lf 765690005736996878) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329300533) (lf 140750643232836) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13892837519) (lf 1144052856904466556) (lf 13892837519) (lf 13892837519)) (node (lf 35737953542185) (lf 1098994318561935396) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305037) (lf 855774099891798052) (lf 15101305037) (lf 15101305037)) (lf 9445872513899808129212)) (node (node (lf 12550660251) (lf 112161729380396) (lf 12550660251) (lf 12550660251)) (node (lf 97926681115941660810297348) (lf 103364831543304) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 140753327358060) (lf 16443613413) (lf 16443613413)) (lf 3408159)) (node (node (lf 57727112241189) (lf 756691603112132638) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871693) (lf 747685508469276684) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307900154029) (lf 8781695105466144456742) (lf 130307900154029) (lf 130307900154029)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p34218 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7a40f3858f00b62f8c1418b6a8def211c41146e98dee1ba460d4f619082213440c4f5f86e20e6e202839a9ebb0dbc2b8846707013d6e0dd804d05ba078a7acc40107f613b23d6c84b0f591dee0b787478e8e1dea381c4e7081d1bee37d84d70e053d5e03384a69eab0dc41cd4f538b22171a7a8c36f07021a1c7a7c7cf108720b44214735825a19c40dc87c90e6a1eb41534f4d8376012413081da9e9317340db8f489e971e8442587c89e9302641fb8f489e0306ec7804eff9dfe2f827a4c5f310423d1e39a87a1044d209e3a288269e8b212c3ca4f43837601442c481e09e8315ac1b7803707ee0e0434085f49dfb3bf45ef4f3f904217ca79ec7950e6a3cee40b85a69e531cf43cc48158a861d1440a442586e6019c212859707593c767828bb09e3717341124f118c1e3c0e2e985d509d93bfe3788be69dfb1aa45f3473983763c6c5de8efd16e21ce415d82bf1dfe0b347818bb517622f245f281f9041e08640db8587174a2f7c0f1858d002201247898b61060e07a479b8efb8f2e292e42687a28e731ce478e87391e22083c7818efb14953c460db8a389df7083c7818a3906123bea781cf1b1e1a2f640dd81dd1e22076a77dcf291769292e77e8f1b0e72083c7868bd914963ca45b88be508ce15c45da86711e721eb439a883f0d09292e39c820f1e3606ec2c381dd05be2f2251cc26917611ce677e8b711e3606ec5d281b51df62f942c38a3917aa2f2416f81dd03c607e410c800f002201240288bdf16c2163452581e90f2e1ce43d187af1e6e2ec479c8f0317693ce609682a29e6f026411585c90b9e17345f18be10cbe3cd637a861094972f645b083071e262ed41848bb1046e175c2ee829317c210345f183f70c92292a78fcbe70bae19a4308473f8e7e1eca51ccefb17ca3cd45e48be10b0e3c6c0dd82df03c601240288b6117b210341fb8a39047e3c7a79acefb17ca161c5d281b51dfa2dc478d81bb17920b7c37a81dd067a07e410c8307061a2f7c5da858d025a0a8c3d787390f2e07a2799cf270ea53cb61b880510b120e5a795c37100a216241cc4f1f84d62ec277dcba5036a3bf45b88f2b03f208645ef85650b1a3c7c232846717b20dc4028858907320ebc2d58efb102d3c7e5d28f1b1e3e2ed40dd8f2d17b201442c48f2903c53cb6795821917be163478d856503f23c7c5da8f2d0c8e169c40c873910821a2436a8bc905a20d12796cefd16e200ec795821917be163478d81f9036a3bec1b785650f92205c41f83810b4e1a241f685e90daa3cd2795cefd16e23c6c5de8f0d17b20dbc2b8803b08ce3cac5ef858d04063cb434486d51e661e5439a87c9102e0e042d383ed0c8e17a479ac61517c13cce5de82031e631634797c1b503d13cb6101858d036a3bec41f4f2b9e363c7c5da81bb0afa0774794c2d117913c9e42587a09e3f06d477e8b711e3604b433882a70f5a1cd441f8f1f1e1a2f642b884670d093c7e0da86711dfa2dc409682a70f5e1ce43cb81f904322f7c2c681e89dfb3c6c0dd804d1dfa2f842c18f1f03c53c963cb8f23909a1eba77ecf1f1df93c761388bd49dfb3bf45b0804d1e3606ec0f181db0b123c72790c12517053c762f28291019a035c00f80a302a2140c2044efd809a3c6c0dd8f1d17623c7c0f181db0a9215f42c3820f17923bf417c849b0d6d3c7611f8f1d1e3f0b745e44f1d815e17940268f1b177a06ec0f181db0a9215f42c48587041e2f645f283f71792103451c82c1176a04cc15c830d0d6e104e24d82fa881b104c26a840c9e3709545e44f19904a1d663ff87589e2f1d5c78ac8470f993c4e33982b89e2301345b8804916c200ac1b785610afa160c2c381d917be2f845f283f708ce0e043e487cd0e6a1cf43ca87a110463c445d881b70b9a026411f82290bea0c1c36a834317913c46137826d04d22f8c5b58ba50b16016c787c1b503dd3c360dd80510b12077a785c8470f193c262b78039039d3c1e2f080ab046d3c0e339831505713bfe77f8b711e062ef2782c31517913c0e15f82cd17922ed45f283151e03161c33982b90022078a77fc04d03c615242c38bbd17ca0b045e48bb51dfb0c5409982b89df71cd43ca81e89df31e8442588208c3313f425b85288c2b18542a386189def06dc02d81ea9deb21743be4ef39b7e0b3c67143db80b20f6a5edc36f007a0e041be8bdb0762119c5b84bdb97ca0ec45ed4ef18a22149438a84e7084d1f6e41c87da9ddf144425e85289ddb144422e84b7094d3b5e2888ed69dd7144c7694ee98142091c0664ee787960f142534ee58bb61912369c6d30da2157a771cec1034605f401443db8b1a07b21eac3db09320f52770c37108ea16141cd45db8bb617642764edf900616be42987ee8b5b16bc29885ac9dbb05f40564edb90a6200a245c49109161c2a76cc51307423b5e1f084289dab1444769c3a108593b461d0851108513b3e28884ff0a4d3b3636487009d970f842044ec98a2a1b3c38e828306593b1e367867505713b1638583298f0a202c4314327865213ac1934ec38b16173c3124ec182b205ec0d14ebf8bf6181c2af45fd8bfa18242af4ebd82fe067275dc64d0c963a2a75cc509095613c428f4eb78a12115c25985209d6b13cc284844d0966146a60dc09f014613b25cbc1b303952d7e5cb803500622d7a5cbcc1b005a2e5a759c047019d) (ReplayFast.packedGroup 6 0x2ed439c8b99036608e413b827916d62f8c2e7858f1dee1e543cb884b109a1e24408833d0dd22f942b98671039a001c2a146e98dea0d0219ec0d7176a1ce45cc82bb058a0cf437a8be4863f094437a833c85e71ce45cc81b3038e0724015803d007200d42b7857317b22dc45b08be117ca101477042538bae02841298236844b163c7d340d781ae089450c8fb2844b1ce45cc87d116c200d437480d703660bcc183831f1e3a2ec411281c685e72f241798fb70e722e643e88b6103662dc45f38a1b17c20904784878910961e543d08a1e943b02a42764a1b85e63eea3e8c6e901ae0bcc39c8b9914363ecc1358bb1143a08f45e48be106760b547df82d317ca1e445b887ff00721f445c1812501a60fb42028f5d17b1287606b8a1b04d62ec47d986e90e722e641388277174a07ac5b54a1b81ae28661868bc88dd3035c29acbbd0e722e640fd834384e22e9206bc3430a6a3c745b082f30e722e645498a9517920c5418c8317176208f45f08f991e42034e069800f01ad188e26084a68a6b14d41a182f3177a0aac3118a37060a2862311c34305560bcc5de8bc90dd22f9a29ac343060e2ef439c8b9903662a4c54a81f90c462ec40f88ba50a6a212c3c482ab14360b241658b7117ca2f247a48319062e072c2ba856f17b22f840278f591dc1286e39c8b99036607240e385731e922f92374c73917320b2c5f286ed0689188e782834397921ce45cc83430c462f7c2b4821f03f23ecc50d878910961e843748a1d17c21ce45cc81b304d209cc5d88b6b0b9a3ec250fc739173206cc7da8f73176128761798fbc8dd33ecc1a181f90e722e643118bdf0ad2286c3c887ff0fa2087c1798a3917c209a45d8823b16c22f9c33486f10dd2185416a82d307da10145ed4a1b8e722e640d98fbf039a00ac01c8b7111b304cc0a4462383f208545d28bc91f660bcc311879510961e247df833a8c471ce45cc81b303d2079c2c7805b1e8d0d0e3118bc9177a1ce45cc81fb174a08245ef859505e63ee45f086670aee171c260834305aa3eec35a43438dd20d0c37a86b48dd31bc419e462397aa0bcc39c8b9915262a543118bb11792236411e823b17c22d845c18125053a0d0430186e901a523661798a1b143a0d2c5f38a1f0e3e0d02311cbbd1ec607045e482f31e0e3ecc39c8b990f2a1e5c425884d0f1220447df8eff02663ea415c8be50cde19d42b988d90e722e640d98a9504d209b41378ba517c610ac2c78a230e3a150c3118a249dff1ce45cc81b316e200e40e6833d0ade3bfa7dfc739173206cc16a82d317ca2dc42b9803903993ef65f38fbb8de20d027dcc73917323ecc1798bbd036607ec5d2827316d628e41348bb10b9a026c11387a5108e1e347848b711f6f0b4c19d4a398e722e6411e8a389f6b3d8c5de4fb3977a1ce45cc82c905962dc47d48be485e70bcc5e44fa983823eca7b8c5cf1f610bce7b88ba51f522ec413882f29ee33ea45d88239177a1ce45cc81fb1f6a09dc5b5809b00b607ac15d82c905962dc45f28bc90ce63dc20f5c05b03663edc0f585310a7207247cf8fb09f6f06cc3ca8797109621343c487a3039214cc7d84fb597920bce11c8739173206cc12e825b17c20bcc5b04ef189323bc27d9c13305b63c4a7d8c09b044d3ebe27e847a9f5b13047d5c5c50d6d3ea61228bc89f4f06cc0fd81e89ec71ce45cc8269174a07ec7b14fa58a7207ba7d1c36f07ee0e027d0c4ed18360ff406a4bdb97b62f627cfcf270f113e763ff87d09e3b1ce45cc823b1e393e6e7a28788844b1e2442587a10e722e640d982791eda08927ccc3ff080e13b27cbc3a307b13e5637a83449e8f2f8c13d8b6a85e7173404c8f4705e53e4e0998f91808e05227c7c5cd0be93e3612382369f070e940144f81813202f27bdc36f08ce0dfa7b8c13303821ce45cc81b305720c1c18a81e717621e5c52582229e931ce45cc802b007a00e45ec8b7108ea04cc0a8439b8afe1ce45cc802b007a00e401a8bd916e22d841b8847507351cf65f1858f0b9e3dc229ac7a10f2a08941118539001207aa179c0990e722e640d982f3044e173429a8be085e71e9439e87b105e62e943c48739173200d429a8be10ade2e5c7a0c1fb177917e625c84a68a6b09745e442f38f921e2439c8b99006a2f540de8f7b17be165429a8bb505e60aec2fc8b971f022f647a08be11f062f640fc86730cce15dc1b785c70d5a0ebc1e9837f06e611942fe86a29e830dbc39c8b990f1200d45cb81f910421f242e68f4907ee3d04323837d17ca0ebc7c5c5790b8d3e0615d873917323e045f28bbd05922dc47c4c1331f0f013c23a81509f031ce47c08b989f0b3b9c2e34f8397ca3e061658bbc9eff196c2e345f985761ce45cc85610ade15cc2ba8be117ca2f6433983710bfa1a8c23a8bbd05922dc2179c595037a1ce45cc81b315262a540e781c70ac215bc2b9857503f22f845f28bd90ce60dc42af85f90b8e0bcc77345358f121ce45cc803503660c247bf81cf0a6a0a927bfc73917323df615e8bbc9ef71e2439c8b99006a15a45cb8f7984122ef2422c04f1dc11d163a288449037211c40d4f778ba218427bac183030200a27b9c0990b9a089a7b8c1b70f2a1e840f58009044d1d5642687549edf1e947948ef69edb173c5f14f6b83020caa7b4c1b505493d9e39b800a9ecb160c3084f63836a)) (q (ReplayFast.packedGroup 6 0x7727ecc4b108a6147223dc50508f53f5e07a8ed89e9303c40d8477d8f761f0c42e880b0efa20247a4818c9fab12fc7d7c45d1f5d2a5654a8157101a06343c3c7c70f0d3f4e1558fd186a20bda7e7c4ff0a513f3625f86b49f9720143bbc8490eed3f2642988510db93f1e3dd87c310ba202c3be8809031a131c28f485b8e6e0632356c6ad10b53b86770877c9f8b1b34365855e9f87011c0a4801f01a93f0607984289f7f1174281847a9f7b117423d4477870611da7ddc3e108153ee62bb86109f6f117423b4fb5901620227d9c5d10cb6001a7d3c157143d3e9628a83630c6a1c6a049c15d074a129a048c091001a024a7cac51506c61c5a7bfc3491efa287a3ccc5b90f313df63be885d1ef31eec1b44f738b2215dc7bf4f6d8e3e1ad27b1c35f1ce93d26242851e9e8f09d417d4f418b3e1ae279bc68d0d323cd631d863f0abd3c961af87169e431a3c34d855e9e3f18d438a4f1d85560c9a784c6bf0db53c1636d8eff90a2214c3de83689dfb189c316855e8f5f14343d74ee190ba20023d7c51f100221743be885b0f5d1f4628687d08f6712bc22d87b29db73ae45f3c36717cb202440587c2905b13c44164be38982170435c4be190022f6e42e885a97b3141c30186fe97ab0d4c5dac15f17630aac17b482d828220b25b5c3530a2e2daa5d2c8011d712dc611a855e96d7057c75e4b61898e1b6a54ac4b30a3d2a4e385885b10ba28e63dd83668fa313d430c87d110a2120c42988030a3d1cf6288873c946f0d7417b4a2587420f62511c85310a1287e287834902f206323f7c7f31016215c36d47d78fde214c3eb4a1b8db61e6c75c4a1985aa0bda416c45b095611b476f8eb88fa3143435e86190e162144429885e8f6711b40b687758fde214c3ba47af831a1244385473d897e1cf23d1c6d506811e8636d851f0f373b6c42847998a2a16c42af86cd0c4e1c523cac0db02211e3622e86990bb6157a3c2c68b0d26157a3bcc80b0f091cf6280872d0a551cde1b386e98efa1ab642e87ba8c331af436d45c98a2218622cdc69d0a7f12ec35a41cb807a072a29ec503070611e21cdc0790f2a212c3a4433d8b36129a18fc6cf0e2d0bce2aa8559026e0ae20f7c04701a907a64058778839f12941e940078aee184a000c00117aa035c5da8739173206cc0038be5058a15cc33881cf06122ec4136826904de2dac5d28be300b6163c0f787950f2e212c42687890f5e0a9c0028f410399073e06b8bb5000e2f94338873917320b140d981cf17620bcc5d2827303d22dac04d822b0f4a211c3d882a485e7073c5d880d7176a001c5f286710e722e6416281b3054a1ecc416879b0f4e0c7c5b5827b17c6173c2c782f2863f026c02d8fa50455073e06b8bb5000e2f94338873917320b140d9826d04d209bc5b58ba517c6016c2c782a51e4a07ba003c7391732001c0e785691df9001e0008bd501ae2ed439c8b990366172429c81e9174a0c7c5f1826f04f6001c5d88b6b17c20c2402d809b0afe197c0f78797109a1e8c11182391e6a2f2218fc0d7176a07a45d285390a7e172439c8b990366173c2e58bb117c206fc136824907362dac02d81ef0f2e213439b833d060e08dc5e48095001604b45b882e1063d0cf639c8b99036607a45d2853901ae2ed42e78bb104da2dac02d81ef0f2e21343d785cb17c2092429e82a505763e545e441e984d209d47b68bb0839f073c0008bd501ae2ed439c8b99036607a45f1826f04ea09ec5d88ba516d60c2402d809b04561e9442387991e82079a0f4c53b00022f5406b8bb50e722e640d9858f174a09a41398bb116d60c2404d822b0f4a211c3d88f7d0549073e0f48be1000e073c5f1400780022f5406b8bb50e722e640d9826f04ea09ec5d88ba516d61ba402d8006839f07a45f0800117aa035c5da873917320cf4426878b0f461ebc3748bb117ce073c1838bc90dda09141a041cf81ae2ed439c8b990366073c11c8bc90dda1ab479c8b7105c20d120e7c0d7176a1ce45cc81cf05762f2437682450689073e0d982a3000a073a374c1b3061208f478d433d97ce0cf43548bde867b20640f48be10c921ce45cc8f790b4d07a60008bd501ae2ed439c8b9903660e6c2bf833d17be2f2412e86f51e3e2ec418481e9174a09cc5b5809b04561e94423878d1ef21ce45cc81b3039a1ab615d834483d300045ea80d7176a15fc19e8bdf07362f2412e86f51e3e2ec41848739173206cc0ff81e90f2a1e5c425884d0f121e8c0e68f3704560b0c5b0809501362dc45b580470a6b0464066433d9792199c2bf839b00022f5406b8bb50e722e640d9825d0dea18442eb8bb106120cf45b0823b1e6e1e94423878d1efa073a19ec25d0cce15fc37a86110ba2174c2eb854f0c2a000406b8a93152a10142038c1b067a2e9410a86ad0b8e0f4c1a1c4a505ed0cf60008bd501ae2ed45d883090e722e640d981e505120464066804716e20b0c79c87b3105a1e6c3d382f383de002411540078f4a211c3cc81ee800314d41a18739173206cc1358bb1000e2f842b785cd047a000442387a5044e000c00481cb1f36079a000c1b30f1a1e640e5800103cd001e5e4826b17621ce45cc81b3000e0c1c13b827916d62f8c04d85cf0b1e3dbc115400781ae2ed439c8b99000e3df41358bb10e722e6417981eb0f122dac42582870e79001e1358bb101ae) (q (ReplayFast.packedGroup 6 0x78a84ec6c30e2d426e77a88010a4142663618714a12f0f7c20c509585560bd2849cfb71f7a051c1cb509187f2132436e508f809e0e5a846c4bb0d6d422e34a86b6a11303c47fe50878eea11aa842c1f105e9420e393831ea103188420c50718b8a0f527ecc57b07253f1e1a3900e9f630e841e84fa38cf21b5a7c6c08f0082011423e4f678082011423c4f5182c2018c2534f39871e3eda78dc13b08f93b8e27e90389d93056c0144a1b886a17a442ec3f908321f8c3ef4853809e05422dcc5b10b711e36346878c8f331c943cc484d8a1641c2425c4f5143514262848fc68efb14243be48478ae23d4239ac2c10e69210628b8ee290730d44764482f8a123f620e5c5750395024e28b8092905306fc7c6481f836a3ec2409c56d1f4506e60dc8f3887b708141ed480b836e3c6a0c7c50f031d079e0da81e68a43142429042a783720a9a152c1b905490aa60dc82a8854706e41514227836e089a111c1b7044508a60db8228845706dc115437d86de0df21bfc36f06fd0e061b78380839306cc0e4441b8a16106a236c45b08d911a622d84688e171434385418b8a1e062a0c8c50f03211c36286870c8e13143438444218a16108220fc50b083d10662858418883b142c20e41cd836607320e3c1b3038d133e40584ce8927202c249476d90161db23eec80b0fb91cee423873a8e9b211c3a647f9909a1fe2408c84d1ecd203e42688408f9721343e5478b909a1e2a3b5c8390ed51d0e42987428fc3214c3f047f790ba1fda3dbc85d0f6d1ee63dc882e8fff1ee440f47d38f721f4a3b1c7ff0ec51d3e3ff874e8a87212c2a147fd909620a23aec84b0eb9150e40785428ff7204c2a147f99022150a267c7fd099d1fde3fc84ce8e871fec26744938fee124a005c74300151cee39d800aa0031b040bc9000a0ff16340f6c1b503d9146e284851a831b143c0c6507d89661476284851c88ef12e428184768e1f14343874f5d80763d727b8c1b71ee13c4e0e08f129e030b647804ec783823b1a0f1c1bb03c507860dd81e087270dc41c9439986e20e6233bc4610ced04e6231813883bb06ec0ee41df8376077a0edc1bb03b514b6288852c8a57144429545298a2214a223fc45d08fd11e622e847888fb117423e43eb86ea0faa1cac37107290e5e1b883968853144c214452f8a2214ba1d6c373075908de0df82368857144c21544278a26109a216c513085910be289842e8e3b145438e47158a2a1c525ccc73917310ae60e082b88343145c0d0419b8a2e066a0cec5170339067e28b819e8e2f145438b471b8a2a1c6a83dc4bd10693ff61a98ffca01f1b0c8074253837e094a783c1bf1e0d41e625e8ece9d83145c760507781ea3b5a83ac15f06ba068e28b81a2a0e70e8c25350718316132c20d506f8c2a17a46bf506d87c2103a835c4c10e5641a62e086b0a0cf00fc044506582be129a831c5130742129a830c2cd059e36b282fc3c9094d41761a9815f05ed3f3e3988be2906b14447e747cd8a221304398852e8def1bdc3e647d98cae20d43ec505b8f8e215a82cc725063d415e2cf86b68f4314243d047998d6a1ae434787988a3f142428f485190a6214436d46538d621be42cf85e50ca54156287815703193f6e0dd8fdaa0a704ec0b450518eee05ba827c6c70d8a157a826c4d909d61c02424c8490fb1412e3c286b0a09312d40b7472f8a021cba823c6371da51c6628a86350e311ec642387b0a08b1b0c1af900e9e3f1cac36185151e3d1ebe3d79043890a120c7624f258d86145479250418a2a18cc38a4fc18a2e0e847e0503f8a2e40fa38cc3630e3140fe1b1819c9da7145c769503d818e00a2769c0ff1da511ae22d846a8a4f1444280872d097e149a81dd01f06d940e62888526a06f129c2c985c6a06b0e7c1e04835909220d2819c13b08f712ec23d50318b26129a817c379077140b639586b4a04b0b9c81282e8a0571ed43a0c00b0ffe1d021acc6c906b12a562878a94a053055c0b6501d869a0d9a1acc35920390c7e28a831ea04f116c09d846ca04b01340ef47f381ea3b423e3c80b0fe51dbe3e3876e97531dac41c87c106d92e765f58b9d03fe2ea23f1c85d0fc5408e36483350d2e1bf20b8c03f019905a60b8848502d11cbe3978ff0a03b145480e502186a6057c7fe827305f5407e0b687770f7d11ee22e847a88ef117423b453d88ba14f280ec7210c6a1c6241bc839106d406e24d86b4a033141c30186f8a02f16c43585015894e1ac42e083aca027141c37c50118d920d54807c5150e3e1c5a806c35302be3af2805c6970d6911ee34a847a9d7b05fc28b8ebd1e92068a804c72b17b1401e28386fe9013202440587c306d9216e287885a8dd30d240ab83670dd2287a802ca230f79400e1aa817f1d923ff2800c34f1d8b14347624a938a1a2a4a7ffc147028a00a27fec51702be05fc0d14ffb8a0a1c027fcc3e109d93fae28484f50d7a3faa7fbc26905e93b16762818c863f0d5418f4ff58d5a0da27f9c45b06f211a27f8c511097a149a3e2c7c70f891fa641c87e89fdf01cc0b74fed8d42141437e4feb8e162f8428f4b718da62dc27f4c2cd02d5146e25884510a353f9e0798ed89fcb11842764b7186a20cac19682b716e13f8e2ca85c69fc3114c2fbc073000116e62dc85f70abd3f7e247816a9fbb01cc0b545f78bee1b1c37c4fdb8afa) (ReplayFast.packedGroup 6 0xdc1be922f9e2e02da916c031172d47262c58569239248ae01a8b96a45301e4913c7d30ea148961cf84390835488e07f8ffca3cf00fc08a91e694e329c4536843914ed29a62258a6894d710d421d8a6a94d310fc2288a6894e310cc2228a709cc732cc68682c91a9d33be6778dd30592398a904c05f2411443625d85052219488631783a7084d180628183e10c020e3c20450f78a0e43da90fc3cd0af601141cc521d8962478290dc4b10a41486621f862124321c24241848d0a3a449c20c521990c2218c3f48fb50832120428e521797ce147a90ac5bd0d6d3da63388f68a42701142bd83cd072d379e126804901a93636090840a974f093c8f94b9b974e36c46c6820117352e9e6f381fb040e2e9a6f3cbbf03fa379a908c837100d483e28285071ea9483600980210199482e2c085850df54826020808ea3fb47f46e352079b7a08ec62451f7a40e47dc616823d183147de11f91f6a40f31346e0823b1c35481611f8e829c2704642144c459ce2384c11f8c44a407160c0ef4edf89563b7a900c3091c4147fe3b7880ca31b12ac8c651fd98a608ec71051fb8b0e07728fcc909016626928fbc2411b2d47d602481da9c5b306c8784e05857a3432667c23d195d30ce10b81da985330a4667823d047630ca667cda5047e3052614ce051b2609046144cc9803e054265bccc9199e36a41668cb6999f0b2c1648cce999338b466482cf1b3547ce2c181dca3e3011c0a851ef89fa12dc29551ed898614728f5c4f30a3947a6279844b0a39479e04e80cea3cb013423f51e3809a014423c51e189ea1472264c4c90831477e25b84fd23b33edc8ec8fbca3bb17f437f51db9f7a3edc09991d9809e05228ebc4d709b20cb20aecec102ba068c42084e9075210a20aec4a502ba10a48eac3e90051474e216842b094a474627481a28a7b12e429e51cf8baa0faa8e6c4b907b10206023804b08f101ee040807b0051466e024919aa39712cc28f51c98b52471e3ff8792a2f345e42d451c589ce10228e1c17f033d47061be87cb0ebd03be1d480ef08513b86770907ca2bb45741be50a982f642a28dfc5070c1a1bfa8dec5a900f246ee3a7881ca37310cc8dbc3df08391ece0a087b2a36b08b419351b38d920caa85fc15d217d420622383df073e42028d8c4ff0a5946be2f486bf0db946b625e852ea357155430951a987d613b2267c4cf10ad1ece27c87b28fdf1fbc23651a79e161d5a8d2c04d2347161c0f151a1898a147a8cfc4f708d94676278846c8c831904215519b8b06098c0f1446b86f211aa82dd05b0c3146667da851ca32f026c1114ec5898e13147625195845a0cb2118c2310abd464e22b907ca32314241b3518f9e4e089a765c6031d954636770917282a7141c3018408829b054c008814ca31713042e083d0a313288c3bf5187856e0aac3515185801e022a005c7d30015460e02480cc814f029c014518181fe10ba869d0d30b553d962eb8f64a2ff135481c517d80c2419a8bdc6350e3545e63ff800aa2ef01d40885175901a1dbc088517389e214728b8c633084d45be3408f08a2db16447e2516b8d721b3436585910af2157a8b4c179069e1b043d745bf8092078a2dbc5b70b7e157a8b3c3e104f6109a8b2c1a3050a0bea891c0db224610728b1c0db0315458678a837ca23705e488d515f8bd225fa8aec7d30f25456e2c08396a2b30eb425351578b0a0e4a8aac7270d69454e7da851ea2a3015c005514f813a03328a6c6cf0e39452e1d08426a293171435c514789d2103a8a2c04b0b0a0e628a1c39f212d430627884ab088a0de4860514181de00a289fc5c30d6544f61cc8581081d44ee0d180fb81ee03ec0145139a2121c0289bc5c30d713cfe2a18f3e90a31af442851358e4a1ae2899c71f213144c615b8676a25f040c0d6512d8b7a157a895c5891ea944a63958be2a24f1fa440351258866425a891c4cb031518fe31f863b0f0944862e88612a23f1cac2e186950d6544762738700a2370d3c82a511980960e5a88bc3ab1dd9445682d86d68e8f1d1c42c5113900a21241e151118cf23eb23c0c39f01b61e0442483c08eeb05043ba910e9fbf0f0c1e084671fbd443e27c81410d0211b2886c6951f6d442e0af836105ed44262738410a20f07cc2ce5105808a022a881c4b90d320e247db510186c21c7287fc5c50b7a0e5a87ec05d011543ee0458019029143e63f48782a1ef413c27650278cf2409a87ac045007e1032879c38707a543c602380cca1df0f8c2af50a386ba428a876c2af0ced43ae2648708a1d3133438550e784660cb2872c7231e493b8e25b8ee2a1c70f9c3148426a1c30d1c86fc17f03451f9e00f81488faf1f5c234413982b604e23c0c7810fce213286ec48f0775436e00b808aa1b30e8421450d7a02e413c37e50d5873e106a869c7f91031434607f8428a19f0f8c27650cd897e1cc42974ec982c23b22865c4bf1069432607a842aa18f18dc21550c5810e13042e28a24a187036420e50c188d616bc401851ca17f056401450bd8d7a1c2a85dc5e90ca942e61b1900ea16f12cc29050b586f232a209cc2ad027142ce2c28396a1630f8421350af873e107a856c4cb083542ae2b48b969dbf147476f846ca153056409c47fb8e821fea853c0d70e720b9a852c30706811dd63ba816aa14707c417d50a18bd2194284fc0510b12)))) (q (q (ReplayFast.packedGroup 6 0x15248d552ef8bae08da942d28510a94bb60fa82fca5d704cc17b52e98b02175430752e78c864532972c54f0c1d4b8e24d82f6a5c3036c20d52df80ba022296dd2db1a954b762c3825715214b6e6578165170d4b6612c8614a5af07c496ac2f505f6056c15c52d3848e4b12968c15722c50bc617884a6892f125c27652cf889e35ca966c3a507b14b2e21991eaa593160c0f152c781ea3baa962c0a101a145060749140a587161c0f052c18c6e432295fc16f076e351a2fcc513074217e295ec4e908514aee3cd8f0887d30e841f44931888a24c295cc4f323954ade24d8b3ea56b20dc3e052b3897a2892958c3df01b6062c87c841aa55f40141b652ad869a216c2668a92a55717a436c52a986a24252953c2370a8e078a952c37308be129a951c5ed0ca94a6613a82710e3903b607681f525314a86135826905f54a7e8f981dd0b0e1be294ec1c1037a0be294dc46105720be294cc3a500d54a5e02e803f011924f6227844b086a24f2453c45b09ee1d0a3ebc8a7115200a22f3c7d707710dee22385e706f60fe2469c8d311aa00a28e1c35723854a5607a90d8a527057c1ae81a0a52303d4321842ca51f1884946c4350ca94a2e2948499093610a4274819a88d713dc23551f9a3f225e23d9c6810f6546be27d91ae8eeb12bc3ba484b8d02212a71ac5d71c6929c65348a7094d710fc5355235808202227b4c2c11ed13b7e2788edea2ab0b3491a4b078b0a2c1a51dc2131475379e0508de69867010c619510f897e455281fc15f207d072e257910e836706cc0e54813806e204a5a6c4b71699469617191a49fdb1b2419a8fec89931884264870c8f5f1af41a687aea5133df40c751d5885a10ac1d491d4a50f146c2288807250b20dc32c45f988ba17e293dc439073e106242ec3df10b9286e1ef84fb143549de0bf85170d92141c276522587be4892933ce4d186e0fdc723525d8d2e1bea8ccce4d1d2a0b2c6e047ef8d021fba6c7d19910ad336625b84fd1f6d2fae1ba837301ea10a25cecbeb173a08141058d8e998332dc66c82bd198137fe10b81de9baf13ac37f4beb97d637fc0fe8dd6a4b3481c70b5257869e48de385920389220632190c32109d9054e1b8837502a5462e1b883732315409610c9024a393086454d51c7897611e28c6c141115145f68c6818ca2d7057c17d4e358492184a47dce351c9e0af46e148f991f223dc1bc88fa90530284414512d8666074417343e981d20fa421451158e4a1c5285dc4f9222a11b27afc44f21752d3627e8478967f07c41a882fa960f11d41cc4af58b6a44b236fc4bf0e4e455438d916b0e2d1b6636c84c50dbd2b962f5865495bb49f435b4ad7898a133454a4ad58f0e21943864631809616047af462b8c6218ac2af4ad183e20be2566d26715952afe134859c95672cfc5514aad8bc6157a268c4d109463f4a1edc1b507b52a265478af303fa2c1a51ed27b065528ee091917c9407471c2d344d189a22b2c5018125247927f6024920289a327f450182bb09a2125c51d8a3d05a20b541698fbd24ce2b341778ab3157a2afc01c8ad1039a1e247a281e700b2016c544923715592b462b085750ae615bc5a68b5700963d7a51ec9fd0a22145c0d5925d159928ee4fe85110a2e28ec16e82d303562b1c92e8a3c947707e450192570a22145c1a081ab1476495c24b86970d6e0bac54dc57d152301240ef4a3b93fa0b4451d4a3d95ea081c92c8a9094772b3455e8ac703f60bbc55f49fd8a22128c28b834705f607c44fe830503562b1a502c8091d71280e933927715a2280c9338aad04ee2b32501d26724ae280c26d85150a22134454d8ac715ca2b2c19a8ad50e6649e416f869d0d361aa43238663147a103c55e8ad715ba0e4c10483af2391280e28a8517140628141a48a3a94070d341a58a02a50719c41544ad1a4ce2b42940c17920a949fe2e18732a4fb15f410d804303bd49ee135832e967f2bcc1208b3ea4bb128c92e526d8e9e1e4256dc54f0c252b4654d8ae515a22b6c9368aca95b72b6c5654ad195a2495c5638291060a257a56ac5150a22125c399866b0d6d2b4654d927715a2041c56a527795362b2c93b926d894649b41348ac304762af416882f6a4f3145428886690e6549de5728adba4ae49dc3788adb047e09ac56152778a2a14441a08733061e19a4561823f15b52b4692b8904947b2b4454d84db0942134424b866b0cd22b5c1e88adb08222b541d883f7147949d6333829ca4af495c146923d159548661ef86bd243149ce16b82f8a4af0ce428a85110a2e0a3414781ad24ad49c67948f0ea4df17341135259a4b22b328c7c5cf231d49b625182faa4d7172c2f95269882e3b0a933c5110a2e06aa932cf9b2495498e8d380b4940313c48b449fd8a2a145c4fe85150a2e28044ff8a31869e28c2500c5150a2e0d241a58a00a4c33ca4797525f80b2490a92ec27105f1496e18482a4a4b3144428b81270359495e3998ae4a4ab026c113525380b207b291bc5130a2e027491b52518b9e089a91bc115246d493e2c585a8a49b040c067524b80b6490a924c05b03cd27f651389fd14530d34514524780b607b2922cf4503cd490e2c781eca48317fc2af523f8d721ad42d88f20a2e712ac8b9523d8a22145c0d6523b8b5248e63ff879ea46f01740804f9f9f3e089a91ac2c91b8948ce260808ea463) (ReplayFast.packedGroup 6 0x36c64c53e98fc62f6c87553e7869a1af4386832920a94f762eb85d306594a9e8e386a284970b44125831527ba0ae400f92a6a7cb0184108808e997332e41638db4a2b30cf48ac53e3906220ec3f18fb520fa14842618481083133ce6798e6d059237729f0c13102914f7e22e84610d4518062298600a1d7107c20e848d21d54f4e1a58368a51703cc94581a509aa136421484a503354e5631b93a28fd711049ca880127a61faa058c36f0f2e1e743e588110e9e0df40588078a7bb00440078315049608dc2aa82b8a7b700b42b183f727b30ed41be452b897e1c9c29553d79012464a9eac34d06020d9a52ac34d14a94f3e76c8fe5050a0a1c17d53359f8a4cd2821c5bb0b663f12531c1790d82410c2904a5597b63bd49e74a4f949e0d3c1a48a62949f293c1a68a54a72b1f8c77a93948fd741f429084c30fd54e4e27a907ca15b0d340c7c441215a20040c74f3989ea4e4a34cc69909763ce284dd09b25014e6e18086e8a5170694945519d89564672974c4ab27354a5e1fd92e888d712b42355017822a4a5a80ad01720293f7e25a8fde8b731cac2dc47af89ea1eba3c6c78d08ed4d269a4840a8bc70f8c2f152bb89ea4aec99353c98d2a11da970c2d90ce61a8a92bc17917b63bd43609256a1f30d34310870e8c7b145431e418f81b611049e48521098e130c240818f21f24b823f5c4850fd54f4e263907c8fd7036c3f5841ca247036c22093c920fa0d1c400871d1dea1f8c30d9122a6774cec4064ec58a4241f424284831d894f4622090aca79f063c0c884cd09154f36229921aa7970bfc1b653c9888241f48568800909b16cc417c3a307a1106e22080db096220bc1cf880108361f8c426470f9dea2f6c386870f099a480a9e3c61b27454a1e1a687bb0f8614245ed8fb5234346842454a338b464a1a490c92100e628ca9e2c30d05f54f0e2bf86a2a7832bd435b53bf86ea0dc420853bd8d7a1b727f4cfe902dd4eee32193a2a7731af43864dcd846602b252eced904f63f9252cca591b9a297252cc45114b14ea62f593a88ef33ed43bc91cb098e41529dbc4bb1f7d42b63f18ef501b606440c7848f21594ed60ab8190a76712cc99353b197ca1482962c04925894ebe24d82fca37303648dc53ad87ca02b29d5d3690d22157c34f9368a75310fc32a53a788ae1482494c929124e115c52e492988a6114449453a583ea4aa29d1c0f527430f84215539f8c1a1c0288ec40d081e11d488e539d8f361b729cdc4f108d14e4e35f85eb0db9122622e851307c248842444ff98a263fe223cc39108f1448e9c99122a73316a41be93978f962062891c44122454e5606d91232727123c20f51ed8c863f961f0914a8c7b0f8431e8fe48c0301cc088441b8f063bd43f4880123da106a244c60109113f962af86d31fc945c61f09170a7030e9c2164dcd88a24e025efcbdf1b9a07f46fc539186be4a6417d4a59887e29629c7c3a7094d4e360e28db6a1cf3dd48738028a71718844db47218d861c845ec538986e23eda9c3c013004a05229c2cc1b01a94e0e7de847f09723cb29c0c43914c14dfe2c08f54a0831c843619040a6fb08f4691537b806215bc0e653799e8a07b2583c04f160d4dde2288520a6eb1ee43cf4a29869228a29b9c39f24364dc640087e322494dbe8a987c2a6db0d241a689b0a6d701340ed5369a1da3afc38053678f7a0db29b2cbe51d714d8e0e081bd05f94d8613d92b0a423484432b4be797ce14829afc6a11fa94cde1559336a6bb0d446a852ed82c24bb2948c3a1252103b603e816101d94d6e4cf814113d94d660e081bf064d3fee3508ffaa6af269c21989a4a6ab05044c8535389ae1c5a9a8c5810afe3eda9a7c04702954d36146897a8fd71fac3c3818aa697090411e8c2ea69316043085347931e4c5c4b253458a9e18429a1c5590c211fbe27c87eea6830e0c2054a9589ea2a524a0c6690c2924ee4f589cd06f22762499c94112660de449d513da27a102a41fc543107d4cfe14f830aa67b3c642f9533b8f8a0da299bc351266d41be199906ea67317ac36c4fc99f921ef299bc33323691b5e1fc93130dad478e1c58f670102478c0294f7d9efa0632778cef10c66135c38a51438862450a99acf3525614cce0f8835f05f54cc63d681b8a65f0e0c25c8f8300fa0f4a996c4f91e113c1635f8f04a513036c944532b97ca4c9a994c38f19b14c9e27a851ea64b18d495853238c864ac2848c4fb21214c862f489ee924b10cc49252e786aa4b9a962c24d25894c7e1aa914ca56b16041c94365a56a0d928bdc4fb1e1117861af917a87d717841f544898da613b2243c0db07be13ec287817906921afc0c784870efe12243a1531d897a0e841e94f8386e63e0a98dca230db14c663b38110a62f07c4954474b8eaa1d2a958c35f0e3945ee394917a9de31ca4319852d1de240e2243c50f07be036c21b92b10316121c98ac7430efd4c4e1bb867919b11fbe0a087eea6230d7c38d530f87be229a986c3db00b20e6a985c4fb0bde4c261b3885b260f1ef42668fc8a60b0f7c3f187f7090e425a961c04925854c0e6d68e2705863342980c4e1085d4b962a292e4a5ff085c96e512b80a244aa97ec07317194bee0488b8ca5f301340f052f78bda196297ac04d25914bce0e882eca5e304cc15c50b38a9a15643094faf896e3ebc8598b4ca357)) (q (ReplayFast.packedGroup 6 0xfc06683e50bca4df42048507068911ce02d8f3c854b08f41208c010ade17940e1823900620a94a6194bb040e4deca648ca1008e349ca1783b31f3a34b43c880d3019a073400f83e50596054420484731a5d50763f380cca6f7070ca5d82070bca0a94a618031047a15bc15d937b0f223e74a178d269fc708547f1522987da034a696c1030232319c6938057245250ba667c5a90b1a162c68782751a590a962f2823d054a532c667478f825a4a0a152c2390bca4df411e82411802533402580310ade53140e687890f1e210c1528d2f05c2533a152c7ad29a20b4c68f82a508ca052c095941c854b19c434386d5214a0a92a68c149025604cca0e8d1ea98b0aeca6794c505963482a67c475029953361038d208a6b027429a54c983860594a5d54c3a9863402a5dccfb047a3482a58c239234a161c8d185bf00865324a5d94b125b5494e7a29252a96308fca5854cb82ca3482a64cbf316b2059460154c78f961ffc1be85ed0b5152a6a548c04a98b34bc11e8d7c95b32b0411e8ad8a98735b411e8d24999f333c65054c188ce35b2a5fcd29047a35e29bed37d1ab1001e3338006a97b163479e468588ca1a12409cca11a3e34842338735102552ee5c3823f16f137fe0218dfea97301148ad54b7862e0bcaa5ac3f1021624b2a59cd23047633f24a0c6f11281346e11c8f5b05ba15842c18d1aa9633484a57c165194152ae91c85aaa8a33d141ed4d1b84725154016804d03b607e410793db047e35e46b694ab1a36163402c85ab103220743e5874f06fa02cc03c53db9a5634a46928d0f27b60ed42c69450a95b19a435954ab9af20ed46b654a99ab208fc69154a78472034aa52c2df234545660fa9158a9470694a4754a181f62102a4fcf0d08f952760d28b6aa9370d3438750eb8f0e21943c187e901b618848755499897a45fc8a54a1f90be1dfc360848b143d45262609148a92f0d343878a38a92b1244a49c48302dd479602891e4a92340fc2759100a91f03c4949548da17e129a7bcc34d24ae3de2a45c6c10e194cae9958368a9131b1487650238a02408a8f1c14723c5521e34e93b6a90b022c000548389fe102a97cc5c525f13ffe7ff8fbca8831414276463f8c7e44ca9b2d36528815206182836ca8ff05e41a48a948edb1db43e1547d82f22a52a3dc57b0d6151e62609062a68302cc606532fa8ee13a426c853d268204c49f080c1265e3ffaa3bc4e909b20e1c063840aa273141c3069138822b0f8476c83a1081604541e952f989820f62953c58725f20c9c8eb82d90ce63d0c95353538b0e4be2295d3530a55504e0e081bd05e94f662b393d8903f163c2e794128a733d147938ef70a72207aa3ac4a10932129424e9031043a0f242e34bdfa8ea362c1028bdea8eb070c1058bde9e7b3cf40f64b5f80662d7a297c4bf0a5d49fe29f927f0d6d51ce2229172943b3c1c2eb8a1d046d51c634b913ea8df0af471f4f9f8b9a373c04c8f9ea8db00d4a35c5cd013202f4a34cf33044d519e0e081bf0661519623082b89e2f3c5c05e5463876a48c29a2c54526890c2e360830aa8c340c4773945f89760e62311c6230b8d3a367468ebb1d0219247414e8d9d0a3a343278e92a8bb394c6e381fb1bed516e0be819aa8b334541008b7ea8af081c1008d88a0c341846684e279c4e0b041658d9c9c4f36b41628e26a0c34184728545584323f6a314c62922950ace2af86d30d1e0acc33b5453805e15941da846706fe51469cb85aaa89f00c49298f9b172d513612a8c329d470c5415c4dcf8ade09049154dc99d46373c2b68dc89d4715d42b78ea2a897188422186bd1ebe20c4a24c7e317b6425ca23c48d0e1129062f785e914815116225907ca8871a8c35b479b8f3647aa9b7d36f06d1454e2419152907f0c0441f8684a8830d2c1b34421891a1082988c635262150fe18286e8a87b1884a1b50cfa19e157a988c72526214a1e1428ffc8efb1eec943877d17b643a624190e8a8773a5c6e3823d1c41298e531925710012f9e18084b317cd50e624f846309c2068c204840f009603eaa1bc34d0e1e3de2a1ac2ab06613ebe27e8f671f5d50ce0619431819600a27a4c15f033b06747a481a29edf3dbc40f4aad88be118427084e315591a262b88688925f410c38e4921924201dc038892ea4ab173492a542f87de0ecc1be4f4f8472184a344c4671ef63d3c344542d88ce3dec7a7868488b3192c20b8458a857153c2e342298b9a08a2932d265039950a612e9274a84f005c007808ca84b005c0078088a847192c9355421a84200e401e8cdea84332ec01d8dbaa83f048c01f8ee8a83b19c4153526d806649b403c541b81363dc4a0cc0df0ec61ea2a0bc569039950560fd81cca82707b40048226a823057c38e940f89d6068aa06c3630c8603fc8e94fef896a3fba97dc10300e64beaa05c17b0335502607f81b12525501e11e8f8ea80b371c67582c31c71500e5e983b51cfd06160988184a80318849f453ff89e213cc4e9526da4da06ca8ffc44d01663ad48ff810ea7fb3d143d6925327f714ec1535227a44e0df29fccd431a420c2469953f7808615f40f053f588c611740a852f985c64be29f9c057005a041403c53f18ac616341db864f0b514fbe2b383db27db0df49f5c7cb0f2d123e242848f0781478e25c91e28bbf177c11b4e379c6e371415e8e509933) (q (ReplayFast.packedGroup 6 0x5945f9453b84724722152c0d10a8607bc11f8239054a14ec5ac91c9170914ee11c927d0086302c6a494a5289a048c6bd82dd05a232b42d28d38854b070c5ba81c301a2341411c81ef047e2ff410e8123053a03440e18d050cd63432068c54303de08fc0e1823901a20ebc1da83b1054a2b645fe8b750a76011c86d80cc95b30b74026944d16b214eca0e42a581a20ed41d781ef047e070c1528c9d16da2fcc409c2170246024239acf4503f23cc466742a583860a9406883b11a050a9606883b1076a150c152944d17050a9606883b5075e150c0f7823f04720b7c39a8b8b054a304239ac0d1076a0ebc0f7823f04721cd45be8c03054b085c02182a48e6b150c16880d107620ed41d781ef047e302429d85a516f6085c04845a588ce00ec2b682390e6a48a41c0453b82462e0a068c0d10a8607bc2e681b7047214ec2d28f4d25ba0aec16e82d11026300456c8a3b18be163402d8b791962353401d820319423c3a5bcc56d06de2de46518ca50ce2163410190d2902714ec2a180d10b4a3d3416882dd05764b745ff8b7d10262e2a5ffc53b0a8603442d28f4d05ba0aec96e8bff1536317a5ffc0d10a76169496e85431e9a0aec16e82d117fe32c44098ca497ff034429d85a525ba150c7a682bb05ba09cc56c805703de026c13a827100660b442b6836f036e2ffc69e8d4d1b0204b410686490b1645e25ffc53b0a8603442d28f4d05a20b7415d856d102630cc9fc8d3326621f222d2c1ef0a86034429d856d047e179411c8c672962076ca268c11009a2d645f98c330f923e747a2881d07b62ffc13a8c0f0c92162c2d24c6785760b7416f8bf316f23042409cb7916da328c338881298bf327c5bc8d1c95b331bc5bc8c5e8a7707bc11f81c304722ff429d8cf518ce344413a8d0915b20fbc6814ad98ada2b641be4d1180662dd4687c12301a5319e0e181ef047e2ff429d8cf50ada0fb413a8d0915b20df40198a3b16e92b662c5864915873e7456c453b838614ec5ba8a9b840a2a6a29dc53b0b1a070c0f7823f17fa15b411c81231802318c06983ed00b60df43e48f451e1d14ee2c681c303de08fc5fe856d047200ac0198b750246453c63194bb040614ea068c56d03de08fc0e1823903f203440158033199e16345618bfd16ea048c8a7853b18c531961708d0a9587333c2c681f90ada08fc10b8ac30a7752ac77b40d181a2163429d854303de08fc0e18239199e31941078d1317fe0124a528d1d10260aec16682c1193e23646884c65838603442c6858b1a1d034668d8c6703f215b40f7823f0472347c1078bff18ca16ac024809d0232206406887cb1a59347e0e18d1b18ce318c1398cf49a3707e4650856d03de08fc0e182391dee346c40c881d0f961d3c1be83ed199e015c03c81031a3e083c0698bfc9a3f034c5ff4d1b83f215b42d54d0f99ea33de13a8d08999f333c5bb820f16e9333e109821719e932862b68797298e1e7a633c1f9153607bc11f81c304722b0c10b8bfd18c6300601f8123229d2b0e11c8b7516b22d9c02485348a87070c67e854303f2085c10c820f16fe355c68a8a9b8b1a0ed4019856d27de0f6c2f6923a8a8717940e18cfd295201240f7823903b62a6c96e8d570a86329c6ae82bb04722b0c5bcc03b0ada30cc344942d1f3a17ac29d8ad9903a16922a1d2dd1aba08e40248a9b1aae076c15d82d71a8234d42a18ac3875e0ed41528b7e8a8719c42b6823910262dfc09185431586191c14e4ac38b5a1694101858b1a2a09d46ad45438ce215b41b785cd036e205c3d6854324b6162c6a882791ab5204e2b68033041a204c1be85ef0bda1a0c7b085ac90271f3c7ce8843103a1a0c2f585ac83df348456c8d250ada204c1d781c319ee08e40f78d231586076c0268043194205945bc41ef9a4607e456c8d250ada204c1d781c319ee179411c8ac329625154a26820f1a5e34a45bc8d0f0b1a4f6c2d5945318022064650804903dd30ce01d8f7a95872b0c16e803b19412b660e18cf70472162456c8dff16f12b6669094af038633dc11c858918cd204e0e18cf70472204c5bc8d2115b234942c48c3318cf3d6c6914c3380a216246198399276e3cb2619cb07295d2b660e18cf718660864694820f1a1e1634409856303f2348c5bc83b500660ddc11c8ac315b2013468d85ab180220640f7c7cb03dd2b0e16e82df194234bc5618f7a9867070c67b8239186601340ed82dd1a4530ce4098ad99942532c5bc4ac385be34bc1688d1f0e6a34820f7c033076a0dfc9ec846507da054400f81ee9027070c67b8239008617946198dff042e161c2c48d2f1a4a0a94a548c0105a20b7440942a58246509c06641c3847a090460082a516f2048c01f85e526fa08e456181c30072328417080d3019a007c86d84770295070e56182bb038652ec11e82a516f20904600856f0bca08e456c87890f263d143ff8d31297e082463383af199e08f43278d2698cf3cf41098d0f0b1a048c01f80cd013a491c6334f3d824600fc046805500c241fc6874d318ade08f41208c01054a2de40e194bb15860aec56c87911f3a048c2f2821d007e08e40489425075e0f3406894c31a5b0fb41be4ad9a82a28ec6874ac38bca08f41208c01054a2de4091803f15862b649be823901a60334696840318360d143728d309a5b08f41208c0104720a945bc812301a6) (ReplayFast.packedGroup 6 0x330415f82c31b69086e10d93f69a034df467e4cff8a2e057c9524cf789c613742534ccf83e20a7260bcc17185608f461f4cad89b2375a654c25505bd32862828fb68e2b055c38a4c9f8a0240e2152c5cb054931be7818fb898d7013416e81da98cf15941da8c3294370e7c1bc8a1a98cb161c9704c5f8ce64b52608c2431bfd303e01b80bc83df07bc1b8910c902b4c9c24190bc83df12ec0f741b5836a163c40a4c0b8c4251220b6c4b306ce1eec3df87c317b61ddc7da91a102d9302634a86fc830326244bd8181060225dc603c72d097e402a601cf511ece02220c0c72d097e402c29f8181029a336a3e7c62108861f3c1b646918d225222141cffd02fe4c7c3679003050650d41a24ba589d21022394c7291de11e66a4d8ba48a6f170c3928799227e1264347869b0a6e3bf48834bff897e1cc489b47cd88861f323d6c7ad24bd2fce3a2895e97331a747ea4b8581fe4a4a5bdd31f16eb09d49544ac381b23ff255dcd6109aa09e48a54817886a17a435e93bd0c42512442744cf899e46ba407d03f252613ac9b047cfa7d21eea3d1c7a312f9187e30f861d1edd1f360ab80db069a43ac0c847b99fea1c323d1c7a31ddd1ec6393898a8f5b3e6c91647a38f46191c83d85010c2a13544c4897f0bd24b3c4828d73086a1fcc4c047a38f9a261a3c7c3450f032f541a04765834a43323a2c15f21451cee180814120511cd625a8fdc8e2f0d8438d4715896a01cc3c045e7895a0de4218839f0bcd1a1e2838eca8d0b34641048cf485bf0b7c8fd4235846a0cc2341c301194914fe34a853e8cb7409417345f1808243ea2d6c09d1d65169625d86952059150601993d88a6f1a6c3478fc51dfa1c52298d4571745122638d916d0e2d105603b904886331ddc8298b4c862701c498c4181830225da153c503091107be88686950a0a482c86b41c3a3f647940ed41818282260a068c5770cb6184204ac56707621934561837c8017174432f8612800b08e40e182a719fa00141a28005038607bc11f82a717fa002c68094bb19fa08e40258abd1576173429a80d10676318c0818123060e1b245ba8d0300ae11cc68485ad012a04ac3798d0c8257012c7d0409598c60c1c02b84731a12026c0c0822b0f4a3ca43a681e719ea0c4c03c802f02923272002c1c303de08fc1538bfd00163404a5d8cfd0472340c04a812302322dd463180051a0a158c1db864f0a8633d42a088170ffa49a467b40059a06040c0918b750232318c0258005060e0d0455e8abb0af6483c09580d50b4a306a095c04b0af6483c0918b750232318c02b83070136040c55e8abb07da0ff406083190eca037c06e8415082e061c68486610b2204aa18cc6d5060e026c02b8abd1576173418c8d090cc21644298875f01be037420a8187025714dc0c2812a8a6f13b43618ee48a631b543a2809b00ae2af455d81b70a62343437286ed09da342c15d8165193a0b4c0988cf90ce21a1c232814a8a6314dc2b58d0b05aa0b8467c8c9d025a00bc40843198f72209c32584170c4a14c42f842a98af64462002c09b00ae17341548d0b063211cc68485ad000a1d24793822a8b5b08043e74005800a01e40b28313193a33d41698f6919f1001615d8005005e3274169928319f1150632783b7041a16b2239c09b082e506411543198136173439f87a704550c4e1d783b71a0a15ec3308fe28553026c02b82bb036e0b541708cf9193a04b401782a90f4a08aa154c7b10e7615041544095838607bc11f82a717fa002c680804b19fa2af455d85cd0472034c0668403012a306c34282bb060e0c641898cf919fe08ac3d287b124b606e43388c6519390b462c6820308e50a9e00581ef16f61cd46b48239047e301c8e48d6b009252946b7856b0c9e0a9c16e85351e9a5134635820f1702345c1db8542854f08e411f8c07239235ac3278049294a35bc6a2856b19520b343c78f4d05a234dc338812d0d062e0451d8d170b1a080c1534683841a1a0a3c7c239047e301c8e48d6b03f2085c1078b811086345a39acb7b03861cd2153c5a7054e3c8c40c46838ce20edc2d6881710321eb4407878f0d060c1c3d14735847216247ad8dff0e6a351c5cc816519551cd611c8f0d043216246ff8f5b0e6a32b45c281651a911cd611c8f0d041e16247ad8735199e327c0b28d128e6b193c2b181f90b1a210c39a8f3a9087210c9f84b7b801608e46a985891e1a37fc0fc8219041e2dfc6ab8d150b1a01646aa93f116f34de440b453b8b1a14ea56cc58b0b52210ea2888168f9f09d467a45438b1a081429dc5a924723bda152c64b0b1e105c06f86250f721d92068c04b01a60cec1a280cd08061b2460d400b854a070c06894bb001604ae0b28c9c8017070c06881ef047e2ff41528543047204ac16982e11a160aec11c823f17fa011c0058cf90ce214ea342c3410b4b1b94686453b808e00cc2b68d03285e1f3c4218685029504ae2b6853a801700cc2b6836f036e007c09580cd0232318c681809b00ae002ca17453b808e00cc1b781b7029a3f0c0a4846507da007c0958381019a1f4c08c8c6301364542068c2a5006603442a1856d03de08fc11c853b1816352402494a51af6169416e8f4d03f2083c68c88d91a720b040a68fc3029211941f6812b07024ff43e445a59a920594656453b854a150c0f7823f047215f47ad853b1806))))) (q (q (q (ReplayFast.packedGroup 6 0xbea829c5730ad22c7458b90498d522c8281fd415005600e455a845d08c6052a816c45d08c64d3a812cab702ca2a3224bc495092d3cee0848f3a854b041c15250238a06103a79dc3ef1e7540562c7924b0c4b4dd43125003882e037c93887609feb016c20b8ff3a4961e743b180de9fbb0b2ca374faf895e42ea7d0c3f716913e6e2bf93de9ef70fd45a54a6d88a6115c53644ad895a3fca62ecc5d18aa3a941fa8ea69ecb0ecca5a4c5d9eca3ab41f88c5c9ecb0fbc1fb8c568d5b0dac356870c9ec341848aa8cbb059633a279ec3f711c50c8e2e7925f1df6089a190c32306410a9602d82a49e7732e41d98f150fda1162152c09705493aae39986a90e013a76099814a9b630ec447143938726455ca3d4d8780e62f726c0c0db06e213042e28fb09a7b140c7db437f876a0dfa3bec34d0ef91a2601d86889a6f00cc9f74a638692298a471c03d11c522960fc88a483df1cac0f745e789ee179a69ac4b71f5d32e62b6942e995715bca0348ed88c623b2127c24f1ec930ce396902281a31744068494184ba25025afc06d16bd18a61f3862897d715c46194bd780864f9254acbeb01b527f612b91c887d7098c4fe40ab81560faa34cc5030d3118f606d90148c7318e431e493f8a0e4eaa47ec50726d123ce25a92be91e3141488e48ef8a164c12476c49f253523ae27c916e91d312c49bb48e7896640a216ec2dd009a0522472c1f705f51b46368913091c715d48ae81b291c3012c3188405239a456a46fc56f172d237616a8317026e3c4a46dd4b70bb5235e0e28b9311ab36c41028d8688f3140c23c48d38ae250b2468cbc303fa36da466c433127d23262b7922c85870b0c69b447f887e4f8c9d4441b85ae0b6423f40db8836036c44248a591ba01dc43c487191ba21c206dc89b152a225c06d88c91189036e46680db152a229400a801d11a223b4692918b17fe23a447388db011e10c403b800091a3233406d834d06a20dc400a801d11721cc48c58bff1d3a023c74f8bd707662272466d43d1149232684180da918f4a6484a40db81b622c220dc0db0836346c54a8d6911d514ae39383630a55205e27d881690a312fc69a441b952a422444b40db8836036c42888c71192422454a88a511de233465c88e6919b12cc21984f30a3a20043f18d8126e52326452841b01b621444638a9511922334310829511d923362198cff09824dcc47348c981b6422442848c7952a422447448518836228c54a88970836036c65588b910a22294808931f0c3623242f488c691934c7c30d843309e623cc83e93e3101a4a8c3e28989266e0a4447293cb11c1214642888c911fa23c4279834d0efa31b414888de9193155c2a98645114a214446488cd086613cc83e93e31002234487c92a3051a238a468c4331d5617b49a648cd8bca231e21988c69193229431088c490a3155c2a988d1114a23342198a951192214430d864520222354463d3e30ca92146219931f11ae214431088d322e6201c41b92a3051a231a655c29501b531b6182836a915312c48a187e31a79036e655801d0046040443688a50882221406d88a918d9235646685e911a93cc60d891c299572a541b8801506e600746ba8cab11ce13041e983d10b8a0222428c4f32431106e20d885110d922a628c81ac88372144454841b1aeb14646b4c1b116d5106e4548519114a2efc20d918b110a12cc2208519177e147440087eb27a2186c1a388b90c424534462441b910a055c20d889c9973130467f4cab952a22941d788750882005400e80732909214642888a9952a225a428d0890a3206ac45488a50aae154c42886451972231445c86211ae9214600a802715ca052c28c8bbf06e2008c00e8153197223143eb88c120fa32ac6b4880308ce214268ec5a3206922a618f87250e3e229498f861b11512b961b88015004e12ec2818fb71a3a3bf2454c519177e0dc400a8027118232e445c907d27c62b94401888b0b5e4cdc4478149039622a477ec503238d3bc6a48828503413b2e360834b0c421ee20b6c34b02d9133e35f850b07be133a759c3711dc63a941bc88a89b03186c6c092249c6f01d40004dd7834a17226dacb4d234a33626c0c0d91af70d84a084d6f86c23e540af940e91bb01cc03888dc9ad71a7423b4cc182f24b4265cc439087e22748c588b8996f330465b82c1058a32e269ec801259534e67138e369a6f0b2469948d386e200540138023003a233c88688d2977f22c427a8bbe9a6b069441a4a95952a226a698c6791e1134be799926e9a5b13e49de4d278696348a5dfc4f11a512a565df8a951149349625f87311d9d348e36086210e192a566928fa70f0e21941a488c50d821c3431088b91a461ba454a830517fe221a691d39b111e230469486970e563f346914d259a4a221428b815f1a2e22a2692c885118a346c1a588b11db60c143a28886977f2efc442939b1a4a349c6918d2986e200540138023003a1f5c88688c09a473e9c77a88011a45349e25f87271182402c4474d259f4e1dfc5118a951a3e443c33c932d11512a560bc8349152a22c25dfccff098222740af8515002a117c1b985530a96007469087451172221c9198623060a168c03b8bbe9a473ae44584d218e4a3e9268fc371002a009c5a68cd91a3b1a740a44d1b897e33fa68cc4af0fdd345e25d92a49a230c049b24cc1996e) (ReplayFast.packedGroup 6 0x49228a1cd4119fa0b24653513f8d9244f6283939ea2630134978854903c1447615592ec9f6f140c25d8fb6a21f1834206510b897e14a279fc56b1e7d441e408875ea143112c85050fb834a1cf2875c6c30e3e1bfa86dc6cf0661435e1b487bb0f862f6c7da88149bbb0af41608ddca1a7053474e82e6a177305c11f82411b2941a6260872520d1428e0af835d2275423e66c908f1fa941fe324926aa0fb15b401b837ca0c3011482950498b0609646ff82591e563c3410c83d8a07f15a41058b969f4301640fe80789f3708ec5784adb8a8a2b6a7adc2051eb50c8e04c81fd04760c8a7c3c68b0ced3d8e283840e9eb700b49864d2b8af63b9ca2f84a6981b00146068d2b0476341a763c4bb094d39ce281906c9c7315f410c85c69c63141c2054e2789820f4a5bcc1fd24d92c768ec814c86132f145d78309176528867b092f11a711fbe73a92011c711f9e064840e8f37112c3cd91ae8d9b2c745d141f383e60bea365d3510c1d1aee00787e6867b0cf45bc86c30d9e0cfc51089a11c6226ec259889b11321b2c36686bb09ae4aec3f78679137212ec35b8fb723b62bd47a18e269c63135c7cd4d3787063ec266ed4610b8d2de619e898e96a705044dc4b218936412480d4a218d860cf44df49fb8af615e47db44898022023219ec6cf0d860cfc19e8b5309121c460d58d5e89130cf426b8f3c867b12243938347067a1b0c367833f0d964b5438881ab1a8207c45108349060a27ea510c30514411c461a387271f0d122636786c3067e3d8c36186cf067e1c446a887270e2213ac7a481aa867b1b0c367833f16423d6c36586cd09c6145424481c11d8e4bc40138135067a39d41b081ab1a6e40fc25f90310abd0cf636586cd0d9e138c28a871116f24b5466e82cd059239cc6dc86ab0b0e0cf2244c6c30d9e0cfc59084890e222de471882bf057a33746dc804d029204bc17b44899eb61224885903e8913418436186cf067e2c847d0814d270e12ec35c835f0911418636186cf067e2c84013801502923e82824c5790d7140fe0d58d370af2443a7d0ce3916f20afc675433d867a157a58ecb1d1bdd3dee2af81f725a92c865908f5b8d861b3c19f8b4d86023502590cb21068e1b2c36792d696430d1c36186cf067e2d34232814d1ef62c840d581411eb53dee26b8f7b03563e6e25f872720713dee763834709d63b047bd8f48969b0d1c36786cb09d63e6c0e08ec725e2009c09a8b4d1e923e6c1a38ec7004e070436f4b4d868e1b2c36686cf03563e847ea8b4d1dda16142af87270b2e1c6a7cdc3470d861b3c19f8b2103563e6c7d08b4d1e861c9ca024fa193520d244aa4b2189d6057c0d18b211e9133461808cd09f3706ac1a3814d270e1c9c8878d1f1e6e1c6a7c3c4eb1e913dee393827b0e353d6e3938cea9e7b12fc81c4d378d7212fc0d54b799c8a1c447294b5386c213ac0af81a30d9e1b2c13992d496430d840af8b2096974d2430a4b2185fa0a14393871a963b082c6c44b1b82be03c40d14b1988c6519258bc34b1e092c562f49285235d2c4e90190bc961f0d5c89d4b0d8d820d2c1b38a9322a61f0a54eca9d1f422d4a581c3f7166d2b9e99e80be95832ae45aa846716952ad6270845d09a6103c895445f837e118422f85d70b06157a556c5d10afe1bac3084a9d87e23dea545c49f05f1294e2ca8a5294f31f24793926e948b4e5c2d4456582364b7a0f2c1e515ce29142b24a5384ea2ab22b2ca53151607945738565234a2ad40b28b0c8acb294c0f28ae7163a29e454e81f9041e08645818b170aca2b042c48f5b161d2b0658b858d1516016458a83b516f216aa54ec1e515ce013424a81df0afa1ada53ccb0d14a63cf45454a5383ca2b9c52281e515ce12546ff927d149b161c35b4a4584aa2c3a51ac04526fd28462b481ff0b1a16a2504c3af012107960f28b0c928307f493248ed876a34da2d3c35706610b6e09281b083cf01640f341e5961e2b0416d81e51606139424f812504e609c40d181a685b70b6c54588ed03ca2c0c24f8165156a0b4c13882f685b723b40f28b03037a139427184e108be1174231849f09a6125403082db04122c5c139921f015a2c549c8827100522c4c0d182f700820b541558ab5163a119c2d386b5081625022d3cb15153a138422e84d3163210441fb8a5314f20d3c50842db83ca2c0c1098275153a06f4270845d09a62b04093907d156a0b6c58b8595243e50a45568b1508222c642bc83f7141228d216dc1e5160609d458d821305b62c6412e829d0cd22c8216dc03505b6505c3c987ff0b1615a42d34a0988ce2c72476cac11f0e2a2c4768ab500720b6c0f28b0304ea049c58d8a09162e15a410494170b161e4c3ff8b0b050e2c642d3c6490b4d28261098275037a1394271845d093e165490f827328524e4458a8aad04e215e458981a3163a119c5228a09069a29327c3c8ed1e7b059455a4b0b892a1ada476c45d02990b6e15d82c905960af45878ab5163a2c2c8248b1704122abc54e84631f0e0b6c58a88ed15152abe02393f491db0a1c58c9049162e0ed41208f3c850f1bd47cd41e583ca418414382bb057a23b4587830d16150a1e81f87891e8a41840fd8f2f03ce163c02d8b1b050e2aba16dc45d08c6010416d8150a0fb117423180410295414e270845d09a644f41ca503fa0a640fa830c1e5093e)) (q (ReplayFast.packedGroup 6 0xee01d88d2a4d307f4a2751d59ed64752898c69b2429390e07f8e42a0ff158c83f510f8192443a7cfc23d1f3d3cee0198f3a86ff159c1bf50998c9a49a283ec20527e118ae1b9862a86b71b3c1ad503f8e46426265cc2d722612c6e018903e955b0fdc83e465d86ba2c6a319c65d155918b60198cb88c4f18b4313863301b6157a058c02d01614d662a29460a1cf4d6487352fb875e4bea56cc20515b1287e1a78a1e8e2b10f438a453d8a7a0b8423b5471887a0002a37c06d02d1519e20b9014a8cb0b5c9c153ef9eb233625efd0bf27dd11e60a3847895072f7c00047098da22a0a194c329244910862108708a8a70c040b4545186ba39d286ac3df21a9510608f8ffc8c57152c2ad862a885f0dcc1ba842ea8730ce42fe8ffaa0d71a5423d85050e561b2483586f8a6274c4c95554358d6e27ec88e542d8da23f5466c804f097e144435b85b5285a43faa17c35128264472924d24910b144763688351255244740fb8f75046950b67ba90cea8534cbc4175071810e41c2473c30111cd5076262901ea83301c45be423585564aa41a881bd0469505630d949a9a2f036c2898d16a823055c180885aa1ab10c486a4f8d88ba3d447c6540f86be4ac4a098f3495073cd498f4a41950629044c44c0388ba300aa03c15f06ba4d8c34e93d9028e3f528bfc28f01a5431e07f917f218d2ea65d491768bef11542fb54058f8a52027f4c3e106ae03fc7f48428905f12fc83c838308ee1a34354882f219d4ff639594709fff12ec34e8ffea7f301c4182816ea7df05fc1ab93eea7ef0bcc2ed51158c6644529f7d4672275433e22e86990a061b4c867538f9ff24e3c369438b871611f23c6c5030f1949fe25d927ea7d30c0480fca9306ce1244241901ea1271a7484989fb0d6d3c4622e93511e214f9602883d4a7c710a406d4f1b86ee3c6a9edc4bb0d2a3db29ecc15f05594f467818610a7571af468c502f888a40ba9d4c07702d146061a38bb085cb0ccc172462b8c560dd48c080daa74f0904602539f89ca068a9c8c28f06814e062cb8ee4855b0d7417b82fb055a07d4a5052f78b464bda7ddc5071f754dfe3a2829c97cb2f949e5537d862a3fda896d027287245621dfc39d077d43be3059027881a103c1c290ee85cb0744896902705c94dee06180cb217e44ea9bcc0ff274146560bf835723294dde1368e20a6eb0b4c51b53738666333c95453698af6171a7a4c35d1e913e2e35a8f8b0d71416e82d846ca6cb0ccc4c4532582fe0d5c0ce5241867a4c927cac33d1f29182e30592408d3f1a7c303901285070d84141536189fe41b28e8c0f323a23f029a6c36122d54d266538d5308ce35721adc35b02fe0cc299ec03f284e033a04ac58b01293cd632180db1e69415e7909056a663034435b53198362203a295c1a50a55347621d8d1ca61f0a341a046df8e4e1b7a986c17321b70d5498f82ab212a09fc86d5305851a0d1236fc35f0e36190c06d94130dbd4bb61a48368a5d703cc7fe52e180e610f4088410d860a01c41b6876d02194b7607f91d11da103b60af8b1b01e203b4a3b8840a0a31efc2489050a5af10d48db52d5909e4ef2141d33705054b46a3b8f74a59f17b44c442358da608d42af4a83948217b454152bf89ce13a419551c98d0e482c8e452a58e8a0242951c09117a54a6e2c886b8a00314241b44485a4ae20049d3848509064002942c34b107d4a0e2759298a4df135c273840a9d6f0d2c86b4dcd80e23adc94941838a0e054c395900b0d221a5c24d929d0b71039e06083e50306039c6e6513f866e44fa526c57d149949b60d68d5e885f10bc06d526b89664c9c92dc80d24931f1492345b98e5616e4359524786020db291dc43f27d13ade06c8eb6a07b030481e4fe9894a437a33fc103034d19f60ab834d0d7a4f5433e867f06021eec3de87bf1526216c77a949b14461ddc24186a702ea05dc9da93bd1fd240a42e58057005e1fea41fc6bd09ea12cc3e893271fd62004401880d0d4a1a9c5ed8a230f8a1c349de83670ad6172c41f5239860a48ce038922d86d22a4c3df849109064142914ce8b1b7e09046254ba183fe2e8236bc6210d7a13ec2f483df28921f7c42786d6a44b0d3c6914d1d896a01dc68e5221815613b2317c62f2701486e222921aa4332fe4672823f198d480e5e98dc704163a42900cc531d2e08fc71051c7847e2f02721c3571c8542ee07783e1240139b6079835d1c8718dc8e945a78d92169a717c2ff1619305e85d8e0f182e08ec6d94ddda38e47c2040c45d01024e126d5cddd1c5e36ac1658e429bbb37746db82c51cd941ae301910d009e41ac8ad5201801a005c06a51bd80b216348de459d893216728f2c6c9065d3dae1b98375084e036a158c2b11ed5473624c86b0895b13dc25644738b9e11ca315c63701b618aa285c50b261d47262739221209d471e00f801101a9470e1668d0aa3431174a205197803200340a85179800a352a8bac047009232da0c2ccc9030945be8b58273252545b609792eaa2bb007c00880cc9993003c6644ae985822ba28abc041029133ce6798cc3a2ae0b2c1668cc2a2af336c1678db6a2ab161c2df51538086076a8a8d08512e935e680d82fa9adb255c3a2896e9a0b35e46b683b11ae51a1668286851a2534168a88d4903f634128a8c1ff040633ea75bc45722ea3ada77dd1971df6) (q (ReplayFast.packedGroup 6 0x3d5251fc223012a3a240918119018a27545a28b4713de111c21a89c913be436426a84e709d20f9c51f825f000e04ac1ea4a3f818a3a5c37f8a428447088c04a852d824e357a111cc53018a275404a8e8907ea0fc474b8e7f04460a6414d866712de3c349014223818a27546298e8907ea3a5c1f88e7f0b0214b404a871113de10d44ef822300165182296cc53018a27542968e89146b0fd41f88e97297239fa296cc530a5a2f4c06289c913aa3a241fa83b71d2e1bf63338e908a5b03144e489d513de111c744422397a600b40818222818b025414a8095018a049c29740c5812a03147f885012629031604a8711018a4b5436a85010d921bf40c086ff0afe38d47108a351b8e08ec62981250a5928d65e991a51ca6059467540c597a602543888307047228d4629812502320314123825f23de3a2464b83951c423a5c73f809b0c5a3d2c1144a35812a0a5c5e994cf138601dc4b4480ba54e0fc474b8a351cfd1cbe48683791225088e11c8307045a388404c82231e6602d204ac80b284a52d40698c530e5e28fc7f884fd1d124ddc74b865f0cce28d474c8e911cfe0fc401b8094a6ef034c62992a7121e25fc083823f26434ddc64b4a3f8e5e202c14980908e5f50940698c53296a202c3888bd3147e1cbc7f884d91d1253340858e970cbe199c74c949907aa24442c084170c2e325c13b93dc947f2f4ca1280d318a652d47718e89147e4c82a12c28f10154a9e1fa8e889017202c4f789d5298a2452607cc9704e637da405c71110164b5406986d50a021b2437e8c5303021bfc2bf8e351c4208ec6e391a51bfe394c675816517a5202e388880b0492303c1a891d69fdb08247294c0f9fe2202c12f8c5304b20a2c0488bd3181e25c4a3d8e88981f2f4c6e3920303fa15dc7f18df691bf240c039896690171c4414594d111be0ebc6078bd31fda095c6e38e211d2e08e4183880aa3f31e9478591f89fdb388474b8239060e314c1338099005a08a43d287a91e2a1d6455694c71cfe325c8958f4309fa3fb413b8327254e5192607c3af0e220c1c607803f284a033a607ce211d2e08e46298267013208a43d28f15155a39fc771912a91bf53447108e97051608e43888307181e314c12b933d1b8e2f4c405c03110161e94785904711bd303e7108e97047202bc04c826704523cb43d48e7f0eb20fdc60754d1845a1c42a67cee3147e3a22a66c3f52641532e74b8e210b9a07e411c821d042e084c74882671bee479c2c68f6f192d532648b80731395531e04b8105016951ee76993218216243a8fcc8c9208f081c7294fa5895e1cea537c67d0c3240149ea4a3f87ea0fc4990471984da325a388c711147e29bca3d8d5f051e0a4c0698c5323f23e9464b819904f609b413987ef1d3238846fb871901222f4c1918dc71e1a3c0465c8e7f1b6a3a6c675846712411c660cc8e7501a6314c7f884d71d121c648238bd30216242c1a5891aa08f159402180451b8e39fc11d83f112fd3e967d2809117a604146564fa59fe2411c26b8e890e32041c485890312362444182834b0d82105c3564cad921a01dc4814a6f935628fc38889bb1f4a29ba51fc711147e32b4a3dc1a51abd32b665689ad137a0d7473a834b13ee35bc13d8716995b357c656819901fe09ec73a8e990e2e4e2ca63947b1235531e1a58621134d51eea6289daa7174e2c4e04cad992e057c1ae8d6f034639d40be947b195a531c48d834b1211531e26c8ff1298d32b627584d9051607c496a8cad0dfa4bbc2bf800b0511531e0488bd302123a22a3dc9b5298a242aa28c23905393b4e2278447121928fe38894511abe27544f78125051a3a246298a3f088e10d41f883f51392277c73f8e971da6482c8905451935627bc388947b13765034537c9f306965142535ca6b14de111c53a547b9d1224f4a3d54c5889e3a22960d2c101ea18dc21694c389aa126481c47118e22357c14a81a68e8f1d1c7f74a1787d6480a388ca170a4e1c428cfc141095e467aa5fc9db06f2273aa5dc2751bed52de9b689a1069e2702a5ac98513aa245406980b318a552c61bc83931cfd28fe30a8a3f1d2d51ee49b8a7508863a2296ac615150a3a5a50bcd5f142e1b7c0d55189a35e46247d34a17942e4c5496a53219d2e4ad473f5315a62a3a5c1468614a62b0a3454252d5834e357a8afc4fb27792a1e10a8df6950b295c4c389d70bde27d252bca57030217b44ec4a578bd6457a50bd3150bca285c4f889d51356255ca2389f2942f2a1c53d8a57142e2a1427d925725a94c565218e96a59f05e498a4a7d84ea517251fca3f150a4b3c53e4a4393e24c844ea4a3fa8f6290c2f48a3ea95f15242aa861090bf0014657450b8d82142c42f9224a95710d4a245447a35e495c42750dd80e612d4424877721b91d0e28687430fca217ca238418a4ef49dc0d35489800a3562a42cc371b5a08ec70453a79ab24e9c67e547b8bd617bc53d5351a6a24f42055d2230155518630985d5229538ce6e082bd1c65513e09991f0a873370c627823b1c394b5e31092d6945713fc12e825b20d9249e3968cea923b28ac48e8077124d28ae03980711455437686e87348daf10d436b53f1856e4172211c423094d48ee76485f8a05705640bd819c837340ac0dc42e585560b92587c17f161d3efe7df8f2c9a6b188491d48d3a09e50e22f8c5f11a69) (ReplayFast.packedGroup 6 0x2f4c2968df70dee38847b89251192e0264629825718011bde10b824311c6257a296c2691c423dc479940bd81aa3a6404a83ed20fe20943ac88231e2a20847a285411cfe02f41ed8df6817b02541f6820f04d23c34710825718a6026401680bc81ab3a6404a83ed20fe20847938f451b8e03547108f71192e09cc6fb81ff103d0aa601a8f8081ab02541f6907f10463c2c6e38b1b17a620847a282691bee07fc6e7924b18a6325c1238c0081773a5c74c809507da03544fe857d0432314c1548bd31822388404c92510f521d6405e80bb006e040c73f83cd01210aa64fe8c53012a0fb401686f7043209a41218df70a86257a06ace971d3202541f68dc701aa2f4c1548c53006a14b437bd46b1c4115be69780bc8a5b371c04a8e991d2e03545e982a918a600d41f6826904da325c04b80bd0eae3c2ca2e8dce855308746e3856f0b960fb41548e210a5a37dc2c786f7192e51747b746f78ade405c1d783cd1d1239fca11803d0dee0df2296c273192e3a247b88ef928450aa610e824712be09a4a2e40d59b8e15bc74c82a91c4203541398c9723f23dc2154c56f04d203566fb81fd0f5903166d88e7e817f00b404b93f30e9602da05ad4030a824e5c4984095817e031498a80bf018a035462985ef1b8e3a2415480b50e323a4404a823b1c4209b464b810725aa39fc2c0800b1d323bac20b852d1221025605a8e8905520ebc6e380bf018a035462985ef012a033c4bf86fd074211344058e7f120a0e2408e800b08591c6674482a9075e371c05f80c501aa314c2f786670aee484c71a8e7f1c4208ec37e40b59d120aa41d78dc7017e031406a8c53006a17bc04a8239049202d471087570ea63c2c3fe86fd1cfe484c7488569245607fc6fb82751d321c4684c8f328dfb15d41f88f16855302fc06280d518a60254a5c8a351cfe270c22883b10dfa275a06ac25f1a1d031605f8bd3018a096406a8c531d12042c38883af254e39fc7868219041e3a447ad8df685371b5410c8e3928aa077c78683af05761a5c0268e7f1d361a2467540d58b0609640058e991bce01241f589fd1c4214d40fc820f1d223a242e78c971bee1934a3340c597a602fc04a8dc71d12031462985ef05363a4406a83af147e39fc2ba8f4a85372f4c74480c518a6042c05f85ef1b8e0edc50b87191cfe16047d040d58cce15dc7f18e35055237dc71083231d323ecc14b8f72818b3a245e98dc7006202fc12f80d30206046464b8057018a0ebc14d8e9124060f5403c804b0b021d2406a800b0ffa028474c90991c410a6e64b8e89017e02543338fb31d323bac20b89d108962782062c0bf04be034c7448bd3012a03144e1844b1396199c14d920312cd1c66018926316351c467968e7f07e20ecc4e140cf92fe10cc4c040bf817e14b474b80cf18a63a241fa80bf0e22085c021890f020e325c2b28d5e8e2302fc29680cf1d2e314c74483f51b8e09044bf8267121e041c38c40bf9d2e033c6298e8907ea2f4ca668711017e3b0c74883d50c9e275c14d82991e193b0e5e98711017e0ebc74480cf18a63a5ca6682191d8639fc895859b1e853b0e2b68f4b012e325c08f8d5e8e233a5c0678c531d120fd404a8711138611444eb4a6d9bee238e1018e529057083472945438402394a05fc0cf18a602fc74b40cf9d2e0254067811902463a2464b8bd31056379c12b89fd1c423a442b1864f076e150c6fb820f1e1a39fc1ea83ef138520ae5e98dc711c608e411e8e21014209bc06a8e9900963cec73f40cf9d2e0254069824704ae38846e3882b23ce00fca6580cf267a028c7448a6d1d863a440ff94bb10353b0e744809524260f2473f842907de2744220890e94db240c22689689057034c12b823911c63a2240dc5691d12325c74c864d082e173c761882b10363fb42c590150b5237dc1d78213284d24e6a338c9685530aa42268a6c919b233449c4c0f83fa09a46fb49318c92493a471cdc717a6238c73f9047009615bc5e9803111921e443c9874f104e1ffc4988c0f0af63a441db864f20fa16a46fb858b2375303e5e99119075e01e402b8059181d24c6081844d08ae4b4c49885f291c7371c2b78bd307660fbc31688e31f3a07f44128df7284646ee13a8e98816b02d422680bc947f314c5e98581075e3e8451f810b1d113e866e38bd3047208ec0058e211d32175c1368e35000e325c3238e91240615a42c593f3237616a251fcc530bde371c01680b50eae1d4c785874d1e4e2c6c7488a3f192e09cc7d08df6947f199c71a8e211b8e314c9f98f7103fa52ec74c40bf9d12371c120856f17a600b408583f5147e02fc74c87571e1629f45cb53158b0609646ff52d9812e4b560838a169e2f00dc78b837ca54f09642f78bd306ee0ebc74483d51e96199ca2a857125b21a5c74d4f4b82160fc49184f3384e6325a78cc3b106f924c62e68e2085530aa42258930942f0ec450b4ae784f6325a51fc0bf1e32508a50bc3f10ace48c21fbc56307ee518a388c10b07ea1c4414a892c8e230fd40858647005a0edc1d98e911cfe19847968e991b8e172c120856f15cd17be04c809726410aa649c84511259088e2c09118818b0edc1d98e91055239fa04ac223018a02540918a3f053625bc2f78667142d17be0628095147e0a644c282231d1227543888e970bde0fbc4f88e7f0d921bfc025920b0a0a)))) (q (q (ReplayFast.packedGroup 6 0x150e2a186cd1c9607ec6df47519b8608f470e474b80e224ca3a4c7491cf20edc5e3474987620ecc5e546f78dee3a2a38ccb95179a08f45d747118e22367415f8cba8e230af41648cca8d9b1b342a1452d8a5a3a0a366c20303fe36b22b7c56f0d991bf66488bef048231d21ffc3ff1be11bde6df823d1c3115be2b781ff040a2e522f7cc75047a32022b7cdbf179607f46f7456188ba3b1a2a1cdef1b1208246f145399d0636f41208c488a5b385c11e8dbc87ff362411e8de087ef29044e94397812e04141fb43238a2e523217ad0bf03450aa676482f8820342c424c8ece80cb04040328f56853700b403c425382ca2f32032c0650201079e0cc81ae81ab2d0459b8467156d02f61d783968177163c312925e816b06cc73d4095816a02f432f85d101764c5412c858317a618440f38e91012a0814a5d4095816a02f432f80bb04b2160c2e8861103ce3a4498a8bd3012a0fb406a8c530bde00b413a8df700b23a2408583b7016e1d2c03c41e78b220a6a06ad31517a60fb420289fd07d639fc748820f0a8237dc3e4858d24a502ee05a8a7d1b8e02f405a809507da02ec5e982f51c420354629803504760aa43ab8f0b172e06cc2b48e7f1d2208741e68f7281ab09d46fb8dc704be048c13d8c9701aa3a442c6825327d63bda06ac21d24e902ee6e380b5017a02541f680bb1bee3a2417a8e2101aa314c11d82a90eae3ca40f340d580b200c41f684051cfe15d41d9837d0fa61d4403c810915cd02f605a80bd1d220c8c04a80b51d2e02f474880d518a609d46fb858d04ea37dc13d8c9704de38842e6823f1edd035606a832384ea29b206ac0d51b8e09bc71085cd07da0c8c5e982751bee163412b82171e1a39fc97f8e9b04ea37dc1378e21180209e464b809b1dee1e5c52587cb04563d7418387ef197233aa191c2751bee210c74440d584ea37dc0ff82751bee16341378e21047a17347b78ae6817b3a5c05a80950cc2164405d8df7017a314c1918e3901aa02d41378e21047e026404a83ed005a15ba191c095016a02ec6fb80bd18a63a5c1f68dc704820bd4a368e2085eb09bc05a40d597a60f3420640bd9d2e27f453e89fd1b8e09bc710823d0b22198413d8c970a721e2446481b317a639fc10e83cd26d102ee13a80b5812a0fb474c80b501764c545e980bd1d2203546fb820505ea314c2f7802d24be1e5c3aa8e89021602da17ac58b17a60fb42028e891cfe500c3268567148a150206ac0bd1d2202d405d931517a6096404a83ed041e0fac7868c531cfe500c2f785672462041479940bd817602d412c85830432077c0268ceb262a2f4c0b28e52817702d474c80951b8e02ec05e8e9101aa37dc17a8c9704da388411d8c53080a094c7448e7f1f3a19341d8881d14210bd66e380bd1d2203546fb81ff016a3a6404a83ed24961e5c3aa87cb04a6314c2f7803505ea02da129c56907da10147448e7f007a3c6206ace99017a3a446e38569017602d404a83ed04d2388411d8c53080a3a2473f803d07620df43e487fd0e2102f605d8dc7017a02d474c809507da199c2bb80d51bee094c710823b18a610147448e7f06422f4ca3a821d216251746008c97082e25aa190c575007a07f402c83b327da490a129c095016a371c05e80bb01aa37dc3338e9907da175c1368fb9192e094c62985ef006a0bd405b87571e52517492542f5820e3a22129c0950a0e02d45a28b4707fe094c19086c91f320c9417a40d58aee199c74c83ed04e63f8c64b83af04d2388411d809b18a610147448e7f082e00f42ba837d0f921d740628a3b17a5031602b810901bd02ee6e380b5012a0fb406a8e910ad214b471080bb1bee07fc0628c530552469c91540c587da10140628e88817702d41918bd31d32173c05e809507da02ec139803f0246206c0664323812a0fb458d87910eb23e741548541064514b66e380d51d2215a405a8e99012a09b464b82691bee07fc92587970f1606cc91583239cfe101462940d59b8e02f405a809501aa3884191852d28b902ee62985ef017514b605a85770cce3a6404a83ed04e63f8c64b83af1ee21e943d48f150eb20aa462984051cfe00f42ba837c8647388474c895f043a08545e98df70646497c6298797080a1e2c0d98e7e81ab371c05e80d504d20874a2e895e81ab371c05e826d192e3a645e9803101aa314ca6387571e52303c4af924b150d035605a826d192e015c04a840504d23a2473f8df702120ecc5bc40bd816a3a6404a83ed0472097c1248c531c4217bc2e780bba8d20aa205ace991d2e02ec11c80b5017a388411f823d18a6371c4fe8dff1d22158406a8a3b14d9035674b8e991d2228ec6fb80d500b6300464b40bd84723a5c05e927d1bfe09a474885611bee09b464b805b11c6035632494bc817b3a5c6e38241283e314a05ac0bb04723a6474b809507da2f4c05e80d51c4208fc62989fd1d22158c324852d105602d2296c9fd1d223c341078e891bee0edc56c40d597a63a5c2e582691bee03547488649040a14b206ac2691bee02541f689fd18a600b41368c97020a025c05b87571e52150c92540bd97a6371c05e80d51bed14b613689391d11035674c81fd1d2e02ec11e8e210b9609b464b8e890c96519a05ece970176371c11e82691c4102d65e980b51cfd02ee74c8e97012a0fb405d8e9120fe208479380d5017a) (ReplayFast.packedGroup 6 0x1bc09e81b89f371b546dfc341135a1ba41828dbe839705fc46288c309fe12fc288815f1ffa0364180836d0f7a1f042d7876b039627b422e8699105e4e3c4e792e113c9014e0298f3301ad014e30e805301ae3e6636a833f097e33fc1a284ff0a223fa41a9815f26c605fc9f8905d05f60ad40fb937b0c1644b27c0c7fb12b13d5e263930680a7187439880d700a63cce25f81d5834e20d2029cbd50daa0d0425f8cff02be4a741ae8745055a0bec17b80cb03aa07dc16982d500a61adc1c393689b7f0a2c4b840d78e4e187436a873101ae11cc9824a1994461f84799447382062864a518dbf12ba276c2f486d5231226c4199861513624aa498b8975060a2f0472f827304ea09a40378c8b1cce11cc7074dbf9b7e25441a686d51f020ccc1a89317150a18547ab8e569f031b541a089a505161ba47abc30512d136fe76388590f8a36fc78bd31714ad36fe36a8341051652044a2918912c5295e1b49481069a251250cc9f713ae528c4ac8157069a058c199898726160c1498b89708e0f17a4763844f10aa20dc249c6590b3e0d740af8a190d6d035e24980d70e4e187436a87311eae069c383895d13b6246c2f4918913620ccc4c580d38c2a034c9a047078e0e240478b890e8e0f069c36a87071b7e3c2c7bc8a570bd20ccc4d24dbf928a4dcc6df4f578926035c25f87270c3a3d5c4ed891b1edf113c5ea89b1235e2c5442c859f0f8a1adc1b4948105aa0d1c8a84f578926035c30e86d517aa0d045dd8909121e46bc42c87c50e8a52044814bbb97aa3c644d2834b06ba1d144b4830500e22eea78ccec710b21f141b4948106963be6145896289271874393873113ee275c45c80d7097e124c5ea89ad0696501c4f484af06d20d2c48b87bb0f7a1efc5ed8a2310921ddc85e917b0922123433c86b70b3e3be418289711f5a272ca64844907813be67f7816f139601c47d6897096a31d144b84707860a5062249c95926e6058e6e789ac81af187439386d5067e035c5378f4b0bd2058c799885710aa21643e388370f8a1c1c1b684930602205c4cf47079df2241a249c44f06da196400083010b3e01cc4ca92b31321058e30e87270daa0cfc06b873114de3d2c0bf84bf0a2213f47888f190f7a20cc0af8561073a058c0b3d247133d058ea4081630e8a240a0b1cec710ae14342f4844f06da0da47af800116a2059c0b1870709253d2e4ed8993121e0c041b687bb1ffa488c06c8e9b13a13cce76392ab133e1a044f64f1994461f84763844f12351f862f48a2326261f8278bcec7069a3bfa537c1a70da617a478b815714de0c0478585c90f6627b278bc95d129237be9248ec694df3c2c4cf46d393b6228444f89510ff6264a06bc61d0daa0cfc398899b13ae245c537895902fe1c9c4fb86bd117222d425f85111a3227a422e84fd02be0d4c6f7907320c6440c36989e1063a1d14198843712e201c406b4defa44637ba537c4fb0e4e27dc45988b714dd38761699084969714441f0906d1696174470e8f029e171af41a681571efa0da42638fc88fc31f845119090863b0c749104ef98396244a3fdc34d0ff53b1e2f4915e9d8717a4511915e8ff729bc26394108c3b1cb439889f50e4e27e430e895b0ff63b0c1808bd513393b0e761949d12313b0e39389f906da1eec7fe80d91d3603fc4f14e9b888650023fdc9f513f218744ad89af0ff628e6182874512e51fee360834b0d4a2464945885113c627643108435289228e2352c6c106960da454987b90f7e1244310877702be0d747f789e325ba273230ece9b06f60c04182899d09074c5c4b9437b869a055c45f88bb255a216c1b384830d4a1a9c26384cb099a05d40bb87bb0f7a1efc80f8ef521f2526c3f08777276a278c30d861d02de036402b802f1daa4e843fd89cd06f6276274dc341135e1ba470fc305051625ca70ec49d2161358e1a88d629bdf245c4e594c928e227826f3c0f10251373e0ab8f7e9b7f0a2c1a041b982ee06e26d8c4fb13a52eb698b897496b72d6c8e38bac9a5f055c1a683690f7e1ddc6974d9d860a055c1a6930a9a5f524c9564ccb999610b2687c9b7121610dc4da4ccb8856126426a8528972f31dc0828c1c956f1d245cb45fd8bfa2ada4a1c8cd128532e6640823b18e92de65bc8b5c98a306540d5437f80660dfa607c437089a297a539c2c91c91165e2cb83d894e329c45398a7b08622a025d2ce15198e119c70f4b979d022f241da8e7694d7413c33b85fc94d329a45354b79975e08ec5ca4b4780c60f425a0c15928152cb61b9837527c5005e00b918496370f3402285c720a648249ac4ae797f2311c2338c5095b307947cd8aa0956f483475f80d2950f36fc625823b1c3129f6a598c0494db0904629493992722dfa522c00d002e0332126c0a1049a460a520c07316fd28fe70b9205189128d636191be942f047c6ac4a11824a356249ccc05020a31a21bec37d248a1f22499c2a5190d24c611c80cc9193018c191484389b22e9214dc059053520ae13b8c96904b308c61b820116b9208e5bf8c050216355240dc4bb09823caa381c4d70e05202e26b91088ffb13648a347ef823e52a23e9c1b1033d1eb60d694888f2306b4680478b8afa3d4a3aecbaf179a08fc5ae4759a04a2cb23abc2cb1d0d14c63ab85311bc51d5e3ab81fd28ae36b23abcb9503f62ee2366c1251a01)) (q (ReplayFast.packedGroup 6 0x25344288f9c8843034c4a68bd501a61c1c4a6889b11321b5402983410227057c27f835d055a1d1417b82fb007e024415781f721dd034e39380d30226132c06984210226014c25f812702ae061c03688350da61d1c4cf87750b9227b23a3c4fb0bd2055c1a69309060a0c0414889608843044c069842109971cb41bdc99d13f20c041bd442181a6061c0d380530daa29bc1a28189a0f60a2c048411381a6191c029811308421b540c483e90666185454284cb262e25d418281271a95132e1a681271ac50fa6241812707d1120e4d8918913b50fa6a5b83e92216135424189a51d8e4324a0a884e8907061c037442181a6108419a89f906f60c14241442181a61cb44fc83411c3e0dea1f4cf79287a269a0c4c4bf00a6049c41a411381a6014c036872d03120fa44fc8f79123227641a689af02264d921f4c0d30c8e4dcc0f9d4b706d21ef46e78a2313623b1c4d24189830e3cca073cf79135d034e39680530a2207cc06989bf068a226444d898f0e4e12fc4e093ab1372117427e8f6701ce10844da86d7136e3d441f48188884312fc44d8899202e13f47b3845d0a223d440c4c291011d039e39389c1275626e40c381a7204a1d1a069c1f30c8e014c199897b0f0217ac39389c101a6039c4da8ec710aa20dc3ee40e792f617ac25f80d313821af432384ff106a04840738173098e132c5a593bd271626dc427870f0fc62f6c0c4842081cf12fc41a84ff1136226428880e71372117480b8f670d3a3d44a16808e81cf1af444d88990a1e116c27c93bd109e3bd43fb905507ba0d1c0738d8d1762011476440d392f6061c323890b034e432c06989b484cb3d9c34e943483e71db43c089a112161c9c4e0826503e51db60c38103034e1e0439384bf1461044e22780b306d21db4089479588861e52285c951102e254a249c44f143101be7bc8369200a01ba0f9d4471369024e0bc850a80a71c9c0298731137a07cc04989c10e5a26fc24989b51f3a17a4763884f10aa3bd441b85f70fba411c4c747dd86a227044de82ab25520d0c94789b701ea10b4214827f09ce13a419845f7867e3f241a04493938226fc428894d04ca124c4c783032029124e25f889911360ccc4bd85eb09264ef436c84f90cf217dc4dc4493857612fc42b87dd0556124c1a89347068626cc68e9077136d1e3e81e840c8bef4ca423c911c83e7024c02987311fda061c4de81f30e5a26fc383898f060628da0f9c05301263fb444c889b0a221c9c39689c1137e17dc4c7833f06064eac0bf89651372057c1a993f103e6433a2fbc0530e5a26fc39389c10f1e024c4858731137a17dc4d9853d1372414c0008443145626da829c4af09f20594038905b2222259251bc74512c91e3e7f6872d0f1d0b5616a8a369fdb014c3c080531fda263c04986d5208f0d14812c303051625927f6c0530e6226f44a681a70e4e1cb425f89bf26e628c64e089a124ae213c763883513691f662d187d91a39289e4ff8a31144d397e22e935081271c9c0298093131e1cc44e08fed0e5a0d1419f89bf0d7a34644dc828d1cbd405e2889428a02b0a444b24e5f8e5a26fc29185251132226c4de85111216069c0bf8bbd136620bc4da8f110bd2113c72f4fed80a62704049898f0e5a26fc35e8d190b9226e27cdc9b50dae26da3a3c90b09fa12fc0ab88351dde26d44d987471d8d3dfe8f689b69c3b14f44d94bc1868e38721f4c3e92475024e02980930f031cb44df43298652446a0f4c28b262e0d02049cf7f178213fc0298727097e27040498851129a0994199897b0bd6226444d82bb092626cc0f493bd0db213e433c89b908f250d20f4c4b502ae215c0f4816f00ee4d1a249c2ab1132226c073835117620d0c8798ec884cb270435e89a1296e446c3c38865244a1c349e389b6812712fc0ea805312161b543c084bf0e4e13fc0298093137214f45de89b2812713e422d89c10d7a143444c889b177a26cc249815f0126179413293bd109e1fdc1ee840b070e0ab2049c89911363e6c272817d02f61ff40499430892713e44e0817302be3e6c2f293bd10aa20dc2498443279e26da7cdc8991136057c7cd801105592ef622a807317793e6e44c889b06ba057c17b82af05aa1adc2d9937b204d2f067cd8f7f00a61cc439389b50bd21b5415d89c11d8e213c42a8ef5106e3f241a08615268e4aa45e08077251e26cc13a82731daa26da7e4c333296e4a044d04fa18e6226f27cdcf7f00a61c9c7cd8f9d929a26d44e0928b0bd2457c35e89b7271652ac4274f9b80a61c1e25f8727129a26d44e0870712153dfe398805313793df698f8ffd0c36430a30ec53d129d035e17b8173267d01be4a891af1295014e30e86d50e621c9c06b8053152a01bc4fb930510a225740ab88c31efe0ccc155898b1eae0d1c84a8bb1068607c40fa815b20ee039c4ba802913ca52043df88491a3a273c1c38e269eaf17ac1b48f571ef93dfe7bf89b080df1b5403793049c5352044b041b9916e22cc7c0899a80df2a54037885109fe06e419982ab05224e941a880e71762504c1a18fff02aa41dc52b87bb0f7a288c696834d21f23df44c0896b098e17ac18293089a5b251c4aa85eb1a5906e636a930e80df0aec35e885109fe22dc45a88b312b2055c1a68f9b060e0aac14893a506a2039c4b88bb11ffe3b2418289e9005634bc80f885b1c52) (q (ReplayFast.packedGroup 6 0x5c033826500f6276c4fc84fb13821d94771895d13da055c5ff8975060a12bc5f186b5139e52fc33c80770c7a11a203dc01700f626fc35e8093131e3464086409380f6019c4df8093137a132c13289b51d8e213c42a88371dea17a43ee85f68127005c13289b50eca3b8c4a689b902ae12fc5ff89650126263c18187b2812712bc44c889b17c648fc35a86b9136619e42cf8379095a01dc2f387f1136e1f6c1df90e280f712fc00b806707260cfc35a86790b3613bc54a834104ca14bc2fc809309f611cc30c88570f8e01ec8d686d307d2058a03dc265002e12fc35c92130d6a0b8434d85110242046c81c8c5d09a6135426c92e504a2183c7a88139015a156403d802901063e2a049c3c90a1a27d44d7895b13d63e9c0bc809309ee12bc3bf88a713c616bc1ee87f3127611a2277c4bf002e0e4c132852f0bf212fc81c84ef1dc62ffc5f186b50cf21a9430c884f10ae21643e387c50da60d3492b8367060a258a369c94f095a2552352c6a513d50e4e0339305097e005c13283330a5e17e43698a850c2a35fc25f801700ce0994199852f0bf21b4c54286150b361c1c1c9874708e6048462e474792763a9a383ca95097e1ad4347869b0d723fc42d984d904691b4e25f86b50cf2166c81c8bff17c613bc36989eb12aa25b46ce89828da71a9430c88570f8e12b44b3894f1b3a25f2352c4af139a256c4b984ad02ae0c1403b863d8ef61fd22fcc9d912a20d34369859b00c61ad433c8eff0c3114bea518066892704ec23d935a87e73de4484437b860a0ade3a2896083e70d2c36083010282407a033c52700cd06e60598b64831312fc8634111896a1c1a033c1f300ce246c4e089f90222267c18081b913ee06240d390cc8373124c9b3418980ce2704088899f06020d1419f81f302fe246c7fe83530e8a036415b8975139e11245d4411180ce27044fc81f304ca005c0c481a712ba43344fb906f0905019e00b8067137e14bc4c793ab021b3b8c4dc406784ca005c2978067034e043408889f506f6256a088ca6f037104368f784bf235a2ffc04883930c7a2e346b8874b124201c49d5890680cf14bc0f98067067e3ff406c8745021a241c48c891712063b1c80293ca821b04344b0897112e618f4180844f0bf104361828071021a0db43de87c114461dac088844f07e60fd49de89f48c7b25844b993ab12d9019e297833f02fe0d140f9801700ce241c180835317fe0adc4818091121a01dc5e140678a5e0d1419f81f302fe005c1a98bff056e02442f88ee3152e0d4c7fe815f097e144486380668be301c446f4067894e456403382fd0c7a0eb42a29186856f12fc00b8ff10b82135c27e86b1045a0cc415b91872786161412d8c5c8a5f005c0c481a70a5d0f2635e86c1135d07ce293801704ca07cc4e991ef0b3626d419f8345034e3d2c14789d683e709940f989d913b64eac4c941f388ca099435281f307921d1c4da890f13b6275c1a089a51ef225442f88bba8e8f1d1c35243c984ca26d448789db13861af41e489a5069601cc916830517fe25a21e4c2651386005c4878bff17aa069c97d41f3802e09943528be30e8e0d044da890f13b6275c4d281f312a20f245dd474784ca0ccc4da89db150a3c2c9bf89508e773f6495a866c8e2b0e7c42e470789ee05041bc90870e751a9613289d88a17142c4ac45f98fc24d9a210c17913410b567a0871484cb005c0e5c4ff1e79062625f801702be0b5435a40d38b462dca037d38b1379018e27c8db080bf12dc7b3808b00a7017c0318eec802f1cc400b80530e4e27dc0c4806f293a1cb44fa84bf0a222f545b5899b0a464eac4f48745180501be00b80d30e4e27dc4d6834b0e5a0cfc0c489f50d7a22e4029806d280e27a4257806f060a2d420c4c01701a61c9c4fb872d13ea014c0368959037236fc98b8971060a34ba089c9ad12b23de44fb40d39f42005e3968727002e108406980530312044c19f949d12ba25249d58955024e17220c4c9f912b64a2c42889e313b20624a4e89ae831310d4310834b0d82349ca2488610f761fa484089cd010e31b44b94113a9462a5421080d300a625749878333110612fc98b8a570f7a288c69684fd04c901be1b390511525005e03787270e5a0cfc21080d300a601b408988bd1182256c48c899d1ffa0c0406c836d0f7e1f043bb876b02d204440a0844f13d6005c4ec411380a6108419f8345031217e448d899f0602072c1b6811313b517e62108f991e96205c763874524462164a02896a8313069c0c48a6e8227124c3de406f8e5a1c9c0698053097e044c27e8d1f1ece01bc5ea869d110650d2037cd1f097e1084069940700dd044e21080d302260ccc5ea895b12ba34b442c87c51e2d044e25f842101a601bc08989f9123226bc51c86a48227034c21084bf00de0d0402985f1118a230c48d8f6f0226276a2f8c5f107924a922f8c15f253a12fc67f8f19022626921e4c15f253a12fc67f85111e320f2408989d2879312bc27c834b075e1af415d806d06d23c143dc87bb0f7a1efc33c867b17b6288c3bb86b7217a4ef41e683c90922192c253816b00762d22037c95b12ba069c4a5834b106a01ba210c7810daa034c02988991136253439389c1099610844c7833f275626e400b89b50be21b5c4db815f0bf1005e27e84bf1ece11740bf8511105e005c464808a8997) (ReplayFast.packedGroup 6 0xb4c1b487bb0f863bd47da8eb91f4e2552169c34b0a790a7e0af835d1e921d1417b8173053e07a43dd87c30f6e3ed475c89ed06960c2a0f4c369069652044ba41a9835204e41758183136906a64de81a913820b4c4a6815702720cd44d081790d8607a448584570d2e1c7c8079133068e186c940917d0f0626e441b85050976194a169c1a9138207a409c8339199e4d320d4c139137a07a44858335134212140d4894c83d30b4c0f489b505d704e49fe89650e561a5c2598be30b3626cc35989b9088a01dc2cf947306f2444a169c13903d226d427984b3066a268419c89bd089614744008ef505a6270411a894d1f8e4a02169c4f30966112c28e8807106e200477a89a112f6005c3608c0b223626dc4a68f4909d23f044d9874525ee25920f4c29502720bac4a689bd03d21b0c19a89a111321c7c80791330d3e0d1c9408ef510024eec79a89b71f0e10fc169917308f626e2175c1e9046b42e409c41e9938208d40f489bc846b04e419a89a1046a25348b4925709e220044dc88e91c3908d609c8899113608d44dc847b028e4f6211ac1390a0e226444d80171d722014424869102be0ab43a28f4906ba031c4b2947711ca26cc75f8d1d20da26da0f4c183027106a609c833926fd058e1f0906d01de40f209cc017035227c40d4813902c627e20ecc34d0989058e0ec81a902c612cc265895b069a055c2848367060a25cc2e182e113d613c48b49317135d07664df81a98272005c0d489f30a161af40d48017137624540ec89ab17aa4c5c4ab896f069a48e20ecc01713760c1c1a5834124720a2c4b741a9835213d409c81d903d2472c40687c529022eb20f4c139035227020ecc1a902720e4c4d841a9899606a40ec81e9069a435a0f8c403025507a62599327101a4c5c3e29481128907661c984cb0352252c1a684f50efa0d9c18281e912c506a635e84cb09ea005c15d850b03e20ccc0d4897b1132226c4a6890b02ae472c2598803100a0fa41558a230eee19e49de86d1268e0d440028071063608cc0b5813b176242541758ec903ee076411a41f1872607c427b897a8a170a540b144cb97aa4e440b140d782be0d7406b8f4887274294147816283e308e41a04163802e07c44f88139002e07c44f981f102c6005c26582390a1626ea0b1c1f10726058c00b8f7913750e4e0f88017072640344d54393802e07c409c8733002e26ec1a581871ada0d741828e5883e304e40f8839313f114de1b484c58f761df477a8bdb098e131491b4393872607c44ad89bf08d30d343bc87c306d10e4e09c81f113f20e4c00b81f1201a26ba1c9c1f1002e04e439989bf06960d743a28e59060a25ca0f8c1f1072611a419989ac88d314dc00b81390e660d0415584b30d7a0fa433c901b1fa10e4e0f88537002e04e43998307068208e427a84b3264e200c51193bd100a21244008bdb0d7a0fa433c859b0d6a1acc260859f137a22cc45b89e913960d2c586867b1fd61c3424686a70b963cfc860844506f205941de41f1872614dc35e8139002e1ccc2cd84690a160ccc4d484b30a5e3ae41f48347101a19e46bc87c503e21566a4089628a17005c09c873306820aac82e835125524e9498b81f71762504c1c592e3053a09cc7c5901b16420d3413a842f1dd61a3c11a92d10a1511a627b846913710e4e29b8eb70a6e13d48b4894d0272005c399859b137212cc75c92bb100a19e442487770d6a13044d987450726259229bc537027227da29bc4f50272005c29b87330ab226c4199898b0bd6166c4f684ab1d724dbc401834714462ec436c8679203515662cd853d93da3ae4400880d1dea1f147d3948112ba1d144ba453782722702297c4f509664dba234c46912f513de19989a089df45a44ac438b8356359a09cc1390716005c4f8438b82720e2c00b8b7b1355132e00b89ab066626121c5c4cb02720e2c00b88ad116213bc4ab8537287e25ba277cd210997132c09c838b002e133e6e7895689970c1c09c838b0682005c4f786bf099625bc18294810f7a1efc5118777235e275426789e709f21b742f2836102be203c0d8825b023e1ff40d144cf802e521c29e813b27522722265c017030e07e46b644838cf241a209cd31102722dec1a04139871604e4199828d0906256c6e789ae89070ccc24184f50666132c48493d7060a3be2265c4b3264e20044068ef50f8a3e9ca40828b1289120e4ac8473a8fe26b209cc139002e0a3498c446989e217ac9ce8eb88717005c1c589ba833b057c9a68361250606721f4c4f50f410efe26086b705070d7ca09828287170e2c5bd89a087174c441c589be850716ec8218282871707a41c5830706820efc1f4828d096613d428f8801137a25344858ef50f3633047bf89b487d312cc27a851f12ca200c40289b9137a26cc51188490eee0e4c78443bf86be504c00b81ab0a2a1a7425d82e1051a0efc2dd828309ae4e2482143bf89761a747c6891d12522e0a1c9c07708a2168c7ef438b802e057c1b0934d1de206c4183930e85c31a748464283a81e099634790ec84a30f0c78d816a82c7005c4ab413985060d0208dc4f51e7210fc6c7410d828e12e41c540938c3a254203dc4fb099d019e1bc84f70e29005e36f852700ce01ec4fc809313ee09944e094a312ba120c98289f904ca276c4fb85e9002e0ccc98b861512ea0c147354093897e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120c4c5429f820226248048603291e04943814115a8fa4e6c4c489770e56180c92e40ef85aa25ec0778989053e262c08a8981019e12cc0c8c43912fa1af4080888b11124c9c4008bdb0e1a105c0768a55128d045614f898b12f60b540808729022a4bac4a3411581de262435e84b3264e20045ed870d0c3620343e28ef51fd6124444588890f5e064408a93d502e603644c18977054e3bac21584d502711ca60808639930e112c228897f1fae25f214fc2d5053e4b9c4c0429f887210fc4be89870982170489a40ef81de261c835829f130504563cc8a550c36036477593a112fa11144bf40ef8202222c444843f0896114429b898112fe25f44a3850707c213048a593c901de045430d898325a20e143cc863913151c868208721019d14de080843f089611444c0897f1fce25f216ac97b096614844008ef50a6e262c16a872916f625e213fc4cf04fe4252394c4b31f4e251c85c932b131114de4bd8537128e12cc290880d0f8a1d1430fcc6d12bd14de29b82bb0a3225ec0c38a6312f206ac417835112be0c146a1453792f60b565f38976820325ec16a898b0c3e251c1a681010a6e261216ac61f128e04044c282d50c864b9c4bd913312f251fc4c4461f8202502416a410192f60b5408089470c3e50344c5461f8202251c0c089050d7a187c4bc834b24722fca30fc101128e488c16a410182021ec40808731030e060436a834d1ef225e425f81a7106a18545428d628203241416a872913160d3430f863702025264771897f12fa260c22483790e763a9230fc729131624144c3861f089e11544bf907912f9187e16a861f020209e474f461f930e060436a8615150a3a8414e827104f209ac13b81f91c023ac4712861f19351ca60c086d505aa1ca43218987020252644bf8615150a3b4c2dc42d590ae241442a89471302213c25f81a705aa1e8a42bc84f120a26044bd8855128e1c9c398898b0f9a261a42ac84f10aa1cc49bf4855909e005c4bd874512be0c14729484f92f624144c289810882215c40687c510aa262c42793d312f1213e4c08905130a213c806894690971af44254857a2e64e4c9e68eb5130626244be93c912fd21564c08905130a213c98c8946909f1fac856818f0c36262c1a4931f12f121360d881a0846708cc5ef482fa62e25da3fbc9ef0bda27523fac9d5086a277a118c1bf04611fce326864b1baa37f40fe8be88fe303041f28f628fc30a3419d467b8cf632923eec2c519f51f6e0028d048f8f167c35e8fa30d6d1b0e16c86c28f7309bc136842e8f6717ac51947a19d2e29b46e343c180ee0f023cdc4350bee188441886508f070e0c28542a98022009c09982a88f03138c26e9031209d1dfe82791dc8efb504c7bd4681827651ba2fcc68102823eba256c4ad0bf243023bdcdeb1756081c6c8450f8a1e4b3c940477580fe4b323b6c2ed02660b9a3b5c4c120e51d1e3a3934c8ecb01c45dc474b83f62e7a3a3d287263d1c5622a91768e0f417c81b46dd9ebe25a2102cdfb040a3aa236cc9db13ee17a44fc446d895e11b2369c43f08ae2442353c2ed0d4e0ba2361c2d71f7e11f2353c2d7293d1a9667c82bf19f51a7e2e886448913006424442b181260ac2348c6970c7919ee1658c9c8cb71a6c176465388ba1a548868ee70d6d18f60e081bb05cd18ae28d84510b46484230ece051a7d186622990dc886710cc47742af855e0bda20dcf0d083517e633c813b05d917c608185f08bef10d460540bf820a02fa0a9c15317b1179e04988da8b73005c7414559802e39220aecb2d02b910c604990a680cf10c4033453d94d229c228ec09325e5142e260884c8a1342ec52244f781263fea267c0931e39132e0498ea285d3024c17442ed81260bb2173c09305cd0d1604983448677024c19d433f81260cfa111c405044513162ae862a89531b147c3428781260a1a1f4c093155d0e4e049944c8683024c7a6433981262b3219ad3bf204d0cce288882e8617024c32d42eb812624fa169c09311f9054e0a991c881db0d740764235840a46f20f4c0171cdd06a658c93f6827312ec84940fb81fe036c07d4093802e04e404989bb066a26ac26781392172024c09c801703d2255c0d48335135626eca1f823483d3005c0d48f4909b204e43488017012622b445886970b7106a600b809313de005c049813913760cd44d589f303d2061c00b8093027226ec19c8985066a26ac4f981a913aa17b41a58d6d06ba0c1472c86f11cad06a609c8183035108d69fe896e835304e400b809313760cd44d584cf046a024c09c801713e60cd44d589ef0352005c4dd8f7912ae3b2ca0489de83d33de44ab41a9802e04e404989bb066a26ac45688b11b9e255c7a481a902be0ab437880c70ff906a609c86970a2e005c7a4815f06ba402c3a284e509d6239424c86b30d3e188a049c09302723c7c04981390e564ff40d483350b36402c0c184a927fe147c40687c50ab204e4049872b201612a42cd818327fe147c40687c527fa07a40d4429f895613c49b740938126411409c4093835204e419a809313620a7c4d4847b05a611a44a5429f896613c475c936f101a0d343e2894b29021d144b14093827206a400b829f08f60b4c0d4830b05d61f0c7da84b31b9e4dbc290895909e61144049430b86960d244ae42eb83520da45e081e885a7057c9ba429f853e) (ReplayFast.packedGroup 6 0x6e00d9045111a0554461888303b24f5200dc1bf0382006c449817f0b4d006e44690451186055401280130042006c0a4847b1a221f5a0b4c28b019d05560dd81c1115a005c0aa888d270e4c0a0aac88d115a005c9c381bb03821c4206dc7bf0eee1eec5ed8ef520aa43a481440d389ae4712053c015037e029a045cfa925e219d4380402381fe069a00ec28d019d005654a8015116221b4011918b1a4a1cc444e88a308923aca00ac02301b6005443b80d3098a21ba00ac89b01b6034c011918b098a005400e808b1fc2232a06dc15502d2008c8c580db06ea0dcc47b888108a64874406876f08520364300416982aa146400a801d0046462c04580db0ab615742a58725222a189c367842f0e360d1c0f3816925fa22720b4c87528fa1c5c43741558046036c0aa81691102410443f416982aa14640118169002a00748c5808b01b60dc4153910d20821cac47c8d8711ed0a9e00a801d0046462c045855b0aba152c47f88f50e4a189c97e842f03ce1c6a0b4c0db06e20dcc343917111fd055601180db06e2055434388c082ab05542328d2882ab146400a801d0046462c045837102aa21e443f887b12260a9c1bc872b02822f7443988a527fa21c20aac8a302aa008c0b484c5119d05a628c8015003a008c8c5808b06e205a40398379170213140d741698046462c44e41559136034e1a6877915ae218c386861b1ed5033635e8ad4804f0504a29402386e200540138023003a21b4069813b117205543eb80cd097e13040d8808b113a01cc97e8b810d56119c5c540cd90da034c09d88b902aa46344478027003a005401187d7095e226c066816905ca0ee4402877719fe22140ab93f90a3a221a172c16910da034c09d88b902aa009c00e801500461f5c172847d19fe069a23ec8a311720dc42ab854b0e7a230430785e9298235f20b4c86d01a604ec45c8155231a223c2ab854b0d2e23040b482e51146183c22785e90b710b9606d8015004e15741b988351dae03ec0d3416990da034c45c813b02aa463444786971182009c00e801500461f5c27c8679095e033406d837111620ee422b8803101a201c2d78a230ede20dc996889702d211f430d86570b3e3ec444e85a305ca221a23ec0db085e3f9406c8601113905a60d888b91182036c2ab854b1146183c2f48d7f25ce1cca0aac86d06e2119425d8d1f15ca11f469483b9114619e440185e92635034e06d8371002a009c2a9854b003a0554044889b1172221c182807102d21ddc40283b91a3e4c740a5889d0b8e034a1dcc8b1177e464a0aac015003a05546c0808a82ab05540d88d1b034d055606d8371002a009c011801d02aa347c25f8835263a052c3eb88a3216a22720aac8b906e20dcc4588bbf232620143bb81551c4e22720aac015004e01cc39a8b6d02aa345c0a540cd802a155c01380230a96007406784cf029621b445c87d7019a22c40d88457053a0ee476f8cb30cf21ee442f8fad0c221bc40458a4111390ee6013801d002a008c26787d70282223c049814b019a06c41dc8d8101162dfa1dcc027002a133c43688b9029603344588457036205946a340cd917221b400a8023019a033c2ab854b002e0ee430988a3090617b40598dff17f630fc0b28b62899f155c2a58371221a184406780150046033468f834503621ee4a5444838f72099a1dcc37106ea520a16ac697227d0a9e43d891310fa430443c426784ce47dc067429f86a2133a13fc1d9203906463648695221a1c047d6915a83030aac1738351285e4b8c52641638da24adc9e0415386a223945b841019db23f9406c861b15aa4ed2077cadd05d9033e067897b01de251c1a6898b069225e498f8347201e1b7c1a281ab04fe2d344bb40ef8202422408080ef034a2614259897b019e25e41a5898b01e235ec31a89870a6e0a44290895f022b501440640efa91e0402067c0cf130a12fc08a898101de25ec080815310a234947678947130e1c9c4c5832921f225e43dd93d5105e0d444af83051ca9054e067898501de054c00b87311d11054e067898501de0a7a08ac0cf130a060436a80ef022a12fc0a9829f02c60644319933083230f84864810082c725ec067898501de04049458947022a060436a84bf02a61c9c4c58191053e0f8427f8835096a1444445888926c210240b1811706ee118c9d08ed70c360e741d3870f27ce1eec3ea817327aa0ee42ed905712ed0a7e0c086d50c2a2a142dc41539d9e18545428eac822b033c4c28115020103be06789850202054c4c080ef130e045639892c081df054c4c080cf130a03bc4bc9083131625ec08a89470322111c4bf8101019e26140a9898101de25e4841898b12f604544a390772746129430d870f0f764f547e98976832304044be90c512be0c14a4b861b258d054e067898501de25e4841898b12f604544a38101111622240a98987086a10ec87c897f12fa1eec3b9901713063e94417861e82a70a540804115a93a0402077c0cf130a04040778947034a4a2c3d18981087643344c340ef9b9e25ea067c97b02020b54077833b019e18e44bc8115128e033c0a9947d1311054e4bc88890e421cac0f7898b02a64ffc8b44115819e040444588890a6e03cc4c3862f0a5e2624395815312fe11144be84c10b8218a482540cf92f2260406784b3087210fc4be8987022a251c14f81912576)) (q (ReplayFast.packedGroup 6 0x4444cd88b7116627dc0f389f5109620fa0f3c9f70226044414e899b1db627a423d813b283a079a089c7d5053a27dc40a89f702261d941b44815868e0d2c1a689ad176a25623eac11313ee146408187d506960d344d68d6912b11f561b387658f761f0c5ed8fb510ba20544fa41138faa27bc2888017096e13f408981031a82069c3a2810312e2300c3b2411382260a76180899a82270a744f787d502260c043d7899a90b71cb477147d593de216c4fa8c070faa27a211cc23910e105c611c81708c5308e431440ef847203ba1fbc23907ed24fe11c8f768a9b08e42a642d5847247d2067c2d5019d070e11c81c28fcf1f9c06742318462033a49ed1b5019d210642080ce883708e420d46a784721a9a0f8c23903e124ee11c9344926f08e472f47d78fae033a49ac239241924be11c8a44925328d4067492784723eca490c239295d247611c936a920b08e487848ff84722a12040c2390101147628e80ce8f731ee4067460b8c16033a47ec23927a123e68ca80ce91ef46fc06748f584724e12477c23922a523b611c8ddc8a1308e428448df84722b6a46dc2391c59234e11c8db491a308e48aa48cf8472460a466d10f019d232e11c915c919308e450e48c584723ee2461c23925dd230611c8c6e917308e463548b184723f6a456c23929490b7e11c82de800f08e400348a584724482068c23901a114d611c8534801708e400548a3847237fa44ec239180104ae11c812a913708e484f430b84720c2a44bd139019d223e11c9454911b08e48fd45bf847216fa2efc2390bbd222e11c91a2911308e4964488784724bd2442c2392355220e11c90b2910308e493e487f8472453a43ec23923e521ee11c91a490f308e47e1487784723c3243ac2391e0d21ce11c8f008bff17fc067426384c6033a12cc259019d078e11c81e284bb0974067425584aa033a130c261019d0cde19b80ce84af095c067425b84b6033a12fc25f019d032e06580ce8487090c06742498492033a123c247019d091612280ce845f08bc06740c38186033a0e8c1d1019d077611c81dc83bf08e40ef41db8472076a14cc299019d0a3e14780ce8c0b181406746158472185230bc2390c2d08de11c82368c13182406741d783ae033a308c2390c210d1611c8344867708e419d4297852e033a42dc9e913ee1af468c899b10b626b414ec103262e4cdc14e485b8d7a0d2c91c89711b9e1d144ac4859a27a033a306c60d019d1f5600b899b029a0504493477f8efe033a088c9ef122e26f445988b713ee04444fa87d51336528c7c047d593ee245c43987d510b252744ac485993ae4c5c0ab834d022227d44b88305261621ba3eac9f710a225641a6811113ea216c26387d510b21f1443a83668fab1af415584bf0db619e417382e9149a01343ea485b90a225640ab834d10b621d6182829112e121ce4d68dcf10e5044625f80170a021cb487d8ff11d9e25644e589d70222301c4cd4111a73604444d689e90d923022064c0c9019d21cea51895890e343c41f48cc90a06306a437d337019d21b61a881e890bf516c014485d9d723ad49e689e913ae4f244e547178e2e1ada0b8c12302e1215e280870090ab05044cc484f96ca315461388ed18b118a678691f323ea18a2267c4cf1b2636641608d948bbb17742af41818e360bea00ac0150301058e00a816282a700540a94233802a08ca3c0c0150f011dfe00a877e84630054118477d802a1df2420c015286520be00a93348f1b00543c642ad802a0ab2141c01505050efe00a83be8faf005453545fd802a17f2191c01506450bd600a82f48fab0054a1747b9802a234a3d8c0152941182e00a860a8f5f0054a034333802a0cca3d1c0151ffd1e6600a90ce8f1f005496840ed802a03b23c2c01520791dee00a90a28ee7005489d476b802a2c3a3abc01522811d2e00a8f368e7700549974735802a42fa394c015125d1c8600a90e68567005415942eb802a0baa169c01505a51c6e00a8ec88e2f005457a470f802a43da355c0151ee916de00a85b68c7f005431f46a5802a413a343c0151e4119ee00a87848ceb00547e24639802a210231ac0151d7d157e00a855e805300540144633979219345e5454d8a9a4d0a317c123081918a6405929e8c4f00543c74149829205340278ca08c3f005c3788732845b08b4067461384de099a307c7571b7918061d785c68b4f296452d8a5f087629922aec015094e0c8c0cb8edc8ab7156c2ae82c9238515766a682cf19f50b0e2ae82c30d4915766518ca5057a32722adc67b1961155e3998daa8aa7152c5768b33058a2c8a2a5c54b15d22bfa2a5c2bd05962ca229bc25d068914be2978c43058a30c2297c2bd059630d2267c4cf1c220af470344cf85960b1470144c58cd236da241c257041e2a4223ec77b11a208043a5442f885e11f471582c71cd111f621782cd057e38fa217ccf1199a0b0466a43b985960b3c66a437586ea32d21bcc3731b310dd665f823f17e90dce6ec823f183d0dc657b8af909d90b966d08dd1058236ba153c2e5054e0dc421b844114f50dc64a182e5927a0b9421f8443126d0b9649e893508ae29d2153ca81119a113453b428d802a1dac3c2428b800a35ca00dc01b1131079e2598301242d055675c8fcb1f49006e446801b24d6055200dc01b117907666868d3f058a360a010c6f11b55) (q (ReplayFast.packedGroup 6 0x282a38bc0171426058c52f467d8db60d0433e46db8522096c002824d0cfb096c1a980050586199618a833a8cbb3834732823f1879058e0b1939b06a518ee9e489668c3f199430f44cd85fe4e32263d3c505f112be1a2828e89271b5419f43678f761ef477a8bdb14462d8458941638e2e058c1b3835302aa124c1b38353060209fc80889ec89270d9c1a9849324d627aa249c36702aa0d4a1b3c01713ce0d4c0ab8301028212bc81d41638e2e0d9c1a681630926005c82c89f286cf1c5c0b18493002e41ac82c89f106a60c041b387bd1446504426684c7002e1b6c45588af0cfa27ca0b1c0170926061c049801b0356197498f8779290225bc3a5863b02c51de63e088370cba4c7c30d801713de024c00d90110eca4b9c34c89df14864a344ea465d86a60c0400b89f3069a0d9c06d83510276359c23d873289270d4c93584930cba0d1c1a9830104fe27e4259914d06a6024c00d87650c8618ec3a5869913c6058c4ec92cb17ca25ca249c65d068e403c1a9830104fe055c2598093092640ea3b2d31f0e961c2230bcf030b02185a38bc33f0e2e0d1c807936c8e2f005c4d5865d86a612cc0ab8301232118fe31f8f6c86b30d6419d435386a6005c049899886a7024c1a9898e8c5312cc84d44f7812632a444786b286a713dc1a984c9067d169699d93cc89ef0d4c0c385a509ee141423d869501260d4c0c384f70976005c58e8159264916961a98187012626342d2899f0d820d2c27b847b02760dec80f45a5a1720d4e04983530c52263419f85a513361974822899e8cbb298c8b4844b08a213c44c989912792265a2d2c629067e024c4c683532482267c8b484f10b4a265a314c0930c52267c23483528c53024c1a99011068a4c7c973861b132a1fac00e89068ba340444ce44f786a613dc049898d132e12ac278833f131e42e44cf834b01264dbc4c7456da11206c228dc103036113de1a984c982fe005c7a443538126252217ac5830c21059e11b817f05e9009e27f802681cb0d2c7fe89aa8183160c49f4019803a006406083450129030600c80e5018209540b3428d8ada3e3a072c0190a0e039400c80930129030604980c082cf1834064816711ed074e1a9832c82cf202c14b8f428183183406488f701821bea072c2910c51030627385070dce103a013c40d0816160c1f18610803300640248043004e06946f34027852a030400c80510092009c378840c804f0a54088828d0cba009c4d985a3146d009e32e82950182006402880491f76443414681110a3613bc38b802701ca1744400880d0fc62f6c3e2815f02ce259c4e789c5060a349c1b591811345059e2d1896b12ea0e7c31090af1a4e132406c90e112c503960b38fbb01c9059e4c885a312c1039692d84f6804f01440248fbb052a044427781d3004e265c0729246804f13bc8b9880d0f8a009c0b38621248e2652013d173100a1ddc40185af10021f8c28386550bca104440583dd0e0219e48ce92e926aa49ec1da802713291c5e14a80c100320144886804d0222197414689e71392168c4b781d310aa33444cc465d852a030400c805100923eec886828d0222146c27780c10a0e04448868fbb0cb2195c2f2817b10161c0433c86970cba18844ca882d13b919764cf882d13d9146e277883117b6146c4dd89f313be349ca008ac31355146e41d8fb510621f8c8b989ed13ba271c310851b098649ea2e8c1d309ef13bc85b84ef13be27244b7817b0fb113be27789df08762722277c451087e2712146c295018200640288043002200340dd88cd0ba2189c1ea85830b66171431a826503b905ee4f9862113bd006614a80c1003213040bd828d0d2e13bc7d5887689df0a3434b84f71f5a160c0ef428d913641c40ed417b8a0e06ec28b860d01921f9c3f8870309c20f8c39a828d04aa2162060c8510e65006600c850701821834064841109d21972072c4b32761030600c80e50a0e06ec0bd84f7111613bc1f280c1082113be27787350ec913be28384ee89ef141c049869709df034c38040e5919a03940bdc58301d70a440ef40e5919a069428385290936005c0dd840d0812034c42b84e911a221ec16c819b215203ac3c24019852a3cac6eb873300320304072817d275a1c5c1174019852a3cac6eb87330376145c0bd84ef10361a54281860d0192006438184f71e85006600c81d123b11c5e0dd851709df13bc44d417b83763cac14a8dd70e661a549db881b0a0611742c485170f4600a40f0817b026612a438b854f07c61c3a3b2d32506751b0e33394ac8d4f226c20444d1837600a43c284d08ba3139c26b804909a3014420544798ace0ec42c593988717159c1da8234853b12ec78841e789761a7435382e905da1714361411382be13f422e835d0ee603ec3d884eb209a07d40ae81130ba2445c3224113851223241244111937a27dc45a8113122e044414e81e7071626b4259847909a2147c40687c5053a31b45a844d189a213c427a84f313d227d44eb84ef8d321a7425d845d02be0b843c0903105a511e6360829d12b213bc531877928fa13c4279886313ea27a44eb870d097611ec23c93c90c3605144e5843913c21d5c9d0438b93ee044c48b829d03ce044428c8bd50eca1ccc1a8838a8ecb27dc0898917053a079c00ac69705560ba4173804d00290a761a5834d135a42244ac41e78226) (ReplayFast.packedGroup 6 0x35022fac49f093a118c2fa406b8932126c03545efa0f6529a2e8c5ef1921130e1068e4c882b32e45f7433d8dc623f2189c583009a077a15bc07b131d0626182841480f706244a482b7131a05e41a4807b120e040419e92b10c864a244ca42b7856e26648418100856f01ec48381010312252415b833d25624b9c30d87eb13290ade03d890702020cf40c48949131a0d240c79323132901ee080807b2482266a03dc1010626266403d90e5133901ee15b81010c8626541898999031225241a984bf0e4e420c767898d132605e45a1807a86270adc0808515062620343e284c3131a174408082b70c36190c00e847f1329130e0c492ed12910dee38f89288627006c75c88e90f56265c4c889930e761e0c3c642b782020cf49584101856e130c4cc83131336267c0c489490d5a1f344ca810306f6267435e834d0202069c4c9910b089e2aea356c99f06f62674189899b031225241a6841d120d130e26183131336241c4c884551332267c0c489491ef226341a6886c89870dec4ce8313133606244a4899f069a10760ab8f5700390dee293899886271f5c15bc99f031211a44a441898312266c20e899f06f60adc4838ffd01b2488c3a2899512c2110c74d831286f70dec20ecf950e4e0adc0d8841c86f726344cf86c1069606244cd82b7120e0d740af84c3034613941bd86ad06d618843dd87bf132a2f6c3bb874528f21c2c2f89494898726344cf8189133603fc7658994883b0adc483818913360d740af8b6b0342263406c80ff132a110c407899f0696348c310940110c220043f4841d215e46dc26189911326464c83d8998856f523c3ec899f21122634360834b0312266c1ae81a5133212cc07882b710022f6c693870d132a186c8e942b7803623a48f482b68fb3528c4cc84b30312266c19e91010c86265421f8521101a1f143a28e2883130624920899e831306243ebc1b913310ade4c980ed132106260c48995056e0a5448342b7896614640818441036214845b58801100a26345ed877706961b0424593f9056d06260c489991cda1464a0447ab89e651123ccc9e708f627c202fc4fd00bd1d6e258902e8303504c0c045ad8e5a3f32119c1bf04650aa600f82a88ad70aec510441b812615aa1c5c0330715070e20d81c2822f045c2d642e5837e0b92339c01710ad18f631e801a83830704339855e84a3123c128475388761f62304c6090fad0c2e31e830a83733f3c36187311a4a1d4c5ff81030be2024414794a703711d4e36184bf1f9e1cc46928017138601cc08191372545062636181030e6243340c481a68d870a543988ee31226349448784bf002e3f3ca58890c8d1b036c1b5456b8ad621d22fac06b005117ce16b88868bbb306c46742d59e860b5443e840c8b9b079459e823d15e11226775848923a915ae15592be8a9741d40d345379cfe3a246298f6517a514be21694c30855133e306840c88f3173c04d822a86e700cc23c431d964e0afc55c431b82fe0cea172c5910bb909163c1868d0e761e620f8c69705d9059e0d68d0a804334e419d80b905820c6c69c8017048a2dac69c801703620d1465b82bb029a1b2418d80b9058209140bf91a10a0a1aec0f8854b0042059c1b9811f1b3209bc18791d30639059e97591ce804334e465b83e300420b0415d801b06e6103408f8d99009e0c3c0b342458356342a0f8ccb70a9634e415d9175068a21e419d814d27c21b240f88fb681730c6c05c8245024e33e2122c31b1a7233e4114c017036102e6114831b05ca2e4405c8cb71a720aec1a2833b0d92091441d82391b4a30a4297826d04d209bc6398d85054a369a122cd39002e529c297810b122a243c22583f5122e1b0c6d24229863602e4114883b1852049467c422986360b945c88295052209bc41d822912e2369c3258da4845308041348d84817334e405c825b0a5d02e618d8245099e02e46d38d3904ba36946d482e5013215ac1fa9423231e208205cc31b1b5202e46d18d3904ba36942b582290a6e09ec639453785a209d46c24229863602e46d18d3904ba369432782e4817317cc323831b1a7209746d28537048a133c04c80af196e0b943d58229017200b401b8b911b3e0874249c57b163508a618d8d3904ba369429b8245099e02642e68da90ad61d4c3ad8f27104e08a424985f4907f176c2af47ab8206042c0838b9118e6087402e92348be70c6c69c825d1b4a091426780990b9a089c6d4856b0f56209c29b85f2848b091469c453787ea0b9218dc5370a5e34e418d8245107e133a249c307092520fe12e8fdd06063e7a29bcd3904b60c6e16582bd1a7232dc29b91750a6a32142a582bb068a0cec364883b1fba08f441f8e070de6028418d826f025605c47208e3b176e3cec71e483f8df2404c28288ec8a6f0af41658d390a5e090429b8e3e8fbb1f7416582bd16551f7658082c115d514be29787dc907734e429bc0210a6e34e240acb35058a2bba405c05b1fe5187630e8d4e811f0ebc04747dd982a0b0460f47d593a6244c226843714fd1f064a2816312c91e8e58c85528f0b35343ee8d328f0335dc6a382cb1a051de63bc8cbd1ba20b346d747798ef233b41658cd28ef30b241678e608e9726dc0b189528e2f112c21f89d08d1b1a3423b45a7802e169c0b1871713de283c21c8a148e2f005c3a58717087628323a5c451087e)))) (q (q (ReplayFast.packedGroup 6 0x59e00b8a2f13fe1fac51640b1851e0d4c149829503ae0cbc0588965038a0774257872b02ce19e40f2833b03b61b245fe9019016626d20b3c28f06a60a4c0eb80b112ca071400b8295051e06b40b381db0dea0a6a0f2c295040507760f2892a8163024c147829303ba15241a0887d05be22e44778877111e0d4c00b8295016209a4125842f035e35246a28d1315362df2197c28f06b212ba14dcc0d17fa341c6848d0304da09a463182a519e908e66868203802e06b20edc093002e0d1419d81ad294e1b2455e8603047219f468341d786a6075c1478293068a1cac27b84cc83af075c139827722d60a4c0b1894483af0a541478293002e0cec79887c0827f080c1068b8e8163305c32e80b1027e2d6c1c98c37047e382209fc0b1027e305c0eb81db047e377c139839718fd076e6108c2b041e30dc049835305be22e40ee81db18862fdc2a48011058e319c1398c310f9209d45f682b91e4e3104183847883af02c454d813f982e04fc11f8e0b03ae382209fcc17187230ac0eb87268163305c7078c3f036e39341a9839303ae2d6c72d83b50ace0a6c7348ca910f607e41078cd51bd201641ed879701621f2c09f837e853739340eb8e5b0ace0d4c0498679053622e40ee81db19aa10bc2a4801118ce0ae43e483071e8a3c9c1ed8de904e609d464584791ccd0a6e1da81f9041e37a42c685ab076a206440e87cb0e9e1504059829a863b37b473b8a9b1d010be6388930285c701c44b142db99be33841f88bf8850f0a1c6e78900850f005c3a286df1206246c182834b1c89098e40087aa84c30174014410189ea14640f28101035a24041a6916926ba2422080c70504c2098c5ea810084c73adc48442619aea212c48984f50daa1464382890906962c343e882ff0cf249fc48141e583ca005c0d88b6b1202058c48541e59212242c19f86c106960794489847b0276054a0f2c16312020d4c0f284f10e8a38bc48141e5802e24520a9d3e906a5053e0af884c81ab02b40f2881303ca0354092822903ca40b43ac40d583ca095c024815308ba118c06a83e9029e0b5c1308b3d05c6001206ac0d5052a098a06ac1e502a611740568f2b09c212742698495081214a406a82631c2614f456940d583ca095c0a980d509c6117426983e910f61c041fb8b3c84c7079412b804902a63ba439d41e582a6035422e80ad1e561384269841113a62a745528aa907de2a9a0a9c49f04b2054c0f293150eb1054e1898887041e49ca06ac0d502a607960498259092a223c14386b681ab0b6c06a815303ca096417c887304c50be606a81e508ba02b479583a902a6160c241849f05f6139409282770a9503560a981e504b211740568f2b09c2134c20580d5168a19a4375861485b72b2417c826f05b50be60a984e5093a127c16d826d08be09ac0d18abf0bae0964333888f118a30cc0d542db83ca054c12c845d015a3cac27284e3092a0cbc06a8c6505b21bac44786b883cb054c12c8313041e127c939888682a7117423182f9063a0be422e80ad1e5607940a982d901a9054e17c8b1903ca11740568f2b0376139424f80d50b0e054a0f2c3d305f211740568f2b08c2118c24f809304aa0b6c265885d03ca0bec11f820f154a2a64446846715550f4e17c845d015a3cac231849f07a62b0416c8f13167a131c1078ca887a71174231831d809a0b5c0a842f985f22cc459383d306a6095418e82c110f62d521e9cb3d05f30be4545820f04d207941e983d7041e4d4c0568b45161616543358e3887af09a40f2820f07a61d640568bd687a70d4c12a88b9195208fc42b426187d2098217cc25713fa125417c887b0d6d0be612b804908ba02b479582f9158222b413142f985b6098a171c257009206ec13480a1105209b42a388a30be90b6e00b834105b61b6a131c45d015a3cac24f80d50b0e120c17c426189ca138c51e41d78126226c12a40ad815a075c049889b04c2097455a41d788ba02b489581bb09c21184269849503ae0f4c13186a90b663b3c30587e705c5098e13180ac87a7127424a83d9015a162445180ad08ba44ac270849d09a612548248257081d0b8e0d88ae284c7086443b41d7815a075c22e849d092a412459e41d7815a075c7d6887683af17940eb421b82d23d0a0ebc0ad04ae2ad2056c21b05c6075c13182d70376090c12c80ad14a62a2a056c3d3093a12541eb826305c613941218257009a06ec270846300c200a413980ac85c7125410d826305c60b5c35b857d06150f4e10d826305ae2a2a131c263092a12741e94263a62a098c2c388a30436098c2c38093075e2cdc59e825718222a840f28aad013229e2131c87104c6127424a89fd04ae0f5c09194a690e3125424e83d3262a086c131809308ba21c44e98b3d16062a82438c21b01260352431cf49035521761868b1890af2a6455582c7153d086e24e849507a6127424a821b07a1098e270849d09a61254204840b07a60f44440826290a3331c11d8cba9077112c22b890e904f366c57580b8888b11144e18453121d11162268445121904de09b813105d11f6659d8b391e051a9e44486a68faf0aec69c8f931ec11e36327864d1d250fd603683f502161d2449647279c9a08fc61b43738c9a0dca369c7270da61e0e22189de8e77001496d43a9959e2ac42338ade81fb0ea407e84288e4f1b4c48a46ada8b2) (ReplayFast.packedGroup 6 0x1b94379833b04ba0ae40498185003a0d4c00b81ad15c22af41658ac6830b4bc42a885c70aaa1abc38386531dce33240c2944f064d0936354802102f60ae4357833f0126145c0d4420d86a6024c3d141a9829205340088463221a194c66e417b85720af435486af00420cfc37986e50e3e06a4088833b06a6024c00b847b196e2c64158824d0a2e40c42e394791dce1de436988cd0e2e279c0bd814119ae0c04106424d857a1aa418d41a986a6024c2c88f53049a32dc58c829503520c74158c15f063506a61a98cb7012606a428b831a852b024c1a98cb716320bcc18d864502be51e2126c59101260dcc04983970126006c1a985530cee0aac41f40218d5e1aa415e82b9002e0d6439986f30dca0084126830d052a128c7a34295849a0c3414a849f1e8d0a5612685910126006c2f386d10abd09362c8809300360d4c65b85530cee0aac172855f0bb60c441984021a04200820acc1591639008600b83590e660cdc37286f30222187c35786a9057a0d4c12683710042044419b837106a60c5418b829505620dd4165934a85630c6c04983e905610dd6049835306f20b341cb8374852b024c1a982951bb20b3465f839782662c72158d44f0256443214ac3530596388c125823b052a0494158437186a61f7418a837115f60b2c5ab437189be136c1cb8afd0c960dc21cbc2cb047a2c7a126c2bd0d521abc1ac861f002e1ccc12686e50de60cdc1cb8315182e092c0929178872f0d4c65b80931fee0cc6198837382622c72126c337061a0c3c1b98c17049a092c092800486e70d4c155802086b30ae4354809300361c22193c40d1c4e12841d091a8863b1914289842309d90bf64a689c1140226e215ec2550126223a155c7dd05f902e63c282ab1a160af43ee80b886370d4c00b81ab0ab50bf640a8b2485ef109442642b985720d7417e42b981260bf42a4916b02be09cc17b8ec121be0ae217ec093002e0d4c2bc857d035616ec2ad814d0cd615ec3c085a70d5e44344fd873309ae4c8a158cd7d0596341a119c09302fe0d5c158823306590b7e35e85e90f350b5639a877285570b2c1608826852b30bc11e8c5a849b0d4c0498db30dda39a41dc82c51c560c540998f91182d092e058945081173b34045420d937a080e4da8435136d070602193e4816307040e793150cbe199c3348293051e21dc058820307da394c7488e991cfe3a245e9820d06e5080e149828f038221dc0e78667262a0f541f5866901620a5429b41cf85be09a4136826b04de0a4c14781c110ee02c414a82031a4a4b141258ffd034e093433581ce849b3ff40d382d484970a4c14782950162070416f826b04da09a4101824b0bc209348b581a6849b4a4c3568d51144e28a44a241cf90ee19b444088b1055609349d781cf05f9093612681e50e722e245bb8b8716ce0a945ac420385be09a4136826f01620a543238203035e35646348d151ab6172c2c7805b1aaa3c3c20b86248407057c10142df85be198c330827b04ea0a4c14781c110ee02c43238e211d2e3a4473f8df7192e3a242b183b111c614ea16fc3d301ca0c6c147424b90ee220416f41e58be232b20e1cc9107de323207bc467174a08fc73d40e58cd60a4c14781c110ee02c414a80e503ca1eb41ab80f702fe390c1938f31065a0a7c0e1827301a60f4c44688ef123a0c741ea824a83cb19ac149828f038221dc05882951a4a234ca538a3f053e2234477891d07aa1d240f28ae7138d03961d48731051e02c41e98a3f0526070443b840d052a1eb41ac84e9032a064c622842b01c90d6614a8293051e070443b840d016241d41ae827301fe3114687934d06b20d2c4d2839713550f4e0e081bb01620a541478049294e232c4678d25013e1dec3d643a9816252241474397889a24921c9c1d70dfd0c76741831d0001075e36485de838302c40eb81c1052a49b40eb81c101620a540af835d109a0e4c0c98d5e872707047a441d78382075c0588295051e0a4c334866b072601b40d88d0104d23ba402583d50be215bc48143938382075c0588295051e0a4c49781b120ce2dfa0e0c1c103ad0dfe63881071825075e0588295051e075c334837f038903966bd8d0f06b203941a5935686ff1cc40eb435993ca246c21b89da868313ac464432f835a29f20ebc1d70cce02c414a828f052647f413682691d22314c6e38e89192e37dc08381ff12050c6e058920085bf010c0488089097a2d1a16acd57180a31a46a992d91aa90a6e7248c371c9e39344998de284971f540f28ae6847346cc13591e4840b1c9c70441c19a4a0702101c26b04da21320f2c1e51cfe2f1c334866b07ea39ea0f2cf6507e22f445b7846713a5077603a873882032464080891a83b71d4474941d781621e8414741c583624e9a0e0c29522fd059e43b840c81ef0d5c8eb40b186a602c4181829303ae2592058c1d706a6005c14a828f052602c418d8167068a0cec36483571e6209b4139827b01ee0cc44b281c5098a305c0b894a711ae178c283866b0df215e42d881c082cf0a3c0588293052a075c049816701b20cbc0ee801705aa26ec8ff89b482cf0c6c83a40b1852a075c19781dd06a6024c00b828f052602c430d865f04de09d413d86630c6e19840b381c503b607940838c0f047221dc4778341109d07966e9820511de1ce20edcc9b18f2320c11f834117e1)) (q (ReplayFast.packedGroup 6 0x3a0c7468df128ce173c7748e1a85d300141658c91017e0ba4a5380051922186c05f8e832742042420b891085d300141238e1b01363dc43d487631d06031620b80c4859700146e082cb04cd0b963b180dd030e069c6ac42dd960e3392167c489123d0b2e0028c91189a3a0c083809704d237c47fa822183f6393207bc3b307e2489c9f940bf800a088400282cf19220b7405f826704d237c41378e931b82313404b810303fa3fd474140bf800a3a0c00282cb179a001407b82dd189a0b3c648801d052221dc73d83f1076602fa165c005059503de00280f704430b2c5e640f7800a03dc70d82691be2080472640f7800a0b9474581f9044200142be82dd003a077c02680f70d523a5a172c00509850b760028a10859f001450b42cd800a3562165c1271ab10b1618f8725122e242c48a931f09661b3c99186d30a4220343e2826f053e0b0e92382b6858300143698d54857b0014250851316764be429e42b9800a2ada158c119024601aa155c0050fb10a560028b3884c300147444253841e092a105c0052911079e00293a683b300146af41cf800a19ac3d040f7800a099c447829f001902560028094801b073c0064011800a52a2006c0050afa08640ef800f001a38e42a7823711620ba42c9878b1fc6004435780948023001412588b10672035417887ef0511003610c88b103ce15f40ef8011001a21dc44081bb0496076431383bf01ee4a842528e2681ef001426086b504161ccc47f921915ce03dc74a420b800a41342d68f49035652a20ecc00500220034125862713a6076482685ad13d217b443192da83b300141fb89d324ce094c16d418587c6102209fc13f173606145d08b92830b082c46a4021889e11344f74005800a00820acd1272435024e01f809d04c1005e091824a800b00140498f95002d00660d580190361005e002801702b214fc19f41598992008200bc01702b2024c0a6800506a60c0466d401782b2024c0a6800506a626e400b89650606336a00bc021002e0d4c4dd882d000a32cc0d89149198626cc00c90c1136905661a98b53012600840028017060205049ad815f264a0d744d4834b1cb1008600283530126005c0d58021029a0614659402180420564155829482b30a540028017035612ec1a9809303b244340ac42ab802e06ac002809305ba01340998d3f0556222c0b442ab800a0d4c6c182c11a9d0a5623d815884cb15442a486a510b10976132855e84b70d4c0188c8f128237b212ac96912d625cc40b897484530be415b420d9ec20ada0cdc57f025d052600b8501072504be2eb861081c751e427090d88043008400b80e3023e06ac7fe87e081c704bc002825b06a6024c161814d0a7e038c19f412f800a096c01083530126005c097815f1f2a2dac8b7833b067e0bbc14c853f0222053467988dd03360474079847d19de25bc21f896a825f00146a7812f0f81008600283530452052419d833f04ba09547318093003600141a9814d0d76117425d910d0d2a141402786b123b6008437c89fb0e3640c435241d988ea11c48ed81d8829308a400283530126052425d814d041a156c12dc4f704a90836049814d045200141a98ca91cc5052611480050d6a32a4071cb6b000a0d4c0498017029234346a78e630f820ad410391571719038617b84a68013038400480e284133bf47db869d1f2106be895907b1e55058e27584df09ca136419288c882a71b3c2ef4021841a2af2002c20902d2082412a8153000a008400b80b1003a1ccc0d78163263e09d434287c0841300141a2413f9736082409f41a99eb2185a0b1c005067d054e0af8005067e3ff413984c6800b00140b181530e561c7c00b89bb022205a44b2801d121606c46e64153800a06a419b86d50e3e054a0d4c1a9140a0c041a941a986a60c04002825b0de21bcc3768021002e12cc1b687bf0f861ddc7da851f0a4213cc0d489d320da2774220843f12260a644f441a983520a54155847709de27144e5844105322432155c71713a2275c2208299121d0a5673989c3097228943408fbc835311442298439035239cc487829913ad06a6488829913c1058e002825b0de21bcc3768353002e0a540b18957060212cc502924712aa1f0c7da851f0a4213cc4a8847720da06a421c874a82a70d4c00b89ab13e61b041a581f302a604ec3cc4295800a0cdc4d0801713761bb4010871f211a0bf2118c74504950016002833b046251041148004849b03542ee4231800a005c0d54005800a0cea0c2c18516a50016002830f26f906a64a781631365001600281a8841b2b841628ac4835306a437886ed06a635f468382cf058a32bc69d8665181a024c7c941a98de21bb46a58d7d01260d4c16682c1195e34ec02688d8830b058c0a0895482f710844a641498356187209ac57b1f0904be1818352817304c48f840218cd61abc35482bd017204bc010813501260524158402182b20082097c021025e05661a28168825f02e401086af0d520af40b4801706760c3475e8093063604cc0a440b980422b443548353057a32dc01085b50d5e0ae404980170172056426b86f30cee0cfc1a2855704620d6a05cc6a9057a005c0d580b906a5008635786a90126008419f86f302f606140978b1c830b0af4354802102f60cfc35782b906a6024c0c282ab0351061612682bd0d520084106817b067e) (q (ReplayFast.packedGroup 6 0x496407684ee83a70094113872d02c308c4106415d800a052c05386970c7a0bb40128227036602c438f81110e5a1b8c19c8f59009e49640e9820d02c21b4c07d819502b9074e053869705da013c0a586e30c7a17ec114875703a60baa114c005004a089c0a59259014e1a5c2fd863d01621c7c088872d0dc613bc26086b70b660baa113c0a7029610148868697044b4d3c1764221800a3a0202ac1ab00a908460028414841b00141974209a3fa0092024c0050091052e012814b04121cb40128231000a1e440a5c00502950826002943b004907ae26085b31f2d074e1f08640814f00140538094839300146aa41c794ba12f42cb8644814f029c37582b71ec234e40998507163a12ec0a640e5800a2de40848414814f001415b8507014e1c0476686c50ad5029e0028025014e1aa437b40a7814e198c07240a7800a00942969045014e04420d9c00515b1060600291fc82c30154012414b8d9a099a02ac00514f90096012805501bb0014176820c80ab1a5c002860d02961b8406e8055004a1a4c345822918be1df413a85e28297001430680dd04ce032c06183ed1c42001436a80031b8e32ac4108f2724aa325c13981808203001473a40dd800a183406e810104ce1bec83c8ee3228a0fb400282790daa052c0a88161000632ac4108f271ee220aa0b0c6d51b96376c14688211e4e3dc413b8c7882a3001474c414b800a3882080c0050c1a037413380c906ba001493640dd804a07c400280b100aa0094306826701920d74002860d0a0e1cb487581ad0222037403d8923131a281c5248485148d03760029142819f2e743f98a8280ab033c02a40bf800a350205ac0051591015600280250c1a099c0648055034e450c15b40a78c9e000a049c00514e5015600286c9009305fc0e94025800a0094306826701960124420809310b2099426e8f91029601541c787b9075605842b04093800a1834133802501961a5c34a815080ab032c104814a80931a4400d4025804a45b413882a88087487ca439212807f00141ff4035800a308c11f8de0800700d405f890b000a02fc01a803f00063a4c13c827b1ce21b7c48d834d069624047fe8908807f001402a8d588073040448a4035800a000c7498039000a00d462681071d0500e613d8c90806b001401a8bcd00063a4c13d8c9102123a0a01ac005006a37c401c800504ae000c749826f1c3609ec64880051b8239340fd81eb1df646641648e33060e3ea46724039800a3a0c0018e93006a37c405f824b04f607e410b821d19223704745805b0ad216340f6879f0ffe00e422a85aa8073001474585691be20b447264035800a000c13a8e928007000c01c8035017e094a001c0051be200e405f824b000a01240218bcd1d0600fc01a82191d163aec1db80931922519c7fa8533000608d2049c0051d06010c5e6803504323a2c1db804901263d6c6264093800a00e401a804900862f3474182191d763a2c1c58e7b00a214d2024c00500862f3401c8e83006a042c0848c4d1922012429a4043807200d405f80928073001401f8035014e313402182430072386c2e78099044e09cc3d292611be1010e00280a7189a3a0c01f80350c3602fc6488097082e041c4058df100862f3402b941b0169010e0dd804304220b3a053c2570069024e10b824a807f0b3401f8055817e06c201fc005007e324401a81f90126005c6268055020e16e202ac005059a07e405f8093049600fc64880350486386c7b887a90ec6005c626809700aa506c06e8417030e0b2a02ac03503f202fc049804300aa0222049c005006a029c04980b58486386a049c005006a07e401f8c910126029c5e68c4d020a015c05f809b1ee20b943d440a783f202fc125403f806a00fc05381f9000a02fc1258bcd04e637c402c8039189a09b470d85cf0132089c93887a4814f07e4049c0bf0496095a00bc01704ad00fe01a81f9017e010c96f4039800a163c01c4035800a08846e08e4d006a07ec01cc2731be100d6002822105d22f34726809300ba370405f803519ca00e401f80a7016a07342ba8e7b079a011410e808c816b0014110827d05e237c2053c0051b8200d4672803904420ba45e68e4d01260174741861b017e3a2c74685690b16505c3c987ff0b520ebc1d891051cf500fe0028dc1006a339401c822105d22f3472680930c3602fc133803f014e3a2c74685690b16505c3c987ff0b520ebc87e40a7817e029c10e8789049606ca01ac00504420ba45e6805d1b8202fc02080351d16071c3c4821d011a092c1e680b4838f001401a8e8b05d22f341108e4d1b823d14053827d044a37c2053c0051e4e3d1411080bf1c3609cc10e8df10496207a01ac00504420ba45e68e4d01263a0c6e085690b16193450180051b8207240e68035113a3132049c00500ba370415d8e330592006c67280410266029c0498266836700147268dc1036642ac0e38e7b1d16466416483cd05b90ba600282211b8201b401882e904e637c472685310b1e49a42ba85731cf63a5417981c7057638cc1648f8919c90bce00282f19b820bbe3c48f4504490ba6110826d000a0884133809d1c9a001405f8165120a3392165c5b90359088600282e9179a0b2c17782471c3632447b887a51e52370451d8005192237c4110924a85df001430d82e9179a0b2c01f8c91017e005c0fc8213043a) (ReplayFast.packedGroup 6 0x253c0d383291f4e27143c38c0710ca2734a4591890c364e8c4e1465d93660d2c36081a5121a186691c84388a3f3de44a7434f8372272a119c6c9009305fc83a826d0091033688d834f0199051e9af86c9028e08ca08dc9c51396272430c88010a3e273c08d90b9139918664e48633216d147e5ed8d351a4e03647fe89a28237272431989cb138a147c03d8bd5134618642599393023620343e282970c77520401146198c6606c40e4451f8a3e02463a280908a3f147ca5189c88a3f4e4c40687c5279610e63a2802285270c1401141ef869a1c140c881ef0872200492b829324fe0d3433c87d08527061c0d68705135e0d4414987331acd10e625893cd264e24620f7c19109760d3438281ef100249fc33c87d1123227340c78eb50b8a278c69b89d883df526c30d8a5501b206441a6870524fe19e43e88919139a063c77589e283230d34382911f022206444748ec5033b115c41d93c91219064623d813b1002201492b8777033a064447382b68323200492b8805221a0ddc23d813b0d2a064448486191f5a268a0c8c47b221a013c34a85050d9242340c885b505a506760df801b053e224a06bd3cd11d221a40f789168047008c4b780d710024ecc21c897281af25940ce89750cba258c1a586c100461edc92b80d7128910e6011896f09663ae485b851f12da13cc4b4863b004625bc9e684510872240c4b8939512d519764b2819d12ea008c1a8900d128a06ac243c34d068906764b28023033a06ac243931f16ea258432ac301017d121e1af8023033a06ac4a2896512c60d241a2419d8046067223fc47f003911060ab84411dc2458a089c145022509563918c9e821f040c12540238a4e1b7c011896312e625944ba834b04aa25ac0878d250d861cc44b48101090e0d744a2425584aa25944ba802312c64a2c7bc894480471b7c32e802312e225944ba8655069a10744b9465d9a4a1b0c3988fcf12d2259c22482608cab251436f949d04ab02c4011410f92ea25c44b586210046259412a84ff22160694a1b89448047092c08780230cb9043e32f896912e22594481897512d6110c3e68621128a198c7fe80d91d361d9c418810f0caa02bc2f287030b95198e4b2897512d63b2c4b140238cbe25a427f80232215197e4b88965120625d44b9844f289625ac32e80ff128a0d347bc886d12c519764ba897112e6197c76c865d12d225cc76188328cbf25c4481896708aa024604881e5000119764818ed51db2186c36e465389b205fc4644645936e110c4de4641824a072231bc44b08a2270a319c4ef1396278421c89ee8c4f0bfc10645478a8e50aa312d0611eb10a6e27686e711f90016002829a838700140e1461f800a1d72102c0050409187600294388c2f001492e4613800a2142307c0052909180e0028a3e8117001404542db800a0b6a0e2c005038908e600282388a8700142a145f5800a2a1a2e6c0050b990dee002837a8bdb001438c45e7800a1bf20edc00503b51786002878c8bbf00145bc45dd800a1f5a2edc0050ded14b6002852c8ba300148034113800a044a2e5c00511f116e600288248613001418445b1800a225a2d6c00510b116ae0028612832300140c84539800a14e22d4c0050c65169e002860e8b2f00143bf4531800a14c22cac0051279162e00288228aff001449c4579800a4d222b9c005245115be00292188ad700148694569800a34e22b1c0051d5507be00281ee8abf0014a104557800a1c822aac0051d19154e0028f608a9f001447842f9800a0be22a5c0050ba1152600288fa8a830014544453f800a2aca29ec005241514ee00292588a6f00149034535800a3bca299c005107114860028c2289ef00146c444f1800a2bca26bc005154513360028b048997001462544c9800a37d2263c0051d0d13160028c468987001464644af800a391a251c005178d12560028e14891300146a94485800a39e223ec0051ced11de002870088e3001437d445f800a1bfa217c005191d10960028e7c884700147424421800a2f3a20ac005189d10460028c928813001472743ff800a339a1fbc0051ab50fd60028df287d3001465d43db800a2bc21ebc0051b850f4e0028d96877f001460c43b9800a36ea1d5c0051b71099e00282668753001467e4397800a2e521c9c0051b590e3e0028bf8871700146744379800a337a1bac005194d0dce0028b1086e3001459d435b800a31821acc00519d50d4e0028b6e868b00146a8433f800a2eca19dc00519c10cde0028a8c86630014565432f800a2a3a196c00506590cae002832a864f00145e24325800a2f2a18fc0051d1d0c760028e4a863700145e84317800a394218ac0051b890c460028d5c861f00146f6430d800a312217ec00516b90bde0028dbc85e7001467142f1800a31ea175c0051bc50ba60028ba285cb001466242dd800a2dfa168c0051c910b3e0028c94859b001463a42cb800a2fba154c0051c2d0a360028c8084fb00146f04265800a3862129c0051859090e0028e08846b00145d74231800a2da2114c005190d089e0028c36844b00145dc420d800a3912104c00518a5074e0028df682bb001464b400d8d5200320a5c5eb00050096053869702960094202910d0eda0892012c0050412029c34b876d0e5a00941138055000a009411380b10e3e04440ae81d31f76029c34b863d0e5a))))) (q (q (q (ReplayFast.packedGroup 6 0x18c416280810cce2382040c4b90c2a237c4428883050e1a942fe808101ae144415e42c58c62117411184050096160425083a30162185444182870d4a23d2160c7170fe90ad626d83390d4d0a76352829c82a7054c0eb8732853b141c23b429391be171a143c6ef0129087e28381d708ed083608194a683e704fc10f802283df047c0ec41e58e3a1cca0eac109045106be24a8f3b0519035e08180d7024a048c16e8023017e000c0e4864b07ee09bc105801c817f0fac1d48207017d0676179848508ce0c7a0c8c3db066e07f42664183895e0b441d8831c82db2d0442f41558b9206ba0a0c45d27dd01fe03f805e80f709642064049a6661cca01cc3a100bd00564858049120200e448d801507e5012601c8015121207cc48d401586a200e448d80151202069c2434015802a01245ea891300f605340a093ab06b21cb448c40398dbe00560ea80150071035e058818c802b07544858915123605b4480801512260644011830504fd005648080d71216245400a815500f505b66b480d783aa242c48d8909122a02c40c680d712022804531891308a2067206bc90b1212035c03d81d51216246c1a5874506ba189c01140d7921205b40ea890b122a035c48d8183031a08340f2416d92120754485890f122a05b448984ab01ae246c360834b1d722004401880517b616bc424877709161c2c24681ef00be1114397846b0eb60eec0d8816511e507be0ea891b225206342fb81e5a81224420b6c16d1215035e0ea891b122a24048b49257140213cc4008913121e35ac06b805e83ab4c6448081571216245416284b312120d2480040ab84f65242024c04902da2422024c0ab02fe1b0c0c684b709fa145c43483571fd224443a3891b0c42012436481ef0b2a057c7fe82b50ed6075459f8f6704f6079421041ef8d86063425b84fd123224dc0a540ab81561b0c0c6890f02fe12dc27e851712323c441a241d582fe1b0c0c684fd0a2e0754487885b053a0d1448c40ab86ae05fc27e851708ba1b2427680ab065907560bf8869066505b60b683050602008c03d869d1f5a07549ed86df016a246448a947f120107560b6830500460c0403d82e10b86063448d81d5122a06c40f782c1281224020eac16d060a008c180807b05c216f434e8fad0976423c0ea829302db0a1c03d86e9120214ac48d816d0f5e24520b6c86708ca21ac942816c8a571b7c295428786020a1c295c1b1017d05b60b6903312310a1e9cd890106ba0a1a219c4bd00bd068e223814e831b038c48b4173822212c480740e38222038c38f811101c612c484e40e3822206344ac852b031a2564078818d12b2057c088836113ea27bc9d9880101c202444eb84fb1ffa038c0d18d7b135a27840b9861b0d7e10ca258c35f0221063604889d713ea13ec4de815702221b7c4f791cb10023bd47d389ad09621954986818c8cab04443678347118d12c608886df030e06ac32a82b686ab478c02f42458dbe0442048c1110dbe26f41228959012222d407642458122044428a88b5096226b41aa824513d10d5625889ad13de024475c88050eee044445a83551f4a0ada1aac3551762436c84a80690f1d12c632e84b113d11976048939b1ad60ada258c9ef1d721974400409193de26f4088809112b2017c25886631002197c4d6866513d205545bd82b68ccb22d408886990ec9198e4f781111d724c9c4f493db13e9197e0888091137a256432ecef51f4d18ae48b844913ad00e601c890a8c53226c05683391eb116762ce8f9688eb11d435145f18982517a056c45d015a3caa28fc6870d6d11fe15c846987aa017a20ed07b00bd104e22a83ad87c2053e8a5805e81c31b7c05acd21012302449a68273281a0d8c0af88e5269a07d41d689bd00be4ccc01185a30c6614546b7907509ca129c357822081233484a0686df0122017c31980b513de12c48f0880d0f8a1d1431d40b58dbe503405a8091030e017c07880e113be35ec30d87531ad9038607080f11af5038627a861b0c5610e205ac36102be1b7c28a81b1029e524405a80e1050a104a1a7c1690045024604886df217227c2048c05f1a4242e4a0689f513c623a440288491a3a10e202fc05f01210d162f4800282370d24314405f8c8e017c4d989cf083a046c1a7890d083a27244d9805f139e0d144e684f528fe268c367912325ce271220ec05f0dbe273a1a7c05f139e1b7c4e48345139a0d3c973931f138a186c23f434f93660d144e6805f139e1b7c4e4864713464ecc4008ef51f4e046e4a7940d02350d1602f9045139d083621f8d2717c242da048c0b11395017e4d9809100be2dac4a781e9869a0d441a24091934626cc1a5805f068a0d7428f405f9366017c4d180b1012207a40d69223023507a64d980911392017c4d1908908d2253a048c9b300be268c04881e9129e0d34106835102010836396809083d3017c11989a28123017c4d1820d13920d3c0f4894f012226cc4e6841d034d07a6048805f134608344e481a506ae24340f4844324462712048c9b300be268c10689c9069a253c0d29223121a27142218090841b26cc4e68519041a0d34806894e841b435c4d9405f841a017c1a7420d841a06aa149c305087108364d981f386960d743a282930419017e4d9834b0cba0adc9cd81f3129e271c0d2805f06ba1d1448685f1064d19764d9834b0cba) (ReplayFast.packedGroup 6 0x1fdc21582010e2e0c3a015c009005615f410c81df009a15bc0b28204805701940018037001a00d40048a9b005500de262823f092900ae132823f09950036015820f04d2019423f857d111e077c0268095053e0032015c269041e00240328583062621f40ef827504e600ac04c82d9006e0e3c1bc838b06b60ffc02d857106760b6c1d991c1018900de04c8009006e059411340998b0609c4058806508fe3f8c1a18e26806f083c43e82d904d209cc02d858304ea02c4004806508fe3f8c1d7803702ca0c5a01bc0990ec200dc0b282d0806f00dc0b2840881333c545f58165095d016e04b8099051900de06281650451002603282fd020e187c2ef82350376160c04c80b3020600dc174820f062621f41a982bb04ea10842e780b104e209cc193823100b60b6418d812d0ec21e9423c830708fe00047f184170e523bac5278008825b0d4c03284a31e2a04f47ae405b846a0cfc096830904561e9c39f82a2806f02cc08382350c3e177c2c1806505fa058419f805b006e0d4c443830b08fd00de18d867100ca128c2b8858306de00dc09682c70262119c1f6814300161dc421085cf0369016e0b0833f01660bf40838235013206dc2ef806509460dbc01b887b06a6089409682bf02fa016c118811f05b905f63a0879d0f6a4fec7874161820e177c032816105b2223c23f4161820e177c30f85f306a602cc11a806509460bf4098813d87e20002098c06509460c6c0818099006e48bc7ae40b385fa041c11a80990bbe187c03284a3002a092c05981f90432083c19282e90b1a04f4118827b04ee10842e78f2f0f2e292c3e5822b060e04c4184413d820e177c1258219064a083c174858d00ca128c2b3822503f20bf400a80b3046a02640db861f06de00dc77b805b0f2e3c8c3e58811070205842108279027a0cfc1848f69025a0c6c43d8352827b17cc09e835282c31f2c52581b700ca128c1b785cf08f21fe418382a1067e04c62f9887306a63d7418d410785fa09b41188131002a041c000413184da08c413482e900b609bc210858f05fa025c08190030001029623f80658262019405282670c3e081406b887b02ca15ba052c131014a0054032800304d209bc1368145028e0bf421082e9054a08c20a3c10902160b2a0a2c001038e10ba098c131014a012c0328ee9002a17b4296810910fe152a098c131080602c402580a500ca27f444d82b5012a05140a385ef0a4a3e5c12681bb0dbe1adc34385d90aaa04420a3c1450262162444d89fd037602c403280d710361a5c3478f9701821a1c33a8f350e3a09ac2f1414591363cac34e80d68263529c052c0b1014903ee001855504de14b432785da814b01a405240eb84de020206bc8770432206c35b40a58226038c03280030b56020432585388103105412083d680d30a4406b406581f60194034804f08f501a6058858101d63d3c032845d01f60a1c0408191014a01a4781888322b612e404a86eb1f7a04c442d84b908ba01540be8f83064502960528113852221da075c0fb014a06440328581072203ac01240fb814a064403280b10102160430a893f0c220e0c1c88113052203ea089c5df0842077c10c85a9012103ee02f88770a8e14ec1db85f481831ccc04a40a580ca02c40528615010200542c585810c22174c200845d247a06a407d81110182051207dc0b1014a16042a68921127620ba052d045016200540c880650102044407d857f028a044c44d80a48227220c91e86a10362069c9af8147009e044a0a2c3830326017a07dc19100ca02040b086a1032a4d7c02781450c7a03ec0d385c8832b00540d8858a82c3226c42d81608323019405880810b0209b40978e350706017c0c88015032605ca0c8c269052221dc0ca4065816202042c0806500be3cac1cc800f009e064413685d704d209bc11b931f0222064c00a82910329064e22a81930001065629880228327071c22a842e8323177c30781650c260e3a072c27d04761482035c16507d101a626b8373047613c2032c0b1010216041118401012a0af4032862900d2008c03582690a8206447ac406b8c5206cc012927880d30a4420085810162025415e83fb092e020400a824b0b1648f40d98f59037e175c153406584460fec20080b1010216040328069002a162c03580c18326069a035c0150b16025415e806b025e0296072853a80d7137c272802524ee2322034c06509be13942c080b10446100404a82bd010201ac0948069004a194c29381aa80d302042c080b10446100404a806500d604a476c80e3057a0e1c1fd854d025e24fc29d82110c3a105c32685f5078a0f2c2e280810bbe137c27280231a561574307853112a6081c138929900d20eac3558a4e80d70af4136811f004a3bbc49f873304ee1c72032c5810162088c2008095057a0e1c04081df03c601ac060812f1fca065414880a509be13940408581002a162c0c985f100c90656060820f052200542bf8289032a069a0e3c109020a0c32035c219041e06ec04a86eb026e01ac2ce82d280d717ec0e3806b0ee9071e01480a502fa0a4400a857f035a12f412a81c680d709ec03542bd89c61374275833c836718a40d98f58854f127423085b707b1088e05880810b02002c30a8f4f1c6a44ac2ea853b2296088c29382c0844714ec11180e3054d088e25e8255022102062c084050446)) (q (ReplayFast.packedGroup 6 0x17c22382791ac1006600c89f9001a2e144ad89bf03d2039a00cc0190dbe27c200cc9bf005a00bc070895b0c8600644df802d0b4a017a017c519001a00aa016c9f5005a27e422b8519020626fca0492e712b6046c4d7402d8a3226fc08187050e6600b413f940912b500b61829149004500ae39981d880330d1c1a4914d135d003600680190056256c0d3802d0dbe27e2016c9bf02061b0c4fa8009117e22ec1a6802d276a41540ba8177292e34bc1b5862100ae036c06f802f220d00b64df834d00121cda015c019001a26fc0d28ffd02fe005406c8009244614cc4f189f903721f3c4fa4019801a15b40d5400d937e26bc00681ab036200644fc834b06ba009c08082990e65009e0938004803300340d581b102be0d8405a91d113c6145c4f884b3117a3d2407880ed1a4213042728d7b13b227d4253861b23d20e749b8400d8dbe26fc4d789f906960f2428681b913ea00344ad81a702f23e9c1948a1f27361e1c4f182b710ca03d4386861b21923bac9d184d507ba04e44ec88a713d500361a581a50c320052004c3050602008c98b82b6800f113c22189d0800b001c002806513fa11fa003c00704ea0014003826f03e61984004820b024a001c1378661001217b400a827b0a96042429640098aee00b2003c00904d2001a004c1f3000a001c0508065004e092c0fc82150012128c1cb8421044a0ba401e857504da08c493282c9120a0d4a004c027049608540fc8007000a0194058826d002a028448280090006175c2bb8f4f07da006408482cd001a104200cc55f08fa0bdc1878423085e0cec2ba809324c900262f2800900320bdc6e4842304b60b2419d401982120b3420881c3001b130c19082f0801307541684007800a0194004800708421094052800d024a0fda006c5750062092ca5381f9042a0fb41fa842300b20ecc1be4007801a0024032801908fe0194251803d0aea0cbc19b8007000a00ac12594a703f208542038025044a0ba446285d311b60d4c16482ef039900ae002812505b90066004800500ca11fc00c802704960854a5383ed02ca016a00cc00d00ca11fc2bb8009000e001400c8027049608540158033294e0fb420380250642025493c84cd05ca0af446d4033885e0cec04e8904805700540848371052a0cec48294a7013e101c01288c0804f01a4002401988fa0de400c8125091100660238015021221fc261400d8012076c001823d00ca17b424a82a907de06bc1398321007d00260028065072e0ee41eb80090a5a000c3168f3b0f920b347a2811904e6092c01f81f924bd002603283b9072e001417b803307a60ecc00482cd023202741c9890500d5002602b809b0212031400a8761024a1d3403c81f9017d00160328009000a2d7c00680190056009c01b83b9059a013423f853b0aee00b430e83f1012e041401a404d8032175c0158009004e001401b82cd012e01941dc800d16be11fc17b88c507660fc4137809507ae1bac06283150ec215c48b04037806e0134011405b85a212bc204832105d5013614880270056002400a810b028900de01b800504d214c201bc02b0476002401b8207048500de0158009004e0014108823b00ca12542ba8b5f01ee14ea013c00504da09ec30e8273005600240328b5f0a76042c01b83b909ee0ecc2988059004d00de11d80e5092a0fc4190402b80560b2c1398009000a0efc29081fd00b200ac165826d04a601942628b5f04f610542c785cf03da1e743a78037002a14dc0fe8321086e113c05d4037820601e41d9830c805700240e3802a805b2294012893e805700540048005077e0a440118207044d00660048065000a2d7c0018267003214e41d9802d04da051c015402d8006099c016810b0c5a3c543f683b307de1164075402d84da179a015c5e700ae0efc133800304d209bc290808103fa009e1cd925e8033131412083b8801b00140038065039e11fa003c065001900160328005000e0036333847e800f0034032800708fe16e410c8022800f029400386a90129001e0328009001a001400380a500560ebc44782bb04320c4c125801907da185436a8099004e0fc408f8488803300142c18009001a001c052821903be0194015888f021a0ebc15d83130496006430a89d30daa009c08f8578804f130c1ad8689059d00660328009001a0014052802b111e0064013828301810066004800d000a029410c824b00ca00ac189888f0b66008c02682bb005a06ec36a91330a4e18d405980190cde12242bc88468057086412585831ee6151c14982f52746149c01180e309de016a003c06508fe08640118005111e0ce40048105002a00ac06c800d01aa04a401b8927000e185414482870a4e314478140b38992080418b409988fa0cec34484c6806f00240828015001a013401b805b861e08041684037806e0fd41008408809b223c19c80050b0608640ef80d50376019449f878b0b220a1c7dd84c10c7e51dc772403787da041404b802d006b03143af8755016d00ae002858300ca093c71a826b05222e9c20d8e30800b019423f802b0006003410c824b04de0014335820903a6054413082a503de0572002c57d0432077c007802b00060194002840d006a052447f40358e5a23fa002c02b043209b4135857d03be003c137824b001a0024032809502a61c742b184d50046038c001840d000a) (q (ReplayFast.packedGroup 6 0x31c00a4125824a0052093c1270029048e091801481eb03d400a40f181e2005209bc1a5002903ce07980148243048400a40e981d2005208ec11d002904c62509380825f14440a0412d81d60a72095c0eb0a9d04a6005819a823f002c097411b8016133a08cc00b0b61044e005893e821b03ac7b1410b8016184200bc217002d042607585d0820f002c30a4101801616b207bc00b0a9903be005893a81db002c49040d180160342075c00b0c1902361d7808c81cf0ebc1cc40e5875e0e5202fc3d900bd038e1e8805e81c30e0c02f40df870e017a041c08300bd036e1e3805e81af0f1402f40d58b82017a043c08700bd0216042805e818b0e2402f40c1870a017a05fc38d00bd02ee2d9805e816f0f3c02f40b58b76017a059c3cd00bd01f603e805e815f12e402f40a5874a017a050c3a300bd0276260805e813712d41284099801624da04bc15f0559024e005859681231af41a68157000a0da403687bf06ce1ddc33c816b027603ba040c2df001900be27e802f027101e624e930080d7139c1f3825c805f057c25f906309a61384885914b1da20a1401740698b8a017a02dc00b06f500ce367912325ce2782007d12b0d2a00cc007805121fe3d0a007d12b00a21624907938300663cb40dd800b05ae003c23b85b30c11003e79680330b1206ec0074033a25600cc7964059845a317a026c2e71d3a0bb2019c4b92115009e371870280230ec41da8000801f16cc352400b8162004400780330a5a009c0088371000a048c0198059004e013400594a7049a034c79580692119009e019800f004d0166019800f0022016a026c033001e0134125805904320094a53826680b301341258033001e004400586030a5a01640e08935294e24c406a82170b120ad41fe809f03d61c3a026c033001e0044026860280b7180c4fe852c8067003c0198037004900ce0198037a62a0012019c00f002200cc3208011001e14ea019d4a70a75003e01b800f04da09ac0088527001600cc28b8f310fa60d04023c49f273d00fe01f8d8b040236ba01fc20703fa379201bc0050022049c0e4400f807e00dc01f826f01c60a442aa800b0afa077c00781d708be1aa423b403f802214e401dc0a102e20012019c1ad0391009e30180118022017c013801508aa10f4019803b1a4a27840888643207d00ee008805f004e005422a8453016227ba019c01100be009c00a8455016218aa013c027016200440718527008d009e0588027006600ec137805b007e15cc2f0809080b7009c3f8803b043e004400580690b0e10340c288430b7e20a416c8238807700cc013801100be009401d821700b604943ed801100d2035a02dc02500be002c15c870300d211da01dc02510ee18bc23f4033804e1fc40198025043227f40b340338016087c0eb86a908bd009e013800b0c0e02c415e8094804f00cc375803b09d2009c01f80b1002238c4034805b0c6501a679586a11135016e012826f2191009e01391b0806700cc01dc00501620044091812700761cf4319403b8a2618947dd403389d202c40088033004a09bc86485270c6500ce01984e90c0e02c4008800b007604948cd8483026e134428482b1106a18ca01dc4e9022638c2019c4e909be13940058c1b015238c40898024802300cc14880110076016c1d1850b0b6621dc012806584de2afa01dc011279200cc1d7800b08c219bc36284a90d1611dc0028083024e3a7498a800b08ee00940b1855b06ea0cc4188803b1eb2122202dc0110066016c0058635007e0cd202dc1bb037e0092019c0110162297482285270da60442008c527002202c40194057936a11344dd4033802a00844ea883b13ad0046008800b004e3bba008c00b004e02c407182c10066436477584e904de09e40cf80570246015498a801080af436427484e709c20e8428981290256389a019c0b101c603d4160400b89aa141c2808033001602c407182c1252a011a005c5050a0e002c89580330a02005402b805f00b3092c10b821907a9015e229844913a9002e01985010a0e136426a800b00ae1bbc02c8125030209b405880e3058243640234059a94e06b40c0826d04d61f4a005c0330a02141c26a80570dde016405880e30582011c8a590d90016249c08e853d07a9016600a94a7030209b41bf40578066140428384d500ae529c0e240578162038c16080472296436408c85aa808f017c31b844713a900ce0238033015e180c29c8005042e220412580b101c609bc2aa404d824a0a2a023c6ef04c100fe09180048067141c01994a7007e1bbc62b403f8a0e00cca538539006600de1258035842e0012019c641061900c608f8014805f06640cb82fa805741e402f4019852e0052006c0b10013003401580150012523c4ad40098032278c4fa800913f218844df802f00460c14a4b402f805600b61488014805700644f189f5137e00244fc87cd12b618840068b6b135e0d2c1ae929304f63592004c00912b6003440740098032278c0048015137e1b7c4f8818f0fd60d2430d931f135d00264df801913c627d436f89f10056256c21f802d135e42dc0048808805b046c4df402b801a523a00cc9f50032005401586df13e226fc948940d0c86017c4ad88e9101a1f1498f92ed135d00ae4fc8019002a27d400689bf170a256c1a6802b01ea003486584bf0a52332c4ec84d5252a) (ReplayFast.packedGroup 6 0x149c004800b0daa009c01d8019056e146c0e4845713761e6442a868280b3146c0e4403b8a4e002400580590192053428d803b02c10166095814c804f0adc293805b0a0e03ac00d802300b20264045812b0236009c8368cc9232e3d0c02785630052029c099816f0005022e02c82b70a0e03ac05c81010116034c7a185688173016400580cb27ea026401182b700b6141c07586950dc21aa4961944f0172000c0538ff902dd0266075817108e10166075800b003611ec02c810908e21b1c38180d30d2619ec06180cb0be20574073816280b30adc293805b0012141c075800b003605d40bb811b021a009c7a183e30132158c053867b00b215520bbc0eb02ee4b0c7a180d3020105de0058247014d05d6005817504ae0be20bac11b1e860be20b8c695029905be0b7826f0a9105be004806f0c920bfc18e4163814233da0aec01b0e3501662cc828100b1055e2d1814282a314d418f413984ce149c94b412589fe19fc0364025848e095c01240ff980e0032076c1270009028e07f80aa813f14a40e484550865026626a84e708ed00ee22a81c8802f005c092820d0396146a00bc1250a360014092820d1a4a002429284ff0a2200ec087800b002e05c410e801f0146027c09c915701f60adc07680992786154a09cc20d0272002c00680090bd644c435b829b000504e6004849d0b9a44c4202810b01c61154155412d88aa0982090c49b094a038a08cc0ab0072459a081cf51011a0072021c4930085023e7a8808e814b21bc024409b8c424492043c0bb028101de180855880db10cc294404980da003404389ab014a02c400488e91006288c03b80490cf24ce40b44049810e02944d580b100121144474880510921ddc036800d020605d404d89a900ee13d440185af0966046424d81210b3e0124359412187863f7c1bb846d0276147417680051102067208cc087014a26ac058800908a223a4402884900da05d403b84b311261adc35a92150b3e16d439990350cea058a04dc4bb05c21a742cf809a80db01dc052889300da12ec23d910d0d2a1adc90a804f017a16d4096406d824201dc04389a1001626ac05280b1001223a440185af135201b4180898d03a21a5c09c804d03e2269402780cb0231048603b815702ed01b604389ab014a02c400488e9100a1ddc2598fef02de01b40a84077810e26ac4d080a50046050c03b88e908a2168c40288490eee123c0c44103931a2684043926b1355029604389a1135602c40048103134e10fc85b880d0f8a18ec01680b10012040c4d380a51296021c4d5843f216e20343b7879500da054c1714103814a021c0d580b1001226ac08184570391040e01c80a5129602c400489a1010e26ac07a813d0852186c32183e113622694a4d8262814b02944d380c780720242052c0871e9213940af8517013a129c0588009010e3d242758103135610fc85b88010fc613a426c835d2056057c449839d014a1ec484b841f134a036406f92930a36031c20541038c36188488089b081ab035417040ab87c200ca048c0ab01fe4af2043c6df136212fc4d08527001a040c25a8121010e0c14011815d012205de3a2894a82bb26840438305069d021e043814302062ef40bc81f9010504860a18087020611544d0898d06020b42081c527134205d408189a5024226340bb830106da26a43df80e10631048604389a10dbe26c429383c902062694865867f02be05d4449815d00460c14916834711ca0abc0908001012e43d4087860a82bb021c08189a521961d1433f4103810e050c4d086df1362149c00684bf07da113ca2589a7007205ec0be8305004601a4081805f01c60b84422808502b905f64d086df136212fc0ba85111a5e2cbc832894a82f7149c006814313421b7c4d88def131905e64d086df136205d46978439129504860a1844f08aa110c4d289a701e3432c1f0803921a219fa043c9a1097e1b7c4d8814302a2149c0068087135213f429481371296055c09086470a22225444887fb069a26347ab869d1732336417081690925021e36f89b102a205d40bc8087004626841828d2f01e2252a0bcc1510a4e11940bc89a509fe432c09b812102f6102c20780450b02039a0bdc94b001a13e422d86df13621af40a183dd07c2269c310839f087610643a187e902f621841a693b882f3149c00681430c8e0fb42f48173003905de36f89b102ee26320bac06d02ea05420bbd3ab001905d6038802300da054a078c13701e105ce083800282d7018404641679a4a00220b2c07508aa00020b1d323134d0586070910c81b73d44253808d01b50576895865b1ea9054e002816882a3001400e40f181e24a4a0a4c6050011051e27a87b2828702c400441418142038a09ec0390859044604e803900bd02ae07f9074801309140c680090a3612c40af81a10156044209cc1d1095a040e04e80690d6d00ce01c8428801306340888009006629440818a610c8625640bc824513de05cc53384f52646139c0ab91cb10023bd40c580d90855040e4ac8179048a27bc0b9800914ce13d42204033848a27bc0b9800914ce13d408889590d9e4b9c8918a60801309144f7895902e60024239811102e609144f789590012063427a8032811b040c046408982060222041c103141100560418014810f021c00a407d80fa0052064c0c90029007600e8014818f)))) (q (q (ReplayFast.packedGroup 6 0x740058037081a49bc07b8005024e047498a90cb00a6005403e812102da0154137826b03ca0762029c00b001a168c0a382210bea10ec13793a113bd013e26984e1081500de01b801c808715ac06e4037808615dc058802d01de180401b84ff01da01b201bc04301a215dc058810b0ba6047c0758037009e4ac4399404f80960602021c01d005a010c025c1230009010e20680b110ee022c29f8043000900a6004858110ee047c0274015802a037c234401980ae00740b480b1009600a400c805300ba000c011841d0aca14c202ec00901b20ddc01184550e2a1da403a85a3109202e202bc053003209b4025800300ae02f407285810b0a172413381171fa9015e00c8029009602c40b4801d0006015c0048023000e017c541805d0111017e0048007004602cc056405780a60064136804b0162007400180f90072109c926813880a702c4004801d00a61154227844308ae27541d689de80a7016400e403f9ba637ec0ff8ea8803300640588009003a00fc00e801900b100fe22a844308ae04f44ef40198052012c058800902d200740018511003201e421683a70a5e332c215813d27421264252852309ce0f9c07280bd026a036c04786cb019e008a00cc029003200fc123835d051100fe0b4802300ae00a401f805f00a631f40fd8c8880bf30940fd8c3a80a700fc0b480570052012c00e81050002020c04484330166008c288805e807f05a402b8511009600740018c77183a04140008083011210cc029401980ae144401480b1001205a400e8003007e0a241248247069e155400c800100c207f45cb406198fa041461240198af6010c05992130032180201fc03f00ae02c400e86df136e01bc64c894c807f0d3c1a3803e80bf017c5a78f5080bf07fc5848f5080a72bdc7a8403f80ae000c17b801d02d2012c02b8003005200fc00080b10012014c2aa85e500be07fc187405f9bf219640fd836480a702cc90f80530119015e01480b10012007422a813d00ae0a241ae80ae80af02c4004801d08aa04f402581bf045e0924135824700ae3b0416a87fd000d015e0588009003a115409e80ae805307dc13980b10012007402b8455027a115c221826904e2012c0b480a713be07d40048455037a144402f80d700c200a438d84630c4501860048007015e0f940618edc80bf115421981f500c206f402f84a50c7202be22a8125000d029e13980b10012007402b8455027a03040034057809602c40048169003a015c12f80a702d602cc2aa40a782d20004001802305ee081c168405780ae012c0b480610039015e13981450039012e058800902d20074022804b04e6015c00080710045015e22a80df027a001a025c045016200240b4801d0006012c01180ad08aa113c22b80df13a9012e2938045016200240b4801d0046012c0b280de8097000c00e816900ae008c022804b014e02b601f8000814f02c40048455000e035c09e842704da4a5c1334057816200240b4801d0006015c011408f8b0216143394057808a2a0c22a844f08ae037c003803900be10cc4ea40518d520372017c73d046619fa00fcb6b0091003e7cd89c08007086c00f802f0006007428d80570391000e017801f001e0744006858900a202f4895808f01aa00242f482590005023e01189d5022a4eca017c01f001e074400680230b12014405e912b03761b7c5cc813b0b361cc4004802f0b9204dc04780a7136a276c0578950814f06ec2c48051003e44ac05e81d10046003c006859b0e620024017808f0b9204dc5cc813b0dbe029c2ac8435015a254c4f280af869a1a32056c01f225600bc0dd858900a202f403540a7803e44ac2c48051017a166c39880090dbe003c00681bb13821b5c4db806b80720ce4035408f8dbe0ce404780970dae0c144db803900d70b842b080bb0e3601ac0748428805f007c0e8802e812f0c144da402fa256166c3988009004600bc34e858900a202f40578339015a01c40648430811f0c144e0402fa256001c0aa802f0cfd007e00e80d3003e107433f80510376025a00fc0d31a4a00242c48051003e074419c80ad011e008c053801c81a7007428d81d104ae0ce42c580510b1217c405680c99ea2022205cc3bd09020f0a053c45503b9024e130808788ae1e0a00dc01b01250186030808880cb1604085405b84da09ec0b4804f8c3a17d4326853a803f10cc25b80e68033007c00c80b10012021c0b4401f8162002402d840d1e86099c15b8023003e013c05381510b46028403240a7803e008c00c80b100b6022c2068f4304ce15442a293df0d4611bc281839101c2103c26d8269020604fa027c05b081a15442a2801908ea016c206804f0a8a17c435b801f80b610342a2801b0176029c00f804f0be2039c9fa8503081e136c38d9030814f164c15b805b081a3d0c2a885450032029c20784db07ca154c351839102ba1582053c5510a8a006428186a30aa5022e0048019010d016e05880090032016c043c14b0019016e06480cb00b60adc2a281e1010e1aa42ee4087819202c401180190a8a00242a8808b013a021c07094428117168c22a822080b702c401180190a8a00242a8808b00b61a8c35880990139016e04c80e100b502662d184551d51022e09680ba80b7028401dc09d01c5007e206801f07ca408c4294027a25e072200cc0b10031009600580248033) (ReplayFast.packedGroup 6 0x1aa40938110803713f444c83550d3a3364062806a8023002c00686bd007a019400c89b908b617e415b802300221a6c00d40118016019401b8899002202ec010805c8047002c35e84fb0e0a01b4066850f0c360f740384021801600dc01683e7006200ca008c00b00ca00dc0088111008a00ea00dc00b006e02d40088043017e013200cc01b0392002c016803700ca10cc07a80188037002c4dd80350391006629484d50065002e00c80078016001a004c0090039004600c8037006a019400889ba802f1b7c4dd40138dbe2702003c0070039004601c80c0800f012401086df0022004c00b800d00460c1400392af0081001e02580068023005c00680110b3e001c01084bf0d6e0b8433c8055162e012a003c007004201dc15b4017804200442cf84bf0e5a1ae200ad1cd01421a5c349868b00350046010802f001a001c015800b0dbe016400b801500c200f401f807b00f200a40528057056e1fec0084059907a1f1416180070056012e00580a4805f001c015802f004100ae01580210dbe004c025800d0a4e0082015c0210056008c02c82ff01020adc02580fe80b300ac011834b0d8248ca015c34b0d820084015836b0f762f6c38584910f7e1ddc7f780691cb900ae18082b7180e00340258f790e8a0042010c51b004200ac0e4402180c6008402c404982d2002e00580090019003e02481428007000c00781428103000c04b407f800602f40a1407d8102050a03dc003114101e6001889e80eb026c0a140718346050a010c021028501960a180030405018e00189d480c3000c03c814280bf4e2c0a1405b8bee050a02ac00300c5014696b8142809f42840a1404b962a050a023ca1b0285010e001912a808346bc0a1403f8c42050a01ec5e9028500ee0018f54806f111c0a140358896050a016c44f028500ae22b81428053000c4e840258ca2050a00cc0031369005e32b8142802b19640a140138006276a008c00312a1002600181430116052a003c00302861154004867f018e001a004c0030286113c22b8455000e275404f84d5029e09ec019400582b24352001c003005a000c06780030286009400a8005002e009c2098008800b00940a1803700260044002801924de1c72009c6430013000c0a18015010e009a001c143004a00540048003006e50340154003800a004c001801902d2008c13a8041027e004c0048143219600140b480230052037c292801904f609e4023851701920052009c009004a0014008840d0292004c01b940d002a00ae043805880270014008840d029249bc02084ff081613a40b4802300520484009836322ca1c72014c01501060592009c005002210340a48009004a05a401184ff08160f8427490cb0a4a0034937808f0bfe013c28b8041002a11a401d81411ea2029c04480131ece00a428f82b727961ef451188eb13ba3b2c4f64029802a02e49c58422801300140088029000a010400a803500124de40b48023013200ac0494035800a010400a814302d209d40118099007e04640158086802f1c4c01b4011800a097c0088167002e001412b827502d2008c0208542805b059c27f80510029005e02085548023050c00a851b002a001406581690046004404381c8802300140b4801507c203f408c8455011a38da002c01502860044002802d002e107401a889d007900d6061802d828600d403d8011002a043c002807f010a085c02d853b005a09ac058858124de010c02a805f009604cc06e4043806a050c00a810f000a085c02d802d0b0249bc29d80b10022021403080a9008604bc02c405b802200540878005042e050c020805b015600d403a80650bea193430e807d00921604090933280cb004400a810f000a085c0a1804100b602ac01a807b00fe021413580ad0b02048431c80af002200540878005042e050c020805b007b02ac0434035802a043c00282170286010407d4011802a043c01a8143002a115402082210286005422a8011018614ea008c015021e0194008821306ee050c2d0845503f20104136826f05ee0c3c21785550846060c01e92650162169a032c143002a1154038826f0286010423e85550bae0192038c53b0a5a101423e403b808200ea028c67f013d010604a8041028600540288023014601c41128303056e1aa4218845708aa02e407889ba81470144020801500460c14038822480a3054c020c21d02860054020812d002a050c02080b71d9e033c05180928083005404180b3002a043c06880d50082032c3548d3d0085010600a80d10286035401280d3009e3d44044804100a1035600a8083016d034e2888515006d033e067801481a300544fe8219021e00a2067d12f03b1030e00b81c8804b03ac012811b001600a4133826f0031030621980e28093191c34f402d8c8e00b2017c02f009102f6323817280cb191c03240b98c8e1912010c647004102c63238128815b191c08f40a78c8e04c2004c28f0011023e2e580488117191c083407d8c8e044a03dc64701ed01e632386d880eb191c077406f9efa0122036c307296d018618388c280bf155c024405d8566012202bd22300910156355804880a73ff4024404b8656012201bc6470e6500b608f853a8053000c03d4015803a012c00e8005005a007400a8877016200240118037024e047486580530182079c0898028802b00b401180b10012)) (q (ReplayFast.packedGroup 4 0x270400b800b001200044e085190356146c0028d7b0c3622a40084005801603640798005136d003e0008012801300044e086df0016003c00689bb2572200440188070fc6288c41b81ab137600044e0940d0016027401a84fb000227044db800907be01bc69886b6802350344db400f8002270438f80011e4a2702004c00b0002270444c859f017602d402786750c364402001c00b137600d400089c10fca1f8c511880122e626e49ed80410019000600580190002146c4dd81ab006a12cc8f588010fc6000c00480530d82016c04889b68013002c06c80f300a226da001c00b000226ec01a84b323d6201442488010fc600640d5839d00ea26dc01c843902ae0f02000c00b0e0a0044000805f136e000c24c839d212e1f945118009001614041ce90970fca16bc396885b1372003c2f284710c2e19e48cf82b6801f002c1ce90970fc620c401280670b3e0052004c00b001a01f401e84fb0f8d000e0058001136e0f7c382805f002212fc004872d001a01f401e84fb0d7a000c2cf805b13721f7c02383f906ee038a004c7050022000402f800b097e3abc293800d007a4a6c0078eac80030044293800100120032000c0190cfe031c00c867f00e600043a280828023149c0058019005a04dc4a68065006e00e428880111dc6006c2b0815b23be) (q (ReplayFast.packedGroup 1 0x27041af8009129a007ca48815f281a0684001861b237226da004c00113820d7c004900f00190026005800f007a061c4dd803500fe009c00e40058002) (ReplayFast.packedGroup 0 0x70016003c4dd80050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34218 : (runProg 6 (evenMask 217) (s34218,get4 s34218 0) p34218).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1958 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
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
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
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
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h30 h64 h76 h78 h87 h88 h91 h92 h96 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34218 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3758,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z997,Z5207,Z997,Z997⟩,⟨Z1986,(R Z6919 u16 16),Z1986,Z1986⟩,⟨Z2772,(R Z7563 u64 64),Z2772,Z2772⟩⟩,⟨⟨Z179,Z4048,Z179,Z179⟩,⟨(R u87 Z1189 87),Z5843,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2212 43),(R Z7098 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2965,(R (R Z7782 u30 30) u104 104),Z2965,Z2965⟩⟩,⟨⟨Z348,(R (R Z4751 u14 14) u78 78),Z348,Z348⟩,⟨(R u12 Z1425 12),Z6344,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2358 109),(R Z7300 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3209⟩,⟨⟨(R u109 Z663 109),(R (R Z5095 u14 14) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1756,(R Z6772 u16 16),Z1756,Z1756⟩,⟨(R u113 Z2554 113),(R Z7395 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3810,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1042,Z5341,Z1042,Z1042⟩,⟨Z2022,(R Z6949 u92 92),Z2022,Z2022⟩,⟨Z2795,(R (R Z7604 u30 30) u64 64),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4159 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1273,(R Z6066 u30 30),Z1273,Z1273⟩,⟨(R u107 Z2235 107),(R Z7175 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2991,(R Z7814 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z390,Z4793,Z390,Z390⟩,⟨Z1506,(R Z6446 u64 64),Z1506,Z1506⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7322 u16 16) u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3292⟩,⟨⟨Z775,(R (R (R Z5138 u14 14) u78 78) u96 96),Z775,Z775⟩,⟨(R u107 Z1815 107),(R Z6796 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2640,(R Z7438 u104 104),Z2640,Z2640⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3843,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,Z5495,Z1114,Z1114⟩,⟨Z2058,(R Z6998 u92 92),Z2058,Z2058⟩,⟨(R u87 Z2832 87),Z7730,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z277,(R (R Z4184 u14 14) u78 78),Z277,Z277⟩,⟨Z1311,(R Z6242 u16 16),Z1311,Z1311⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7200,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u12 Z475 12),Z4892,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z6594 u30 30),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u49 Z2502 49),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3325⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5156 u14 14) u78 78) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1862,(R Z6844 u92 92),Z1862,Z1862⟩,⟨(R u124 Z2671 124),(R Z7457 u30 30),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1138,(R Z5770 u96 96),Z1138,Z1138⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7044 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u88 Z2873 88),(R (R Z7757 u92 92) u104 104),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z324 u23 23),Z4308,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1352,(R Z6288 u16 16),Z1352,Z1352⟩,⟨(R u109 Z2322 109),(R (R Z7259 u30 30) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3185⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z5075 u14 14) u78 78),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u91 Z1617 91),(R Z6725 u104 104),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨Z2522,(R (R Z7371 u16 16) u104 104),Z2522,Z2522⟩,Z3385⟩,⟨⟨Z933,(R (R Z5174 u14 14) u78 78),Z933,Z933⟩,⟨(R u109 Z1918 109),(R Z6870 u104 104),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2726 113),(R Z7492 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3762,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1004,Z5241,Z1004,Z1004⟩,⟨(R Z1990 u104 104),(R (R Z6926 u16 16) u104 104),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2778,(R (R Z7588 u30 30) u92 92),Z2778,Z2778⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4130 u14 14) u78 78),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u87 Z1200 87),(R Z5968 u16 16),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2218 43),(R (R Z7131 u92 92) u104 104),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2972 u60 60),(R (R (R Z7786 u30 30) u64 64) u104 104),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z360,(R (R Z4757 u14 14) u78 78),Z360,Z360⟩,⟨Z1477,(R Z6378 u104 104),Z1477,Z1477⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7304 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨Z738,(R (R Z5100 u14 14) u78 78),Z738,Z738⟩,⟨Z1771,(R Z6776 u16 16),Z1771,Z1771⟩,⟨(R u113 Z2558 113),(R Z7402 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3818,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1067,Z5372,Z1067,Z1067⟩,⟨(R Z2044 u104 104),Z6960,(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨Z2816,(R Z7689 u92 92),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4168 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1279,Z6086,Z1279,Z1279⟩,⟨Z2242,(R Z7181 u16 16),Z2242,Z2242⟩,⟨(R u124 Z3089 124),(R (R Z7836 u64 64) u104 104),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4864 u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1514,Z6526,Z1514,Z1514⟩,⟨(R Z2483 u104 104),(R Z7327 u16 16),(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3298⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z5142 u14 14) u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u107 Z1828 107),Z6803,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2651,Z7442,Z2651,Z2651⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1125 88),(R Z5616 u96 96),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2062,(R (R Z7003 u30 30) u104 104),Z2062,Z2062⟩,⟨Z2841,(R (R (R Z7735 u30 30) u92 92) u104 104),Z2841,Z2841⟩⟩,⟨⟨Z289,Z4212,Z289,Z289⟩,⟨Z1321,(R (R Z6258 u16 16) u30 30),Z1321,Z1321⟩,⟨(R u45 Z2309 45),(R Z7238 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5060 u14 14) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1575,(R Z6630 u104 104),Z1575,Z1575⟩,⟨(R u113 Z2508 113),(R (R Z7357 u16 16) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3351⟩,⟨⟨Z905,(R (R Z5160 u14 14) u78 78),Z905,Z905⟩,⟨Z1873,(R (R Z6850 u30 30) u104 104),Z1873,Z1873⟩,⟨Z2681,(R Z7468 u104 104),Z2681,Z2681⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3978 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),Z5789,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2176,(R (R Z7059 u16 16) u30 30),Z2176,Z2176⟩,⟨(R u88 Z2881 88),(R Z7764 u92 92),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z330,Z4524,Z330,Z330⟩,⟨(R Z1356 u92 92),Z6306,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2326 109),(R Z7263 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3193⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z5080 u14 14) u78 78),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z6739 u30 30),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z7377 u16 16) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3394⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R (R Z5179 u14 14) u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u109 Z1931 109),Z6874,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2748,(R Z7527 u92 92),Z2748,Z2748⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,Z5286,Z1018,Z1018⟩,⟨Z1994,(R Z6930 u16 16),Z1994,Z1994⟩,⟨Z2782,(R Z7595 u92 92),Z2782,Z2782⟩⟩,⟨⟨(R Z192 u76 76),(R (R Z4145 u14 14) u78 78),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u88 (R u87 Z1233 87) 88),Z6000,(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨(R u43 Z2224 43),(R Z7141 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2979,(R (R Z7790 u30 30) u64 64),Z2979,Z2979⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4761 u14 14) u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1495,(R Z6416 u30 30),Z1495,Z1495⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7309 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3241⟩,⟨⟨(R Z749 u16 16),(R (R Z5118 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1775,Z6782,Z1775,Z1775⟩,⟨(R u113 Z2602 113),(R Z7410 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R Z5381 u96 96),Z1077,Z1077⟩,⟨Z2050,(R Z6982 u92 92),Z2050,Z2050⟩,⟨(R u87 Z2820 87),(R Z7697 u30 30),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z251,(R (R Z4172 u14 14) u78 78),Z251,Z251⟩,⟨Z1286,(R Z6170 u16 16),Z1286,Z1286⟩,⟨(R u43 Z2247 43),(R Z7186 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 (R Z3099 u123 123) 124),(R Z7850 u64 64),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4872,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1518,(R Z6554 u92 92),Z1518,Z1518⟩,⟨(R u49 Z2490 49),(R (R Z7331 u16 16) u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u124 Z3307 124)⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R (R Z5147 u14 14) u78 78),(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,⟨Z1849,(R Z6812 u104 104),Z1849,Z1849⟩,⟨(R u124 Z2659 124),(R Z7448 u92 92),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1130,(R Z5713 u96 96),Z1130,Z1130⟩,⟨Z2066,(R Z7007 u30 30),Z2066,Z2066⟩,⟨(R Z2861 u64 64),(R (R Z7739 u30 30) u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z296,Z4240,Z296,Z296⟩,⟨Z1338,(R Z6268 u16 16),Z1338,Z1338⟩,⟨(R u109 Z2313 109),(R (R Z7248 u30 30) u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z510 u78 78),(R (R Z5065 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z6657 u104 104),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u113 Z2512 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3359⟩,⟨⟨Z920,(R (R Z5165 u14 14) u78 78),Z920,Z920⟩,⟨(R Z1884 u104 104),(R Z6854 u30 30),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u113 Z2708 113),(R Z7477 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3988,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u88 (R u87 Z1179 87) 88),Z5798,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2199,(R (R Z7067 u16 16) u64 64),Z2199,Z2199⟩,⟨(R u49 Z2902 49),(R Z7772 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4576 u96 96),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u91 Z1398 91),(R Z6314 u30 30),(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨(R u45 Z2330 45),Z7288,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3199⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R (R Z5084 u14 14) u78 78),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6758 u104 104),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z7382 u16 16) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3420⟩,⟨⟨(R u91 (R u87 Z967 87) 91),(R (R Z5185 u14 14) u78 78),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1956,(R Z6900 u64 64),Z1956,Z1956⟩,⟨Z2755,(R Z7535 u30 30),Z2755,Z2755⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1028 88),Z5314,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2017,(R Z6937 u30 30),Z2017,Z2017⟩,⟨Z2786,(R Z7600 u30 30),Z2786,Z2786⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4150 u14 14) u78 78) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1243 88),Z6034,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u107 Z2228 107),(R Z7160 u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z2986 124),(R (R Z7795 u30 30) u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4766 u14 14) u78 78),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1499,Z6434,Z1499,Z1499⟩,⟨Z2435,(R Z7315 u16 16),Z2435,Z2435⟩,Z3261⟩,⟨⟨Z758,(R (R Z5122 u14 14) u78 78),Z758,Z758⟩,⟨Z1781,(R Z6787 u104 104),Z1781,Z1781⟩,⟨(R u113 Z2614 113),Z7421,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,Z5435,Z1095,Z1095⟩,⟨Z2054,(R Z6994 u92 92),Z2054,Z2054⟩,⟨Z2827,(R (R Z7704 u30 30) u64 64),Z2827,Z2827⟩⟩,⟨⟨Z270,(R (R Z4176 u14 14) u78 78),Z270,Z270⟩,⟨Z1305,Z6218,Z1305,Z1305⟩,⟨(R u107 Z2270 107),(R Z7192 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨Z455,Z4879,Z455,Z455⟩,⟨Z1563,(R (R Z6578 u30 30) u104 104),Z1563,Z1563⟩,⟨(R u49 Z2495 49),(R Z7348 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5151 u14 14) u78 78) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1858,(R (R Z6839 u30 30) u92 92),Z1858,Z1858⟩,⟨(R u124 Z2665 124),(R Z7453 u30 30),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1134 88),(R Z5754 u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2072,(R Z7030 u64 64),Z2072,Z2072⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7747 u64 64) u92 92),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z300,Z4263,Z300,Z300⟩,⟨Z1342,(R Z6278 u16 16),Z1342,Z1342⟩,⟨(R u109 Z2317 109),(R Z7255 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u107 Z551 107),(R (R Z5069 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1613 87),(R Z6715 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2517 113),(R (R Z7366 u16 16) u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3378⟩,⟨⟨Z929,(R (R Z5170 u14 14) u78 78),Z929,Z929⟩,⟨(R Z1888 u104 104),(R Z6863 u104 104),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u113 Z2718 113),Z7484,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3654⟩⟩,⟨⟨⟨Z164,Z4016,Z164,Z164⟩,⟨(R u88 (R u87 Z1183 87) 88),Z5827,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2203,(R Z7081 u64 64),Z2203,Z2203⟩,⟨Z2946,(R Z7777 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u87 Z342 87),Z4648,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),(R Z6328 u104 104),(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨(R u45 Z2335 45),(R Z7296 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3205⟩,⟨⟨(R u45 Z634 45),(R (R Z5091 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1742,(R Z6766 u16 16),Z1742,Z1742⟩,⟨(R u113 Z2550 113),(R Z7388 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3437⟩,⟨⟨Z989,(R (R Z5192 u14 14) u78 78),Z989,Z989⟩,⟨Z1964,(R Z6908 u30 30),Z1964,Z1964⟩,⟨Z2764,(R Z7552 u104 104),Z2764,Z2764⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z998,Z5211,Z998,Z998⟩,⟨Z1987,(R (R Z6922 u16 16) u92 92),Z1987,Z1987⟩,⟨Z2774,(R Z7578 u92 92),Z2774,Z2774⟩⟩,⟨⟨Z180,(R (R Z4122 u14 14) u78 78),Z180,Z180⟩,⟨(R u87 Z1190 87),Z5858,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2213 43),(R Z7106 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2968 u60 60),(R (R Z7783 u30 30) u104 104),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z353,(R (R Z4752 u14 14) u78 78),Z353,Z353⟩,⟨(R u12 Z1427 12),Z6350,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2360 109),(R (R Z7301 u16 16) u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3210⟩,⟨⟨(R u109 Z664 109),(R (R Z5096 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1768,(R (R Z6773 u16 16) u104 104),Z1768,Z1768⟩,⟨(R u113 Z2555 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3813,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1063 u23 23),Z5345,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2034,(R Z6950 u30 30),Z2034,Z2034⟩,⟨Z2801,Z7628,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4160 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1275 u27 27),(R Z6068 u30 30),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u107 Z2237 107),(R Z7177 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2997,(R Z7819 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u88 Z391 88),(R Z4828 u96 96),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1507,(R Z6494 u92 92),Z1507,Z1507⟩,⟨Z2477,(R (R Z7323 u16 16) u30 30),Z2477,Z2477⟩,Z3293⟩,⟨⟨Z776,(R (R Z5139 u14 14) u78 78),Z776,Z776⟩,⟨(R u107 Z1818 107),(R Z6797 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2647,Z7439,Z2647,Z2647⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1122 88),Z5499,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2059,(R Z6999 u92 92),Z2059,Z2059⟩,⟨(R u87 Z2833 87),(R Z7732 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z283,(R (R Z4186 u14 14) u78 78),Z283,Z283⟩,⟨Z1315,(R Z6244 u16 16),Z1315,Z1315⟩,⟨(R u45 Z2299 45),(R Z7201 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z484 u14 14),Z4894,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1570 u78 78),(R (R Z6597 u30 30) u64 64),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u49 Z2505 49),(R (R Z7354 u16 16) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3327⟩,⟨⟨Z883,(R (R Z5157 u14 14) u78 78),Z883,Z883⟩,⟨Z1863,(R (R Z6847 u64 64) u92 92),Z1863,Z1863⟩,⟨(R u124 Z2672 124),(R Z7458 u30 30),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,(R Z5773 u96 96),Z1140,Z1140⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7053 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u88 Z2875 88),(R (R (R Z7758 u64 64) u92 92) u104 104),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R Z325 u23 23),Z4368,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1353,(R (R Z6290 u16 16) u64 64),Z1353,Z1353⟩,⟨(R u109 Z2323 109),(R Z7260 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3186⟩,⟨⟨(R u12 Z573 12),(R (R Z5077 u14 14) u78 78),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u87 Z1618 87),Z6727,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2523 49),(R Z7373 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3388⟩,⟨⟨Z934,(R (R Z5176 u14 14) u78 78),Z934,Z934⟩,⟨(R u109 Z1924 109),(R Z6871 u104 104),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2731,(R (R Z7522 u30 30) u92 92),Z2731,Z2731⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1005,Z5278,Z1005,Z1005⟩,⟨(R Z1991 u104 104),(R Z6927 u16 16),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2779,(R Z7590 u92 92),Z2779,Z2779⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4132 u14 14) u78 78),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 (R u87 Z1228 87) 88),Z5978,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨(R u43 Z2221 43),(R Z7133 u92 92),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 Z2973 124),(R Z7787 u30 30),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z366,(R (R (R Z4758 u14 14) u78 78) u96 96),Z366,Z366⟩,⟨(R Z1489 u30 30),Z6406,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7305 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z746 u16 16),(R (R Z5101 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1772,(R Z6777 u16 16),Z1772,Z1772⟩,⟨(R u49 Z2576 49),(R Z7405 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3489⟩⟩,⟨⟨⟨Z35,Z3821,Z35,Z35⟩,⟨(R Z1068 u23 23),(R Z5373 u96 96),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z2046 u104 104),(R Z6961 u92 92),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u87 Z2817 87),(R Z7693 u92 92),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4169 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u91 Z1281 91),Z6094,(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u43 Z2243 43),(R (R Z7182 u16 16) u104 104),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3090 124),(R Z7837 u104 104),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z406,(R Z4867 u96 96),Z406,Z406⟩,⟨Z1515,Z6528,Z1515,Z1515⟩,⟨Z2484,(R Z7328 u16 16),Z2484,Z2484⟩,(R u124 Z3301 124)⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),(R (R Z5143 u14 14) u78 78),(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,⟨(R u107 Z1830 107),(R Z6805 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2652 u60 60),(R Z7443 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1126,Z5628,Z1126,Z1126⟩,⟨Z2063,(R Z7004 u30 30),Z2063,Z2063⟩,⟨Z2843,(R (R Z7736 u30 30) u92 92),Z2843,Z2843⟩⟩,⟨⟨Z292,Z4220,Z292,Z292⟩,⟨Z1322,(R (R Z6260 u16 16) u30 30),Z1322,Z1322⟩,⟨(R u45 Z2310 45),(R Z7239 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5062 u14 14) u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1576,Z6638,Z1576,Z1576⟩,⟨(R u113 Z2509 113),(R (R Z7358 u16 16) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3352⟩,⟨⟨Z906,(R (R Z5161 u14 14) u78 78),Z906,Z906⟩,⟨Z1877,(R Z6851 u30 30),Z1877,Z1877⟩,⟨(R u49 Z2682 49),(R Z7473 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3633⟩⟩,⟨⟨⟨Z139,(R (R Z3979 u14 14) u78 78),Z139,Z139⟩,⟨(R u88 (R u87 Z1176 87) 88),Z5791,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2177,(R Z7061 u16 16),Z2177,Z2177⟩,⟨(R u88 Z2884 88),(R (R Z7765 u64 64) u92 92),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z331,Z4536,Z331,Z331⟩,⟨(R Z1357 u92 92),Z6308,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2327 109),(R (R Z7264 u30 30) u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3195⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z5081 u14 14) u78 78),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z6742 u104 104),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2527 49),(R Z7378 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3395⟩,⟨⟨(R Z959 u23 23),(R (R Z5181 u14 14) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1939,Z6875,Z1939,Z1939⟩,⟨Z2749,(R (R Z7530 u64 64) u92 92),Z2749,Z2749⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1021 88),Z5293,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1995 u104 104),(R (R Z6931 u16 16) u64 64),(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2783,(R Z7597 u30 30),Z2783,Z2783⟩⟩,⟨⟨(R Z193 u76 76),(R (R Z4146 u14 14) u78 78),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u88 (R u87 Z1234 87) 88),(R Z6006 u104 104),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨(R u43 Z2225 43),(R Z7142 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z2983 124),(R Z7791 u30 30),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4762 u14 14) u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1496,Z6418,Z1496,Z1496⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7310 u16 16) u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3246⟩,⟨⟨Z752,(R (R Z5119 u14 14) u78 78),Z752,Z752⟩,⟨Z1778,(R Z6783 u92 92),Z1778,Z1778⟩,⟨(R u113 Z2604 113),Z7412,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1082 87),Z5384,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2051,Z6988,Z2051,Z2051⟩,⟨Z2821,(R Z7701 u30 30),Z2821,Z2821⟩⟩,⟨⟨Z263,(R (R Z4173 u14 14) u78 78),Z263,Z263⟩,⟨Z1287,(R Z6172 u16 16),Z1287,Z1287⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z7187 u16 16) u64 64),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R u124 (R (R Z3100 u92 92) u123 123) 124)⟩,⟨⟨(R u65 Z440 65),Z4874,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1550,(R Z6562 u92 92),Z1550,Z1550⟩,⟨(R u49 Z2491 49),(R (R Z7343 u16 16) u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3314 u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5148 u14 14) u78 78) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1850,(R Z6830 u30 30),Z1850,Z1850⟩,⟨(R u124 Z2662 124),(R Z7449 u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3559⟩⟩,⟨⟨⟨Z87,Z3875,Z87,Z87⟩,⟨Z1131,Z5726,Z1131,Z1131⟩,⟨Z2067,(R (R Z7008 u30 30) u64 64),Z2067,Z2067⟩,⟨(R Z2863 u24 24),(R (R (R Z7740 u30 30) u64 64) u92 92),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R Z297 u78 78),Z4246,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1339,(R (R Z6270 u16 16) u104 104),Z1339,Z1339⟩,⟨(R u109 Z2314 109),(R (R Z7251 u92 92) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z5066 u14 14) u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u91 Z1610 91),(R Z6658 u104 104),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u113 Z2513 113),(R (R Z7363 u16 16) u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3372⟩,⟨⟨Z923,(R (R Z5166 u14 14) u78 78),Z923,Z923⟩,⟨(R Z1885 u104 104),(R (R Z6855 u30 30) u64 64),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u113 Z2712 113),(R (R Z7478 u64 64) u104 104),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4000,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u88 (R u87 Z1180 87) 88),Z5807,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2200,Z7071,Z2200,Z2200⟩,⟨(R u113 Z2928 113),(R Z7774 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z335,(R Z4584 u96 96),Z335,Z335⟩,⟨(R u91 Z1400 91),(R Z6316 u30 30),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u45 Z2331 45),(R Z7292 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3200⟩,⟨⟨Z618,(R (R Z5086 u14 14) u78 78),Z618,Z618⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6759,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z7384 u16 16) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3432⟩,⟨⟨(R u91 Z971 91),(R (R Z5186 u14 14) u78 78),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1958,(R Z6901 u16 16),Z1958,Z1958⟩,⟨Z2757,(R Z7536 u30 30),Z2757,Z2757⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3795,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1031,Z5316,Z1031,Z1031⟩,⟨Z2018,Z6939,Z2018,Z2018⟩,⟨Z2787,(R Z7601 u30 30),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4152 u14 14) u78 78) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1246 88),(R Z6040 u16 16),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u107 Z2230 107),(R Z7169 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z2987 124),(R (R Z7796 u30 30) u64 64),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z384,(R (R Z4767 u14 14) u78 78),Z384,Z384⟩,⟨Z1500,Z6438,Z1500,Z1500⟩,⟨(R Z2456 u64 64),(R Z7316 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3262 u123 123)⟩,⟨⟨Z772,(R (R Z5123 u14 14) u78 78),Z772,Z772⟩,⟨Z1782,Z6788,Z1782,Z1782⟩,⟨(R u113 Z2617 113),(R Z7434 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3831,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1101,Z5463,Z1101,Z1101⟩,⟨Z2055,(R (R Z6995 u92 92) u104 104),Z2055,Z2055⟩,⟨(R u87 Z2828 87),Z7716,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4181 u14 14) u78 78),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1307,(R Z6234 u16 16),Z1307,Z1307⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7193 u30 30),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3105⟩,⟨⟨Z459,Z4881,Z459,Z459⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R Z6580 u30 30) u104 104),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u49 Z2496 49),(R Z7349 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3321⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5152 u14 14) u78 78) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1859,(R Z6840 u92 92),Z1859,Z1859⟩,⟨(R u124 Z2668 124),(R Z7454 u30 30),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1135 88),(R Z5756 u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7032,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2867,(R Z7750 u92 92),Z2867,Z2867⟩⟩,⟨⟨Z309,Z4272,Z309,Z309⟩,⟨Z1343,(R Z6280 u16 16),Z1343,Z1343⟩,⟨(R u109 Z2319 109),(R (R Z7256 u64 64) u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z5071 u14 14) u78 78),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1614,(R Z6721 u92 92),Z1614,Z1614⟩,⟨(R u113 Z2518 113),(R (R Z7367 u16 16) u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3380⟩,⟨⟨Z930,(R (R Z5171 u14 14) u78 78),Z930,Z930⟩,⟨(R Z1889 u104 104),Z6867,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u113 Z2719 113),(R Z7485 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3656⟩⟩,⟨⟨⟨Z173,Z4020,Z173,Z173⟩,⟨(R u88 (R u87 Z1184 87) 88),Z5828,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2204,(R Z7086 u30 30),Z2204,Z2204⟩,⟨Z2952,(R Z7778 u30 30),Z2952,Z2952⟩⟩,⟨⟨(R u87 Z343 87),Z4692,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),Z6336,(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,⟨(R u45 Z2337 45),(R (R Z7297 u16 16) u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3206⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5092 u14 14) u78 78) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1743,(R Z6768 u16 16),Z1743,Z1743⟩,⟨(R u113 Z2551 113),(R Z7390 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3439⟩,⟨⟨Z991,Z5195,Z991,Z991⟩,⟨Z1975,Z6913,Z1975,Z1975⟩,⟨Z2768,(R (R Z7556 u64 64) u104 104),Z2768,Z2768⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z999,Z5221,Z999,Z999⟩,⟨Z1988,(R (R Z6923 u16 16) u30 30),Z1988,Z1988⟩,⟨Z2776,Z7584,Z2776,Z2776⟩⟩,⟨⟨Z183,(R (R Z4124 u14 14) u78 78),Z183,Z183⟩,⟨(R u87 Z1193 87),Z5864,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2214 43),Z7126,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2970 u60 60),(R (R Z7784 u30 30) u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z354,(R (R Z4753 u14 14) u78 78),Z354,Z354⟩,⟨(R u12 Z1430 12),(R Z6366 u30 30),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2361 109),(R Z7302 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3211⟩,⟨⟨(R Z665 u78 78),(R (R Z5097 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1769,(R Z6774 u16 16),Z1769,Z1769⟩,⟨(R u113 Z2556 113),Z7400,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3816,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1064 u23 23),Z5351,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2041,(R Z6953 u104 104),Z2041,Z2041⟩,⟨(R Z2810 u23 23),(R Z7629 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4164 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1276 u27 27),Z6074,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u107 Z2239 107),(R (R Z7178 u16 16) u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3011 43),(R (R Z7822 u64 64) u104 104),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u88 Z393 88),Z4852,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1509,(R Z6496 u92 92),Z1509,Z1509⟩,⟨Z2480,(R Z7325 u16 16),Z2480,Z2480⟩,(R u124 Z3295 124)⟩,⟨⟨Z812,(R (R Z5140 u14 14) u78 78),Z812,Z812⟩,⟨(R u107 Z1819 107),(R Z6800 u104 104),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2649 u60 60),Z7440,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3849,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1123 88),(R Z5611 u96 96),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2060,(R Z7001 u30 30),Z2060,Z2060⟩,⟨Z2834,(R (R Z7733 u30 30) u92 92),Z2834,Z2834⟩⟩,⟨⟨Z285,(R (R Z4188 u14 14) u78 78),Z285,Z285⟩,⟨Z1316,(R Z6252 u16 16),Z1316,Z1316⟩,⟨(R u45 Z2300 45),(R Z7206 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z495,(R (R Z5057 u14 14) u78 78),Z495,Z495⟩,⟨(R (R Z1571 u78 78) u96 96),(R (R Z6598 u30 30) u64 64),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u113 Z2506 113),(R (R Z7355 u16 16) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3328⟩,⟨⟨Z894,(R (R Z5158 u14 14) u78 78),Z894,Z894⟩,⟨Z1866,(R Z6848 u30 30),Z1866,Z1866⟩,⟨(R u124 Z2674 124),(R Z7459 u30 30),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3886,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1141,(R Z5779 u96 96),Z1141,Z1141⟩,⟨Z2155,(R Z7054 u16 16),Z2155,Z2155⟩,⟨Z2877,(R Z7759 u92 92),Z2877,Z2877⟩⟩,⟨⟨Z328,Z4464,Z328,Z328⟩,⟨(R Z1354 u92 92),(R (R Z6292 u16 16) u64 64),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2324 109),(R Z7261 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3188⟩,⟨⟨(R u12 Z579 12),(R (R (R Z5078 u14 14) u78 78) u96 96),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R Z6730 u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2524 49),(R Z7374 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3390⟩,⟨⟨Z936,(R (R Z5177 u14 14) u78 78),Z936,Z936⟩,⟨(R u109 Z1925 109),(R Z6872 u104 104),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2734,(R (R Z7525 u92 92) u104 104),Z2734,Z2734⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1009,Z5280,Z1009,Z1009⟩,⟨(R Z1992 u104 104),(R Z6928 u16 16),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2780,(R Z7592 u92 92),Z2780,Z2780⟩⟩,⟨⟨Z190,(R (R Z4138 u14 14) u78 78),Z190,Z190⟩,⟨(R u88 (R u87 Z1230 87) 88),(R Z5994 u30 30),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨(R u43 Z2222 43),(R Z7138 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2975 124),(R Z7788 u30 30),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4759 u14 14) u78 78),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1493,(R Z6410 u92 92),Z1493,Z1493⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7306 u16 16) u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z747 u16 16),(R (R Z5116 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1773,(R (R Z6778 u16 16) u64 64),Z1773,Z1773⟩,⟨(R u49 Z2579 49),Z7406,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1070 87),(R Z5375 u96 96),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R Z2047 u104 104),(R Z6962 u30 30),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨Z2818,(R Z7695 u92 92),Z2818,Z2818⟩⟩,⟨⟨Z244,(R (R Z4170 u14 14) u78 78),Z244,Z244⟩,⟨(R u91 Z1283 91),(R Z6108 u16 16),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u43 Z2244 43),(R Z7183 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3092 124),(R (R Z7839 u64 64) u104 104),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4868,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1516,(R (R Z6534 u30 30) u92 92),Z1516,Z1516⟩,⟨(R Z2485 u104 104),(R Z7329 u16 16),(R Z2485 u104 104),(R Z2485 u104 104)⟩,(R u124 Z3302 124)⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (R Z5144 u14 14) u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1833,(R Z6808 u92 92),Z1833,Z1833⟩,⟨(R Z2653 u60 60),(R (R Z7444 u30 30) u92 92),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,Z5642,Z1127,Z1127⟩,⟨Z2064,(R Z7005 u30 30),Z2064,Z2064⟩,⟨Z2846,(R (R Z7737 u30 30) u92 92),Z2846,Z2846⟩⟩,⟨⟨(R Z294 u78 78),Z4224,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1323,(R Z6264 u16 16),Z1323,Z1323⟩,⟨(R u45 Z2311 45),Z7244,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R (R Z5063 u14 14) u78 78) u96 96),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1582,Z6648,Z1582,Z1582⟩,⟨(R u113 Z2510 113),(R (R Z7360 u16 16) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3353⟩,⟨⟨Z907,(R (R Z5163 u14 14) u78 78),Z907,Z907⟩,⟨Z1879,(R Z6852 u30 30),Z1879,Z1879⟩,⟨(R u49 Z2688 49),(R Z7474 u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3635⟩⟩,⟨⟨⟨Z141,(R (R Z3980 u14 14) u78 78),Z141,Z141⟩,⟨(R u88 (R u87 Z1177 87) 88),Z5792,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2178,(R (R Z7062 u16 16) u104 104),Z2178,Z2178⟩,⟨(R Z2887 u104 104),(R (R Z7768 u64 64) u92 92),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u87 Z332 87),Z4540,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1359 u92 92),(R Z6310 u92 92),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2328 109),(R Z7281 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3197⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z5082 u14 14) u78 78),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z6748 u16 16),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2528 49),(R Z7379 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3397⟩,⟨⟨(R Z960 u27 27),(R (R Z5182 u14 14) u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1943,(R Z6891 u92 92),Z1943,Z1943⟩,⟨Z2750,(R (R Z7533 u30 30) u104 104),Z2750,Z2750⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1022 88),Z5294,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1996,Z6935,Z1996,Z1996⟩,⟨Z2784,(R Z7598 u30 30),Z2784,Z2784⟩⟩,⟨⟨Z194,(R (R Z4147 u14 14) u78 78),Z194,Z194⟩,⟨(R u88 (R u87 Z1237 87) 88),(R Z6008 u104 104),(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨(R u107 Z2226 107),(R Z7143 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z2984 124),(R Z7792 u30 30),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z380,(R (R Z4763 u14 14) u78 78),Z380,Z380⟩,⟨Z1497,Z6422,Z1497,Z1497⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7311 u16 16) u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3258 u123 123)⟩,⟨⟨Z753,(R (R Z5120 u14 14) u78 78),Z753,Z753⟩,⟨Z1779,(R Z6784 u30 30),Z1779,Z1779⟩,⟨(R u113 Z2605 113),(R Z7413 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3828,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1083 87),Z5391,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2052,Z6990,Z2052,Z2052⟩,⟨(R u87 Z2822 87),(R Z7702 u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4174 u14 14) u78 78),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u91 Z1292 91),Z6182,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z7189,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R u124 (R (R Z3101 u92 92) u123 123) 124)⟩,⟨⟨(R u65 Z446 65),Z4876,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1552,(R Z6564 u92 92),Z1552,Z1552⟩,⟨(R u49 Z2492 49),(R (R Z7344 u16 16) u30 30),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3318⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5149 u14 14) u78 78) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1853,(R Z6833 u104 104),Z1853,Z1853⟩,⟨(R u124 Z2663 124),(R Z7451 u92 92),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3560⟩⟩,⟨⟨⟨Z88,Z3877,Z88,Z88⟩,⟨(R u88 Z1132 88),Z5737,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2068,(R Z7021 u64 64),Z2068,Z2068⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7742 u92 92) u104 104),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),Z4248,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1340,(R (R Z6272 u16 16) u104 104),Z1340,Z1340⟩,⟨(R u109 Z2315 109),(R Z7253 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3158⟩,⟨⟨Z512,(R (R Z5067 u14 14) u78 78),Z512,Z512⟩,⟨(R u91 Z1611 91),Z6694,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u113 Z2515 113),(R (R (R Z7364 u16 16) u30 30) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3373⟩,⟨⟨Z926,(R (R Z5167 u14 14) u78 78),Z926,Z926⟩,⟨(R Z1886 u104 104),(R Z6857 u104 104),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u113 Z2713 113),Z7479,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3652⟩⟩,⟨⟨⟨Z160,Z4008,Z160,Z160⟩,⟨(R u88 (R u87 Z1181 87) 88),Z5818,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2201,(R Z7073 u30 30),Z2201,Z2201⟩,⟨(R u113 Z2937 113),(R (R Z7775 u30 30) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u87 Z336 87),Z4616,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),Z6320,(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R u45 Z2332 45),(R Z7293 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3202⟩,⟨⟨(R u45 Z631 45),(R (R Z5087 u14 14) u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6764 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),(R (R Z7385 u16 16) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3433⟩,⟨⟨(R u91 (R u87 Z979 87) 91),(R (R Z5188 u14 14) u78 78),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1959,Z6902,Z1959,Z1959⟩,⟨Z2759,(R Z7537 u30 30),Z2759,Z2759⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3799,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1034 88),(R Z5317 u96 96),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2020,(R Z6940 u104 104),Z2020,Z2020⟩,⟨Z2789,(R Z7602 u30 30),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4156 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u88 Z1253 88) u96 96),Z6050,(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨(R u107 Z2232 107),(R Z7173 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z2988 124),(R Z7802 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4789 u96 96),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1501,Z6442,Z1501,Z1501⟩,⟨(R Z2457 u16 16),(R Z7318 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3263 u123 123)⟩,⟨⟨Z773,(R (R Z5125 u14 14) u78 78),Z773,Z773⟩,⟨Z1784,Z6790,Z1784,Z1784⟩,⟨(R Z2626 u123 123),(R Z7435 u30 30),(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3832,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1102,Z5473,Z1102,Z1102⟩,⟨Z2056,(R Z6996 u92 92),Z2056,Z2056⟩,⟨Z2830,(R Z7721 u104 104),Z2830,Z2830⟩⟩,⟨⟨(R Z272 u14 14),(R (R Z4182 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1309,(R Z6236 u16 16),Z1309,Z1309⟩,⟨(R u107 Z2273 107),(R Z7196 u104 104),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u12 Z463 12),Z4884,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R Z1567 u96 96),(R Z6586 u30 30),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R u49 Z2499 49),(R Z7351 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3322⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5153 u14 14) u78 78) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1860,(R (R Z6842 u92 92) u104 104),Z1860,Z1860⟩,⟨(R u124 Z2669 124),(R (R Z7455 u30 30) u104 104),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1136 88),(R Z5757 u96 96),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7033 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2868,(R (R Z7754 u92 92) u104 104),Z2868,Z2868⟩⟩,⟨⟨(R Z321 u23 23),Z4280,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1350,(R Z6284 u16 16),Z1350,Z1350⟩,⟨(R u109 Z2320 109),(R Z7257 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u107 Z556 107),(R (R Z5072 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z6722 u30 30),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u113 Z2520 113),(R (R Z7368 u16 16) u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3382⟩,⟨⟨Z931,(R (R Z5172 u14 14) u78 78),Z931,Z931⟩,⟨Z1890,(R Z6868 u64 64),Z1890,Z1890⟩,⟨(R u113 Z2720 113),(R Z7488 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3658⟩⟩,⟨⟨⟨Z174,Z4032,Z174,Z174⟩,⟨(R u87 Z1186 87),Z5830,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2205,(R Z7089 u104 104),Z2205,Z2205⟩,⟨Z2953,(R Z7779 u30 30),Z2953,Z2953⟩⟩,⟨⟨(R u87 Z345 87),Z4720,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R u91 Z1412 91) u123 123),Z6340,(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u109 Z2356 109),(R (R Z7298 u16 16) u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3207⟩,⟨⟨(R u109 Z659 109),(R (R Z5093 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1754,(R (R Z6769 u16 16) u92 92),Z1754,Z1754⟩,⟨(R u113 Z2552 113),(R Z7393 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3460⟩,⟨⟨Z992,Z5197,Z992,Z992⟩,⟨Z1976,(R Z6917 u16 16),Z1976,Z1976⟩,⟨Z2769,Z7557,Z2769,Z2769⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3761,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1003,(R Z5237 u96 96),Z1003,Z1003⟩,⟨Z1989,(R Z6925 u16 16),Z1989,Z1989⟩,⟨Z2777,Z7586,Z2777,Z2777⟩⟩,⟨⟨Z186,(R (R Z4128 u14 14) u78 78),Z186,Z186⟩,⟨(R u87 Z1194 87),Z5865,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2216 43),(R (R Z7128 u30 30) u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2971,(R (R Z7785 u30 30) u104 104),Z2971,Z2971⟩⟩,⟨⟨Z357,(R (R Z4755 u14 14) u78 78),Z357,Z357⟩,⟨Z1466,(R Z6368 u30 30),Z1466,Z1466⟩,⟨(R u109 Z2363 109),(R Z7303 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3229⟩,⟨⟨Z724,(R (R Z5098 u14 14) u78 78),Z724,Z724⟩,⟨Z1770,(R Z6775 u16 16),Z1770,Z1770⟩,⟨(R u113 Z2557 113),(R Z7401 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1065 u23 23),(R Z5363 u96 96),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z2043 u104 104),(R Z6958 u64 64),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2815,(R (R Z7688 u30 30) u92 92),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4166 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1278 u27 27),(R Z6078 u104 104),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R (R u107 Z2241 107) u123 123),(R (R Z7179 u16 16) u30 30),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R u43 Z3016 43),(R Z7829 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4859 u96 96),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1513,Z6518,Z1513,Z1513⟩,⟨(R Z2482 u104 104),(R (R Z7326 u16 16) u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,(R u124 Z3296 124)⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),(R (R Z5141 u14 14) u78 78),(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,⟨(R u107 Z1827 107),Z6801,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2650 u60 60),Z7441,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1124 88),(R Z5612 u96 96),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2061,(R Z7002 u30 30),Z2061,Z2061⟩,⟨Z2840,(R (R Z7734 u30 30) u92 92),Z2840,Z2840⟩⟩,⟨⟨Z286,Z4196,Z286,Z286⟩,⟨Z1317,(R (R Z6256 u16 16) u92 92),Z1317,Z1317⟩,⟨(R u45 Z2301 45),(R Z7218 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z505,(R (R Z5058 u14 14) u78 78),Z505,Z505⟩,⟨Z1572,(R (R Z6600 u30 30) u64 64),Z1572,Z1572⟩,⟨(R u113 Z2507 113),(R (R (R Z7356 u16 16) u92 92) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3339⟩,⟨⟨Z904,(R (R Z5159 u14 14) u78 78),Z904,Z904⟩,⟨Z1867,(R Z6849 u30 30),Z1867,Z1867⟩,⟨Z2677,(R (R Z7460 u30 30) u64 64),Z2677,Z2677⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3977 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1146,(R Z5784 u96 96),Z1146,Z1146⟩,⟨Z2175,(R Z7055 u16 16),Z2175,Z2175⟩,⟨(R u88 Z2879 88),(R Z7763 u92 92),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u87 Z329 87),Z4520,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1355 u92 92),Z6298,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2325 109),(R Z7262 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3189⟩,⟨⟨(R u12 Z585 12),(R (R Z5079 u14 14) u78 78),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6732 u16 16),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z7376 u16 16) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3392⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R (R Z5178 u14 14) u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u109 Z1930 109),(R (R Z6873 u64 64) u104 104),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2746,(R Z7526 u92 92),Z2746,Z2746⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1016 88),Z5281,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1993 u104 104),(R Z6929 u16 16),(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2781,(R Z7593 u92 92),Z2781,Z2781⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4140 u14 14) u78 78),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u88 (R u87 Z1231 87) 88),(R Z5996 u30 30),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨(R u43 Z2223 43),(R (R Z7139 u30 30) u104 104),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z2976 124),(R Z7789 u30 30),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4760 u14 14) u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1494,(R Z6414 u30 30),Z1494,Z1494⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7307 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5117 u14 14) u78 78) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1774,Z6779,Z1774,Z1774⟩,⟨(R u49 Z2588 49),Z7408,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1071 87),(R Z5377 u96 96),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2048,Z6969,Z2048,Z2048⟩,⟨Z2819,(R (R Z7696 u64 64) u92 92),Z2819,Z2819⟩⟩,⟨⟨Z247,(R (R Z4171 u14 14) u78 78),Z247,Z247⟩,⟨(R u91 Z1284 91),Z6118,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7184 u16 16),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u124 Z3095 124),(R (R Z7841 u64 64) u104 104),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u65 Z434 65),Z4870,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1517,(R (R Z6546 u92 92) u104 104),Z1517,Z1517⟩,⟨(R Z2486 u104 104),(R Z7330 u16 16),(R Z2486 u104 104),(R Z2486 u104 104)⟩,Z3304⟩,⟨⟨(R (R Z828 u76 76) u96 96),(R (R Z5146 u14 14) u78 78),(R (R Z828 u76 76) u96 96),(R (R Z828 u76 76) u96 96)⟩,⟨Z1837,(R Z6809 u30 30),Z1837,Z1837⟩,⟨(R Z2654 u60 60),(R (R Z7447 u92 92) u104 104),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,(R Z5710 u96 96),Z1128,Z1128⟩,⟨Z2065,(R Z7006 u30 30),Z2065,Z2065⟩,⟨Z2852,(R (R Z7738 u30 30) u92 92),Z2852,Z2852⟩⟩,⟨⟨(R Z295 u78 78),Z4232,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1327,(R Z6266 u16 16),Z1327,Z1327⟩,⟨(R u45 Z2312 45),Z7246,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z509 u76 76),(R (R Z5064 u14 14) u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1588,(R Z6654 u104 104),Z1588,Z1588⟩,⟨(R u113 Z2511 113),(R (R (R Z7361 u16 16) u64 64) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3357⟩,⟨⟨Z908,(R (R Z5164 u14 14) u78 78),Z908,Z908⟩,⟨Z1883,(R Z6853 u30 30),Z1883,Z1883⟩,⟨(R u49 Z2694 49),(R Z7475 u104 104),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3984,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u88 (R u87 Z1178 87) 88),Z5797,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2195,(R Z7066 u16 16),Z2195,Z2195⟩,⟨Z2893,(R (R Z7770 u30 30) u104 104),Z2893,Z2893⟩⟩,⟨⟨Z333,Z4552,Z333,Z333⟩,⟨(R u91 Z1397 91),(R Z6312 u92 92),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨Z2329,(R (R Z7282 u64 64) u104 104),Z2329,Z2329⟩,Z3198⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z5083 u14 14) u78 78),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6755 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2529 49),(R Z7381 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3399⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R (R Z5183 u14 14) u78 78),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1955,(R Z6892 u30 30),Z1955,Z1955⟩,⟨Z2754,(R Z7534 u30 30),Z2754,Z2754⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1027 88),Z5303,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2006,(R Z6936 u92 92),Z2006,Z2006⟩,⟨Z2785,(R (R Z7599 u30 30) u104 104),Z2785,Z2785⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4148 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1239 88),(R Z6026 u64 64),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u107 Z2227 107),(R (R Z7144 u30 30) u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z2985 124),(R (R Z7793 u30 30) u64 64),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z381,(R (R Z4764 u14 14) u78 78),Z381,Z381⟩,⟨Z1498,Z6430,Z1498,Z1498⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7313 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3260 u123 123)⟩,⟨⟨Z755,(R (R Z5121 u14 14) u78 78),Z755,Z755⟩,⟨Z1780,Z6786,Z1780,Z1780⟩,⟨(R u113 Z2613 113),(R Z7414 u30 30),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3829,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1093,(R Z5433 u96 96),Z1093,Z1093⟩,⟨Z2053,(R (R Z6992 u30 30) u92 92),Z2053,Z2053⟩,⟨(R u87 Z2823 87),(R Z7703 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4175 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u91 Z1293 91),(R Z6198 u30 30),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u107 Z2269 107),Z7191,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩,⟨⟨(R u65 Z449 65),Z4878,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1554,(R Z6574 u30 30),Z1554,Z1554⟩,⟨(R u49 Z2493 49),(R Z7346 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3319⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5150 u14 14) u78 78) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1856,Z6837,Z1856,Z1856⟩,⟨Z2664,(R (R Z7452 u64 64) u92 92),Z2664,Z2664⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3878,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1133 88),Z5743,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2069,(R (R Z7026 u64 64) u104 104),Z2069,Z2069⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7744 u92 92),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z299 u78 78),Z4252,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1341,(R Z6276 u16 16),Z1341,Z1341⟩,⟨(R u109 Z2316 109),(R Z7254 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R (R Z5068 u14 14) u78 78),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u87 Z1612 87),Z6696,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2516 113),(R (R Z7365 u16 16) u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3375⟩,⟨⟨Z927,(R (R Z5168 u14 14) u78 78),Z927,Z927⟩,⟨Z1887,(R Z6862 u64 64),Z1887,Z1887⟩,⟨(R u113 Z2714 113),Z7480,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4012 u96 96),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u88 (R u87 Z1182 87) 88),Z5819,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2202,(R Z7076 u104 104),Z2202,Z2202⟩,⟨(R Z2942 u123 123),(R (R Z7776 u30 30) u104 104),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R u87 Z340 87),Z4620,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),(R Z6326 u104 104),(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,⟨(R u45 Z2334 45),(R Z7294 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3204⟩,⟨⟨(R u45 Z633 45),(R (R Z5089 u14 14) u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1731,(R Z6765 u16 16),Z1731,Z1731⟩,⟨(R u113 Z2549 113),(R (R Z7386 u16 16) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3434⟩,⟨⟨(R u91 (R u87 Z980 87) 91),(R (R Z5189 u14 14) u78 78),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1962,(R Z6907 u92 92),Z1962,Z1962⟩,⟨Z2762,(R (R Z7538 u30 30) u64 64),Z2762,Z2762⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1039 u92 92),Z5326,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2021,Z6944,Z2021,Z2021⟩,⟨Z2792,(R Z7603 u30 30),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4157 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1254,Z6058,Z1254,Z1254⟩,⟨(R u107 Z2234 107),(R Z7174 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2990,(R (R Z7807 u64 64) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u88 Z387 88),Z4792,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1503,Z6444,Z1503,Z1503⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7321 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u124 Z3291 124)⟩,⟨⟨Z774,(R (R Z5126 u14 14) u78 78),Z774,Z774⟩,⟨(R u43 Z1789 43),(R Z6792 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2628,Z7437,Z2628,Z2628⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3842,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,Z5483,Z1105,Z1105⟩,⟨Z2057,(R Z6997 u92 92),Z2057,Z2057⟩,⟨(R u87 Z2831 87),Z7728,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4183 u14 14) u78 78),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1310,(R Z6240 u16 16),Z1310,Z1310⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7198,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u45 Z3115 45)⟩,⟨⟨Z469,Z4885,Z469,Z469⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z6588 u30 30),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u49 Z2500 49),(R (R Z7352 u16 16) u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3324⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5155 u14 14) u78 78) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1861,(R Z6843 u92 92),Z1861,Z1861⟩,⟨Z2670,(R Z7456 u30 30),Z2670,Z2670⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1137 88),(R Z5769 u96 96),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7037 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u88 Z2870 88),(R (R Z7755 u92 92) u104 104),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R Z323 u23 23),Z4300,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1351,(R Z6286 u16 16),Z1351,Z1351⟩,⟨(R u109 Z2321 109),(R Z7258 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z5073 u14 14) u78 78),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z6724,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u113 Z2521 113),(R (R (R Z7369 u16 16) u30 30) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3384⟩,⟨⟨Z932,(R (R Z5173 u14 14) u78 78),Z932,Z932⟩,⟨(R u45 Z1892 45),(R Z6869 u104 104),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2725 113),(R Z7491 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3671⟩⟩,⟨⟨⟨Z177,Z4044,Z177,Z177⟩,⟨(R u87 Z1187 87),Z5838,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2206,(R Z7097 u92 92),Z2206,Z2206⟩,⟨Z2964,(R (R Z7781 u30 30) u64 64),Z2964,Z2964⟩⟩,⟨⟨(R u87 Z346 87),Z4732,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1424,Z6342,Z1424,Z1424⟩,⟨(R u109 Z2357 109),(R Z7299 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3208⟩,⟨⟨(R u109 Z660 109),(R (R Z5094 u14 14) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1755,(R (R Z6770 u16 16) u30 30),Z1755,Z1755⟩,⟨(R u113 Z2553 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3462⟩,⟨⟨Z993,(R Z5198 u96 96),Z993,Z993⟩,⟨Z1979,(R Z6918 u16 16),Z1979,Z1979⟩,⟨Z2770,Z7558,Z2770,Z2770⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34218 ok34218)
