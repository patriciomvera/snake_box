import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s31989 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 837756396002066460) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668971721) (lf 7010501415318493364236) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927719) (lf 9002812842170206535722) (lf 7449927719) (lf 7449927719))) (node (node (lf 900799099506311300) (lf 1143993478645571600) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739076749) (lf 9298113863140357341214) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297806) (lf 101164599672846) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718443) (lf 7231979461982978293816) (lf 17114718443) (lf 17114718443))) (node (node (lf 1187857) (lf 1135023662652096547) (lf 1187857) (lf 1187857)) (node (lf 1107989973884518550) (lf 14966489108) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 581655) (lf 936838893184614436) (lf 581655) (lf 581655)) (lf 16980599027)) (node (node (lf 1279072873654468628) (lf 17046683676) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 2089151) (lf 720654014831771656) (lf 2089151) (lf 2089151)) (node (lf 14832804045) (lf 7010528450110397169700) (lf 14832804045) (lf 14832804045)) (lf 3473693))) (node (node (node (lf 1335443) (lf 3228003) (lf 1335443) (lf 1335443)) (node (lf 101716168335525) (lf 900814488306286620) (lf 101716168335525) (lf 101716168335525)) (node (lf 13758980235) (lf 801717702841729036) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 129753781469226) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476885643) (lf 13826023502) (lf 11476885643) (lf 11476885643)) (node (lf 16040386703) (lf 8265042170506912530496) (lf 16040386703) (lf 16040386703)) (node (lf 123709085573325) (lf 846766899831537684) (lf 123709085573325) (lf 123709085573325)) (node (lf 15973843152) (lf 1062963873886077008) (lf 15973843152) (lf 15973843152))) (node (node (lf 88520417992841) (lf 112159850332176) (lf 88520417992841) (lf 88520417992841)) (node (lf 103916399648939) (lf 1826976) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023575) (lf 1044928582776586282) (lf 2023575) (lf 2023575)) (lf 139105067180221)) (node (node (lf 8191210140627843072142) (lf 116559507521576) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115624272032) (lf 747672308155727880) (lf 106115624272032) (lf 106115624272032)) (node (lf 1585320401457315920) (lf 8707664933691781955620) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 10994520700901422022666) (lf 1144019866924613660) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114912724082829) (lf 936852085981970444) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 114361826410544) (lf 16040943787) (lf 16040943787))) (node (node (lf 112709673787531) (lf 112163272884252) (lf 112709673787531) (lf 112709673787531)) (node (lf 11215908654132547092496) (lf 8265096221399022469198) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14027399313) (lf 103364025516052) (lf 14027399313) (lf 14027399313)) (node (lf 8389566549) (lf 129757942218856) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013756563) (lf 6198817656675055681552) (lf 12013756563) (lf 12013756563)) (node (lf 106115557187757) (lf 122607894986800) (lf 106115557187757) (lf 106115557187757)) (node (lf 1007691) (lf 11946688562) (lf 1007691) (lf 1007691)) (lf 14093884494345342271550)) (node (node (lf 1368227) (lf 113262180548666) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 114358336749576) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 104464611000356) (lf 1876131) (lf 1876131)) (lf 3506491))) (node (node (node (lf 13355786375) (lf 3539325) (lf 13355786375) (lf 13355786375)) (node (lf 24741897609229) (lf 1144037459110920220) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 134149814779916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676941) (lf 9002839868166017318962) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961593097067841052682) (lf 954870336271843392) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 7852040213) (lf 122608164110348) (lf 7852040213) (lf 7852040213)) (node (lf 134704470204565) (lf 936852086518841364) (lf 134704470204565) (lf 134704470204565)) (lf 2089207)) (node (node (lf 10671546503) (lf 8265060158517142978576) (lf 10671546503) (lf 10671546503)) (node (lf 12953575611) (lf 1728700) (lf 12953575611) (lf 12953575611)) (node (lf 2056347) (lf 13154648132) (lf 2056347) (lf 2056347)) (lf 3178765)) (node (node (lf 1324080283297005574) (lf 116561923440716) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 1646665) (lf 8707529812508821061644) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 1044938478783889446) (lf 7315693605) (lf 7315693605)) (lf 3457353)))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 927828389891653660) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443769540) (lf 8781388846397831544844) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 9002839863767970807850) (lf 15638257831) (lf 15638257831))) (node (node (lf 900812294115631236) (lf 13087522846) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1062944631225090188) (lf 7600923341861002149928) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523156041) (lf 12617629710) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911055) (lf 9002947957855609290808) (lf 16040911055) (lf 16040911055))) (node (node (lf 26939175854089) (lf 1135030259721961507) (lf 26939175854089) (lf 26939175854089)) (node (lf 4362543145) (lf 122607493185586) (lf 4362543145) (lf 4362543145)) (node (lf 1827033) (lf 11007164452) (lf 1827033) (lf 1827033)) (lf 17114816747)) (node (node (lf 1302559) (lf 105563719991326) (lf 1302559) (lf 1302559)) (node (lf 35738356228145) (lf 738678308946083848) (lf 35738356228145) (lf 35738356228145)) (node (lf 794719) (lf 93469494558756) (lf 794719) (lf 794719)) (lf 3408159))) (node (node (node (lf 872488965) (lf 3211625) (lf 872488965) (lf 872488965)) (node (lf 128105521160359) (lf 1008900880973791260) (lf 128105521160359) (lf 128105521160359)) (node (lf 1679437) (lf 936825693676109836) (lf 1679437) (lf 1679437)) (node (lf 1049465172316979368) (lf 855781789896425520) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42333143932939) (lf 15033172035) (lf 42333143932939) (lf 42333143932939)) (node (lf 130853293572238) (lf 9371864829330008408128) (lf 130853293572238) (lf 130853293572238)) (node (lf 14027448521) (lf 9002749779680795328532) (lf 14027448521) (lf 14027448521)) (node (lf 16846332147) (lf 1099008064067895404) (lf 16846332147) (lf 16846332147))) (node (node (lf 114908697043081) (lf 139647641436176) (lf 114908697043081) (lf 114908697043081)) (node (lf 138001394393259) (lf 1004403882979688484) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973385289) (lf 101165807632432) (lf 5973385289) (lf 5973385289)) (lf 139104127525053)) (node (node (lf 123708011454623) (lf 102266124582956) (lf 123708011454623) (lf 123708011454623)) (node (lf 1614019) (lf 846770197561163784) (lf 1614019) (lf 1614019)) (node (lf 8302034753247350751392) (lf 7010591500505180471332) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3244331))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 10994736881380117200906) (lf 1144024264971190300) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912724033677) (lf 12617613324) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 1540144) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835717) (lf 123158389325852) (lf 112711552835717) (lf 112711552835717)) (node (lf 16308920467) (lf 9298167936022699835476) (lf 16308920467) (lf 16308920467)) (node (lf 1745107) (lf 1098959680723877908) (lf 1745107) (lf 1745107)) (lf 138554908754148)) (node (node (lf 1946329093) (lf 7527028265980833103888) (lf 1946329093) (lf 1946329093)) (node (lf 105565801365676) (lf 1728560) (lf 105565801365676) (lf 105565801365676)) (node (lf 1827037) (lf 12349341752) (lf 1827037) (lf 1827037)) (lf 1148553160883421374)) (node (node (lf 3020234789) (lf 139650460008506) (lf 3020234789) (lf 3020234789)) (node (lf 8412670172896167502018) (lf 639588116121894924) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 9003074047650059616292) (lf 1990891) (lf 1990891)) (lf 3375425))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 59926672416805) (lf 9371720695450234617886) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028197556295) (lf 103364831592462) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906480301) (lf 12617924658) (lf 15906480301) (lf 15906480301))) (node (node (lf 87420906365063) (lf 927851487487967304) (lf 87420906365063) (lf 87420906365063)) (node (lf 12416606375) (lf 1099000914021089292) (lf 12416606375) (lf 12416606375)) (node (lf 9002984002601856041108) (lf 8707718968091217477652) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1693418338862825528)) (node (node (lf 2080612379) (lf 9372080975723843518480) (lf 2080612379) (lf 2080612379)) (node (lf 12953575583) (lf 13154017348) (lf 12953575583) (lf 12953575583)) (node (lf 6510321741) (lf 15570567272) (lf 6510321741) (lf 6510321741)) (lf 3326221)) (node (node (lf 1384615) (lf 116562057658446) (lf 1384615) (lf 1384615)) (node (lf 57729796874249) (lf 765699906978791436) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 129753513033766) (lf 15906709733) (lf 15906709733)) (lf 3490125)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 57727649128485) (lf 1144001175226662940) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443769480) (lf 765688905688498188) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 1062952877561839658) (lf 1908841) (lf 1908841))) (node (node (lf 5033271307) (lf 12482723875) (lf 5033271307) (lf 5033271307)) (node (lf 12819194023) (lf 7600977385056530694184) (lf 12819194023) (lf 12819194023)) (node (lf 44535523123217) (lf 801728704534691860) (lf 44535523123217) (lf 44535523123217)) (node (lf 1958095) (lf 129754720993336) (lf 1958095) (lf 1958095))) (node (node (lf 44531361882121) (lf 1144052856904466556) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638576115755) (lf 116011631378500) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728711) (lf 1044926383753330726) (lf 1728711) (lf 1728711)) (lf 2072701)) (node (node (lf 10551960982613777399822) (lf 116558836432926) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691421881) (lf 936836692550746120) (lf 106115691421881) (lf 106115691421881)) (node (lf 1843423) (lf 855774093315014692) (lf 1843423) (lf 1843423)) (lf 3178789))) (node (node (node (lf 1409392645) (lf 3178861) (lf 1409392645) (lf 1409392645)) (node (lf 128104447385737) (lf 1008908577555300380) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 7010564465713276665868) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449960523) (lf 11945787440) (lf 7449960523) (lf 7449960523))) (node (node (lf 42334217805837) (lf 17046683683) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055115281) (lf 8265096213702441074752) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085556937) (lf 6789167512429386874900) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 114361960628286) (lf 2007157) (lf 2007157))) (node (node (lf 936828446616682632) (lf 837748699420655632) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 102816351084699) (lf 1004407181514620964) (lf 102816351084699) (lf 102816351084699)) (node (lf 729161) (lf 127554087092272) (lf 729161) (lf 729161)) (lf 1139548160517701820)) (node (node (lf 123158188531870) (lf 113261241024556) (lf 123158188531870) (lf 123158188531870)) (node (lf 46734412161093) (lf 97865662087176) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 9002839860469435924516) (lf 843877) (lf 843877)) (lf 3178801))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102815948431499) (lf 1135019264605519900) (lf 102815948431499) (lf 102815948431499)) (node (lf 121509793800333) (lf 7674728317161321299980) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429720636300764741676) (lf 13153894448) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 918828891648401546) (lf 900827138461597726) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3825623061) (lf 1004392885984198664) (lf 3825623061) (lf 3825623061)) (node (lf 1744981) (lf 7010564470111323176980) (lf 1744981) (lf 1744981)) (lf 138554908639444)) (node (node (lf 14228299922) (lf 8264979093723850162192) (lf 14228299922) (lf 14228299922)) (node (lf 138551351550124) (lf 1062965522885083192) (lf 138551351550124) (lf 138551351550124)) (node (lf 1810587) (lf 127555966599272) (lf 1810587) (lf 1810587)) (lf 3252619)) (node (node (lf 95119098552453) (lf 116561118134336) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172895966150788) (lf 6051198665889813790732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 828753594659766310) (lf 1990819) (lf 1990819)) (lf 3522881))) (node (node (node (lf 9740205152083120300038) (lf 107212047613968) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 103915460059301) (lf 7379562407478526738462) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929432590) (lf 90169483231246) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127393965) (lf 9003074055346641010738) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113810124972175) (lf 1135017065582231619) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416508055) (lf 14966423564) (lf 12416508055) (lf 12416508055)) (node (lf 974937) (lf 127553281785876) (lf 974937) (lf 974937)) (lf 2056315)) (node (node (lf 10671579283) (lf 12482723868) (lf 10671579283) (lf 10671579283)) (node (lf 140200686117023) (lf 16376389748) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389369941) (lf 747687701318516772) (lf 8389369941) (lf 8389369941)) (lf 3326223)) (node (node (lf 15503532199) (lf 123159530176596) (lf 15503532199) (lf 15503532199)) (node (lf 128106595147973) (lf 936836692819181580) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 855777391849898026) (lf 16443613413) (lf 16443613413)) (lf 3440975)))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 1597575) (lf 1597575)) (node (lf 31339370061833) (lf 927833887449874460) (lf 31339370061833) (lf 31339370061833)) (node (lf 5167996939) (lf 7010528436916257636364) (lf 5167996939) (lf 5167996939)) (node (lf 13282128667113555558440) (lf 104465013653546) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476770955) (lf 12886237248) (lf 11476770955) (lf 11476770955)) (node (lf 16040583339) (lf 9298077849736501100602) (lf 16040583339) (lf 16040583339)) (node (lf 53331750395921) (lf 10738630676) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040927441) (lf 1044942878306795588) (lf 16040927441) (lf 16040927441))) (node (node (lf 10035389090457605750796) (lf 94567664025616) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105016045559987) (lf 129757338665068) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023647) (lf 828755800662409258) (lf 2023647) (lf 2023647)) (lf 1711436586065690716)) (node (node (lf 105014166282383) (lf 94569274638376) (lf 105014166282383) (lf 105014166282383)) (node (lf 869299194305118368) (lf 738665108900970504) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1843297) (lf 11006246948) (lf 1843297) (lf 1843297)) (lf 3326245))) (node (node (node (lf 4630683653) (lf 3342701) (lf 4630683653) (lf 4630683653)) (node (lf 1044928033423917192) (lf 927847081589604380) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947084) (lf 8707691942095406694412) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 1062950674377408560) (lf 15906726091) (lf 15906726091))) (node (node (lf 81000834017453136398098442) (lf 107213926793244) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1369129474381414440) (lf 9298113886230101524552) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 123709085556881) (lf 9002776801278559600660) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389566549) (lf 114362363281476) (lf 8389566549) (lf 8389566549))) (node (node (lf 1204243) (lf 927820693310242832) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029082) (lf 122608164356138) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123159866671304) (lf 1310768) (lf 123159866671304) (lf 123159866671304)) (lf 69827243663423)) (node (node (lf 303139) (lf 139649520484396) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 936852085713534984) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 1062952877159186468) (lf 1892581) (lf 1892581)) (lf 3326257))) (node (node (node (lf 2617368583) (lf 3416479) (lf 2617368583) (lf 2617368583)) (node (lf 1417261) (lf 1144027563506122780) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 114358605185036) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726061) (lf 15838576688) (lf 15906726061) (lf 15906726061))) (node (node (lf 43432789811215) (lf 918841537910636588) (lf 43432789811215) (lf 43432789811215)) (node (lf 7852154901) (lf 950340894631034892) (lf 7852154901) (lf 7852154901)) (node (lf 134704738771141) (lf 846777894947979284) (lf 134704738771141) (lf 134704738771141)) (lf 8523800691)) (node (node (lf 2080563219) (lf 8265006115321614434320) (lf 2080563219) (lf 2080563219)) (node (lf 69823350956063) (lf 116011631607876) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056403) (lf 1098982773421408318) (lf 2056403) (lf 2056403)) (lf 3211529)) (node (node (lf 1026915284316102818) (lf 116561655005256) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13490512007) (lf 6789068428839538032652) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 846777896155938854) (lf 7047258181) (lf 7047258181)) (lf 3227973))) (node (node (node (lf 92918464454789) (lf 918841536031588368) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304812884139) (lf 9298023791147809767454) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405666967695) (lf 936826793187737614) (lf 131405666967695) (lf 131405666967695)) (node (lf 1648386740300103782) (lf 882808893406216248) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 10671480967) (lf 1008918479804039244) (lf 10671480967) (lf 10671480967)) (node (lf 1107989974287270054) (lf 116011094409236) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 679959) (lf 765702107344224292) (lf 679959) (lf 679959)) (lf 8389615675)) (node (node (lf 12550627467) (lf 13825064988) (lf 12550627467) (lf 12550627467)) (node (lf 12819325087) (lf 630578717843881992) (lf 12819325087) (lf 12819325087)) (node (lf 8389369885) (lf 765702099828031524) (lf 8389369885) (lf 8389369885)) (lf 3522833)) (node (node (lf 1384489) (lf 139653010145376) (lf 1384489) (lf 1384489)) (node (lf 128107132035269) (lf 738667307924226060) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 7010564482205951082538) (lf 16443547813) (lf 16443547813)) (lf 3293521))))) (node (node (node (node (node (lf 90117) (lf 3473749) (lf 90117) (lf 90117)) (node (lf 31339370061863) (lf 864777994168942620) (lf 31339370061863) (lf 31339370061863)) (node (lf 119311039013001) (lf 7231862344203410636812) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040927463) (lf 97867943788586) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379454313395251101828) (lf 1335324) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130304812884109) (lf 7084387486198430908456) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092566125265038) (lf 936852086116188174) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 8707718987882426777656) (lf 16040943823) (lf 16040943823))) (node (node (lf 9346855575561) (lf 1135023662652096579) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515577) (lf 122606553661476) (lf 1515577) (lf 1515577)) (node (lf 974871) (lf 1044925284241702948) (lf 974871) (lf 974871)) (lf 16980599019)) (node (node (lf 1279072873654468620) (lf 92369580261406) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 17114325151) (lf 639585917098639368) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 7674611236765148987428) (lf 16980353237) (lf 16980353237)) (lf 3490077))) (node (node (node (lf 1597587) (lf 3309923) (lf 1597587) (lf 1597587)) (node (lf 92919941079177) (lf 918828887084204060) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772278987) (lf 828739301008605196) (lf 15772278987) (lf 15772278987)) (node (lf 15638241449) (lf 134151828045866) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624500363) (lf 14228676692) (lf 13624500363) (lf 13624500363)) (node (lf 16040583311) (lf 7600977398250670227520) (lf 16040583311) (lf 16040583311)) (node (lf 14027448525) (lf 7010501419716539875348) (lf 14027448525) (lf 14027448525)) (node (lf 15973810384) (lf 1098992670905106512) (lf 15973810384) (lf 15973810384))) (node (node (lf 114908697059465) (lf 116557896908816) (lf 114908697059465) (lf 114908697059465)) (node (lf 103916399648923) (lf 1004393987374891044) (lf 103916399648923) (lf 103916399648923)) (node (lf 9076798002143725928598) (lf 1062942981286101034) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 139104664527069)) (node (node (lf 8191210140077751713934) (lf 123156577386536) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115490054304) (lf 8560036922513145774088) (lf 106115490054304) (lf 106115490054304)) (node (lf 123709890896033) (lf 9002812838871671652388) (lf 123709890896033) (lf 123709890896033)) (lf 3326247))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 10994736881380184383522) (lf 918844280247222300) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 112713566560397) (lf 1044938477039058956) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846250155) (lf 127555966140464) (lf 16846250155) (lf 16846250155))) (node (node (lf 95117487743109) (lf 116559171977244) (lf 95117487743109) (lf 95117487743109)) (node (lf 1466419) (lf 9298113889528636407886) (lf 1466419) (lf 1466419)) (node (lf 15101206673) (lf 855765297221992468) (lf 15101206673) (lf 15101206673)) (node (lf 139104664576213) (lf 134156257230956) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7748434236364146507923) (lf 6862900443329807499280) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139101174472891) (lf 14161510448) (lf 139101174472891) (lf 139101174472891)) (node (lf 614427) (lf 103366442352696) (lf 614427) (lf 614427)) (lf 1148555360443678942)) (node (node (lf 1400995) (lf 116560715481146) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 129751499767816) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 107763145932836) (lf 1925351) (lf 1925351)) (lf 3211583))) (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964965) (lf 1144052852273938460) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 846758103335731214) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 101167015591986) (lf 15906676909) (lf 15906676909))) (node (node (lf 87420906365067) (lf 1008913531800387648) (lf 87420906365067) (lf 87420906365067)) (node (lf 1387172460663029780) (lf 950363984375562252) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 9003002018649834406084) (lf 1062952876085444628) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2023655)) (node (node (lf 1302679) (lf 9298077826646756917264) (lf 1302679) (lf 1302679)) (node (lf 106115691405471) (lf 1540191) (lf 106115691405471) (lf 106115691405471)) (node (lf 9224371956932425629850) (lf 1044949473497514064) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3195149)) (node (node (lf 1324114368224616482) (lf 123158993305676) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 57729796874309) (lf 9002677717688710758412) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 12617826342) (lf 7852564549) (lf 7852564549)) (lf 3375437)))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 954849988058529820) (lf 57727112241161) (lf 57727112241161)) (node (lf 7969930299079227113608) (lf 9002749775282748817420) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 101166478721066) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 13087604776) (lf 1138699) (lf 1138699)) (node (lf 1062952877763674252) (lf 7822284270745919422504) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412365) (lf 114358739402766) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958119) (lf 114361557975096) (lf 1958119) (lf 1958119))) (node (node (lf 44531361898505) (lf 1135030259721961539) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953526441) (lf 122607895838776) (lf 12953526441) (lf 12953526441)) (node (lf 1777863) (lf 765703206855852070) (lf 1777863) (lf 1777863)) (lf 17114816699)) (node (node (lf 34636696838159) (lf 109961766567966) (lf 34636696838159) (lf 34636696838159)) (node (lf 175926223028280) (lf 765699906710355976) (lf 175926223028280) (lf 175926223028280)) (node (lf 778319) (lf 801730896981262372) (lf 778319) (lf 778319)) (lf 3473695))) (node (node (node (lf 1409359877) (lf 3228009) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 1144008871808172060) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710733) (lf 1098955282677366796) (lf 59928551710733) (lf 59928551710733)) (node (lf 1925227) (lf 936846584397054000) (lf 1925227) (lf 1925227))) (node (node (lf 24740957921293) (lf 15033983072) (lf 24740957921293) (lf 24740957921293)) (node (lf 130854635782286) (lf 8265069192104676802624) (lf 130854635782286) (lf 130854635782286)) (node (lf 114912858284177) (lf 90169885884436) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443662515) (lf 15839232108) (lf 16443662515) (lf 16443662515))) (node (node (lf 114909770817677) (lf 711647907975233552) (lf 114909770817677) (lf 114909770817677)) (node (lf 105015911276715) (lf 116011094540324) (lf 105015911276715) (lf 105015911276715)) (node (lf 729173) (lf 12617777200) (lf 729173) (lf 729173)) (lf 1139548161054703836)) (node (node (lf 123708011454609) (lf 105564659515436) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630403) (lf 103363220209672) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764448) (lf 8560118002699601379364) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309867))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (node (lf 12550774955) (lf 927853678659469340) (lf 12550774955) (lf 12550774955)) (node (lf 130306960662733) (lf 8707718963693170966540) (lf 130306960662733) (lf 130306960662733)) (node (lf 68726792429645) (lf 1062953972912341040) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 774698310208405636) (lf 138551552344092) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133603213598867) (lf 9372081013107238862932) (lf 133603213598867) (lf 133603213598867)) (node (lf 1728707) (lf 9932505108) (lf 1728707) (lf 1728707)) (lf 138554908754132)) (node (node (lf 5704491029) (lf 7600833256674315042832) (lf 5704491029) (lf 5704491029)) (node (lf 138551351550138) (lf 1826864) (lf 138551351550138) (lf 138551351550138)) (node (lf 1810643) (lf 104466222415934) (lf 1810643) (lf 1810643)) (lf 9408965512754617893054)) (node (node (lf 3020201989) (lf 109964048269376) (lf 3020201989) (lf 3020201989)) (node (lf 7822338331541218279556) (lf 846754804666581004) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 129753378816036) (lf 1925315) (lf 1925315)) (lf 3408193))) (node (node (node (lf 40134926016521) (lf 3506559) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926672416781) (lf 7527109338470707314718) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929465414) (lf 936836692953399310) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590605) (lf 8707718984583891894322) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731956871) (lf 954873085252239432) (lf 9731956871) (lf 9731956871)) (node (lf 12416606359) (lf 9395920908) (lf 12416606359) (lf 12416606359)) (node (lf 9003002017000365523092) (lf 104463537258516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1693418338862694456)) (node (node (lf 3959660571) (lf 10603446300) (lf 3959660571) (lf 3959660571)) (node (lf 17114341567) (lf 1099008065611399276) (lf 17114341567) (lf 17114341567)) (node (lf 8389402717) (lf 15839002732) (lf 8389402717) (lf 8389402717)) (lf 3162383)) (node (node (lf 11342766215) (lf 123159127523406) (lf 11342766215) (lf 11342766215)) (node (lf 99135164195684672269221896) (lf 87970325856268) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 801734195516145706) (lf 16443580645) (lf 16443580645)) (lf 3539277)))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 864783491727163420) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443753096) (lf 6567806579146423091212) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047274569) (lf 1098981674580869162) (lf 7047274569) (lf 7047274569))) (node (node (lf 2885804043) (lf 12483584058) (lf 2885804043) (lf 2885804043)) (node (lf 11476983951) (lf 9371864816135868874792) (lf 11476983951) (lf 11476983951)) (node (lf 53331750412305) (lf 828750302298963988) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718415) (lf 134152767569976) (lf 17114718415) (lf 17114718415))) (node (node (lf 44533509398541) (lf 9663905808) (lf 44533509398541) (lf 44533509398541)) (node (lf 11585104751532957909018) (lf 122608701145156) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2023635) (lf 11141382182) (lf 2023635) (lf 2023635)) (lf 14020088513050675347548)) (node (node (lf 88521357615255) (lf 123155906297886) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115691421857) (lf 1044923083607834632) (lf 106115691421857) (lf 106115691421857)) (node (lf 1827023) (lf 936838887815643172) (lf 1827023) (lf 1827023)) (lf 3195173))) (node (node (node (lf 2483134469) (lf 3195245) (lf 2483134469) (lf 2483134469)) (node (lf 128105521160329) (lf 1135009369000722460) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551661581) (lf 8707664920497642422284) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449960491) (lf 103366441500720) (lf 7449960491) (lf 7449960491))) (node (node (lf 80999653353768227677749252) (lf 17046986878) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416605713) (lf 9298167925027583557696) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027432137) (lf 846770198366470164) (lf 14027432137) (lf 14027432137)) (node (lf 8389566579) (lf 9003074061943710777406) (lf 8389566579) (lf 8389566579))) (node (node (lf 936836693155233932) (lf 864770297587531792) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 138001260109995) (lf 1098994318561935396) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272277) (lf 129753110380592) (lf 15101272277) (lf 15101272277)) (lf 9335178535360133824700)) (node (node (lf 1008911880453079184) (lf 116559775957036) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55531042086981) (lf 846777894142672904) (lf 55531042086981) (lf 55531042086981)) (node (lf 876645) (lf 101166076067876) (lf 876645) (lf 876645)) (lf 3211569))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 12550758539) (lf 1144026463994478620) (lf 12550758539) (lf 12550758539)) (node (lf 130305886822541) (lf 9002893890470824935436) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788191944442740780) (lf 13959299120) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 918828891447050372) (lf 1008913529518686238) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7852204083) (lf 1004393985495842824) (lf 7852204083) (lf 7852204083)) (node (lf 64327135043605) (lf 8707664924895688933396) (lf 64327135043605) (lf 64327135043605)) (lf 2023543)) (node (node (lf 116558232961156) (lf 9371783738148436525072) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564735) (lf 1062972119954849848) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 129754989854828) (lf 1827019) (lf 1827019)) (lf 3293443)) (node (node (lf 125905692598437) (lf 123158187999296) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302198343) (lf 6272559594774731063308) (lf 5302198343) (lf 5302198343)) (node (lf 1597603) (lf 103365233475622) (lf 1597603) (lf 1597603)) (lf 3547567))) (node (node (node (lf 9740205152083120300036) (lf 878296495001272336) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 95119232770189) (lf 7527136360068471586846) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644899552838074382) (lf 846770197963816974) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298226494919463764140) (lf 129754318340146) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13892722831) (lf 1135017070347386952) (lf 13892722831) (lf 13892722831)) (node (lf 16577405095) (lf 116009215361044) (lf 16577405095) (lf 16577405095)) (node (lf 729111) (lf 9003074038853966594068) (lf 729111) (lf 729111)) (lf 8523849851)) (node (node (lf 10671579275) (lf 12885426204) (lf 10671579275) (lf 10671579275)) (node (lf 1564859) (lf 5239505895649074839560) (lf 1564859) (lf 1564859)) (node (lf 6241820701) (lf 6789149506826970382372) (lf 6241820701) (lf 6241820701)) (lf 3375377)) (node (node (lf 1368199) (lf 138552693194836) (lf 1368199) (lf 1368199)) (node (lf 128107132035271) (lf 1062937482385784844) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676933) (lf 1098971775351783466) (lf 15906676933) (lf 15906676933)) (lf 3457359)))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 1204363) (lf 1204363)) (node (lf 57728186064937) (lf 1008898681950502940) (lf 57728186064937) (lf 57728186064937)) (node (lf 7181295691) (lf 8707628891700623392780) (lf 7181295691) (lf 7181295691)) (node (lf 15638257865) (lf 107763548586026) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624254603) (lf 13087801408) (lf 13624254603) (lf 13624254603)) (node (lf 16040419471) (lf 9298113878533520130106) (lf 16040419471) (lf 16040419471)) (node (lf 53331750363153) (lf 6272631656766815633428) (lf 53331750363153) (lf 53331750363153)) (node (lf 15906709713) (lf 1062957276816310340) (lf 15906709713) (lf 15906709713))) (node (node (lf 79724190736521) (lf 102264245534736) (lf 79724190736521) (lf 79724190736521)) (node (lf 105016045559979) (lf 134154579869812) (lf 105016045559979) (lf 105016045559979)) (node (lf 1826967) (lf 103365502828586) (lf 1826967) (lf 1826967)) (lf 1711436585663037532)) (node (node (lf 8191075032088930599054) (lf 102265856147496) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115624304824) (lf 7010501413119470108680) (lf 106115624304824) (lf 106115624304824)) (node (lf 12986944728738600517712) (lf 6789203550022498926628) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162407))) (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962468488) (lf 954868679756480540) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827939107644646129676) (lf 9002839847275296391180) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726059) (lf 1098979471933243440) (lf 15906726059) (lf 15906726059))) (node (node (lf 81000834017453136196747268) (lf 107215269134364) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1369121227708629008) (lf 9371900862525073948744) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14027432081) (lf 93468420816916) (lf 14027432081) (lf 14027432081)) (node (lf 1024117) (lf 129755526299716) (lf 1024117) (lf 1024117))) (node (node (lf 10134659219) (lf 1008885487810871312) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 14161362986) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 761931) (lf 828760198708920370) (lf 761931) (lf 761931)) (lf 14093884496544902529118)) (node (node (lf 319523) (lf 105565599039546) (lf 319523) (lf 319523)) (node (lf 117111747322053) (lf 1044938476770623496) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 1098981674178215972) (lf 1925349) (lf 1925349)) (lf 3522869))) (node (node (node (lf 9597689991) (lf 3441021) (lf 9597689991) (lf 9597689991)) (node (lf 26941055131685) (lf 1135023662652096540) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 127552744914956) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639757) (lf 16375513136) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 43432789794827) (lf 1008913530458210348) (lf 43432789794827) (lf 43432789794827)) (node (lf 3825508373) (lf 116009215295500) (lf 3825508373) (lf 3825508373)) (node (lf 134704738771093) (lf 8707691946493453205524) (lf 134704738771093) (lf 134704738771093)) (lf 17114783987)) (node (node (lf 2080563207) (lf 9371810759746200797200) (lf 2080563207) (lf 2080563207)) (node (lf 69823216705567) (lf 129756533588076) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728667) (lf 12751994942) (lf 1728667) (lf 1728667)) (lf 3227913)) (node (node (lf 8412490009117514285188) (lf 123158724870216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503843527) (lf 846758103201513484) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 8560118003799113007142) (lf 7047258149) (lf 7047258149)) (lf 3293509))) (node (node (node (lf 110510650499205) (lf 1008913528579162128) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739125901) (lf 9371810767442782191646) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405532717199) (lf 9529851918) (lf 131405532717199) (lf 131405532717199)) (node (lf 1648378493627318350) (lf 1044938479991849016) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 13892706439) (lf 1135019269370642508) (lf 13892706439) (lf 13892706439)) (node (lf 1107989974287270038) (lf 1062965520469164052) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 778311) (lf 90170691289124) (lf 778311) (lf 778311)) (lf 8523833451)) (node (node (lf 837756402512576650) (lf 14227767324) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17114325179) (lf 6789032397843495747592) (lf 17114325179) (lf 17114325179)) (node (lf 15101305045) (lf 6567806592340562624548) (lf 15101305045) (lf 15101305045)) (lf 3375389)) (node (node (lf 26940786663461) (lf 139654889193596) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455598217) (lf 6567779557548658819084) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 7231925411090868355114) (lf 15369543845) (lf 15369543845)) (lf 3342673))))) (node (node (node (node (node (lf 90119) (lf 3490133) (lf 90119) (lf 90119)) (node (lf 26940786663433) (lf 900806791724777500) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035209) (lf 7674584201973245181964) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 7010591503803715354666) (lf 16577798375) (lf 16577798375))) (node (node (lf 900812293645844612) (lf 1597468) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 846771849111306380) (lf 7379562412976084877352) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8781650092016033906830) (lf 1062952875682791438) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958123) (lf 104465953177656) (lf 1958123) (lf 1958123))) (node (node (lf 26939175854093) (lf 1135023667417153620) (lf 26939175854093) (lf 26939175854093)) (node (lf 532537) (lf 122606956314666) (lf 532537) (lf 532537)) (node (lf 103367511432038938879508502) (lf 1062939682751217700) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16980598971)) (node (node (lf 10478164980977407000588) (lf 94568603549726) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325151) (lf 846754804398145544) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 8707628904894762926116) (lf 16980353229) (lf 16980353229)) (lf 3522845))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 927836086473162780) (lf 128104447402149) (lf 128104447402149)) (node (lf 13893197963) (lf 103363488645132) (lf 13893197963) (lf 13893197963)) (node (lf 128108474212521) (lf 828760191729549360) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7453250302387237781643) (lf 15033172003) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 104465014505614) (lf 8265060184905422045248) (lf 104465014505614) (lf 104465014505614)) (node (lf 114912858316945) (lf 7231862348601457147924) (lf 114912858316945) (lf 114912858316945)) (node (lf 15839592656) (lf 13960183888) (lf 15839592656) (lf 15839592656))) (node (node (lf 114909770817679) (lf 123154966773776) (lf 114909770817679) (lf 114909770817679)) (node (lf 138001394393267) (lf 122606552743972) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777753) (lf 1098971778305130538) (lf 1777753) (lf 1777753)) (lf 139104664527037)) (node (node (lf 106113677910161) (lf 138549740404776) (lf 106113677910161) (lf 106113677910161)) (node (lf 1597507) (lf 91268592222216) (lf 1597507) (lf 1597507)) (node (lf 123709622460577) (lf 97867541135396) (lf 123709622460577) (lf 123709622460577)) (lf 3162411))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 10994736873683535806474) (lf 927851479636181020) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130305886871693) (lf 1062952875548573708) (lf 130305886871693) (lf 130305886871693)) (node (lf 15772246187) (lf 129754989428784) (lf 15772246187) (lf 15772246187))) (node (node (lf 112709673787525) (lf 116561319460892) (lf 112709673787525) (lf 112709673787525)) (node (lf 12550824083) (lf 9371900865823608832078) (lf 12550824083) (lf 12550824083)) (node (lf 8265082710607389065360) (lf 936830091722620948) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 139104664461525)) (node (node (lf 1220629) (lf 7084261372214724771856) (lf 1220629) (lf 1220629)) (node (lf 139100906021037) (lf 14966816816) (lf 139100906021037) (lf 139100906021037)) (node (lf 1007643) (lf 1044936279357980728) (lf 1007643) (lf 1007643)) (lf 1148555360443547838)) (node (node (lf 1466531) (lf 123157785346106) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 134149546344456) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 114360215797796) (lf 1990887) (lf 1990887)) (lf 3244351))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964941) (lf 7084306415907579953182) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028331806795) (lf 765699907113009166) (lf 61028331806795) (lf 61028331806795)) (node (lf 16980484301) (lf 936852088532107314) (lf 16980484301) (lf 16980484301))) (node (node (lf 9731956875) (lf 1135014321366990912) (lf 9731956875) (lf 9731956875)) (node (lf 1387172460662915092) (lf 1004407179904008204) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 8117540287063797563540) (lf 1098981673104474132) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7852597305)) (node (node (lf 1237127) (lf 9371864802941729341456) (lf 1237127) (lf 1237127)) (node (lf 140200686117051) (lf 1827004) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810525) (lf 1098992669026058320) (lf 1810525) (lf 1810525)) (lf 3244301)) (node (node (lf 10847144904496058220550) (lf 138552156323916) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535120437257) (lf 81373255860236) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 114360350015526) (lf 7852564517) (lf 7852564517)) (lf 3391821)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 31339370061861) (lf 1008893184392282140) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560226109437932765320) (lf 90169349013516) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 882808892466692138) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 11544059948) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 8265006128515753967656) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523155985) (lf 765699907515662356) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718415) (lf 127555697705016) (lf 17114718415) (lf 17114718415))) (node (node (lf 44533509398543) (lf 1135030264486920288) (lf 44533509398543) (lf 44533509398543)) (node (lf 12886417576) (lf 14161510560) (lf 12886417576) (lf 12886417576)) (node (lf 2023641) (lf 91270202916902) (lf 2023641) (lf 2023641)) (lf 16846315707)) (node (node (lf 10551960965571011592206) (lf 112160789856286) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223028272) (lf 87970057420808) (lf 175926223028272) (lf 175926223028272)) (node (lf 1040479) (lf 828752495148138532) (lf 1040479) (lf 1040479)) (lf 3490079))) (node (node (node (lf 2483101701) (lf 3309929) (lf 2483101701) (lf 2483101701)) (node (lf 101716168319113) (lf 864793387331960860) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162629) (lf 9395634188) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 1062947375842476080) (lf 7449976939) (lf 7449976939))) (node (node (lf 42333143965709) (lf 16912769148) (lf 42333143965709) (lf 42333143965709)) (node (lf 130854635749518) (lf 9298086860234290741312) (lf 130854635749518) (lf 130854635749518)) (node (lf 15101206735) (lf 765693303735009300) (lf 15101206735) (lf 15101206735)) (node (lf 16846315699) (lf 15973449838) (lf 16846315699) (lf 16846315699))) (node (node (lf 114909770817673) (lf 756683904920027152) (lf 114909770817673) (lf 114909770817673)) (node (lf 105015911211163) (lf 122608164306980) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288969) (lf 107762877497392) (lf 6510288969) (lf 6510288969)) (lf 1139548161054703804)) (node (node (lf 105563922088080) (lf 109962706092076) (lf 105563922088080) (lf 105563922088080)) (node (lf 1663171) (lf 1044909887320358920) (lf 1663171) (lf 1663171)) (node (lf 1013431976714698912) (lf 8707691955289546227748) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3326251))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 11611234443) (lf 954875276826345500) (lf 11611234443) (lf 11611234443)) (node (lf 121510062301325) (lf 9002866868873060663308) (lf 121510062301325) (lf 121510062301325)) (node (lf 68726792233005) (lf 1098982770468175920) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918813498284261508) (lf 139646432993308) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1089973376418857106) (lf 9372081019704308629600) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1990867) (lf 6789203541226405904404) (lf 1990867) (lf 1990867)) (lf 134706416615636)) (node (node (lf 10000416900) (lf 9371720687753653223440) (lf 10000416900) (lf 10000416900)) (node (lf 1135012671898730668) (lf 14161428530) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1810635) (lf 107764757299268) (lf 1810635) (lf 1810635)) (lf 3162371)) (node (node (lf 6778363941) (lf 112163071557696) (lf 6778363941) (lf 6778363941)) (node (lf 8412634141899923931268) (lf 7674485122781442850828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 134151425392676) (lf 1925283) (lf 1925283)) (lf 3440961))) (node (node (node (lf 79791760605864921497911300) (lf 123158389325859) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 8264979101420431556638) (lf 59926403915789) (lf 59926403915789)) (node (lf 100948774286038799349235726) (lf 10738581518) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590573) (lf 114361155321906) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 113809185431687) (lf 1008916280780783688) (lf 113809185431687) (lf 113809185431687)) (node (lf 16577405107) (lf 14161117196) (lf 16577405107) (lf 16577405107)) (node (lf 729171) (lf 9002893894868871446548) (lf 729171) (lf 729171)) (lf 1693418338057388088)) (node (node (lf 3959676955) (lf 11274616860) (lf 3959676955) (lf 3959676955)) (node (lf 12953575583) (lf 15839518828) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 15973220462) (lf 6510321693) (lf 6510321693)) (lf 3244303)) (node (node (lf 15503532199) (lf 138552290541646) (lf 15503532199) (lf 15503532199)) (node (lf 99135754527523827993837576) (lf 103364831576076) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241477) (lf 828755793683021866) (lf 15638241477) (lf 15638241477)) (lf 3359055)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 57728185999397) (lf 900812289282998300) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 6789167508031340363788) (lf 1663051) (lf 1663051)) (node (lf 7047258185) (lf 12617859114) (lf 7047258185) (lf 7047258185))) (node (node (lf 9597722763) (lf 12482797626) (lf 9597722763) (lf 9597722763)) (node (lf 16040419495) (lf 9371864818334892130348) (lf 16040419495) (lf 16040419495)) (node (lf 53331750395977) (lf 103364831641620) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960233) (lf 12752224318) (lf 16040960233) (lf 16040960233))) (node (node (lf 44533509398537) (lf 86871082516496) (lf 44533509398537) (lf 44533509398537)) (node (lf 11585104751532957843482) (lf 114359947386960) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1728663) (lf 93469226172458) (lf 1728663) (lf 1728663)) (lf 1711436586065756268)) (node (node (lf 88521357615247) (lf 138549069316126) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115691389089) (lf 10738532360) (lf 106115691389089) (lf 106115691389089)) (node (lf 2089183) (lf 1044925280483147812) (lf 2089183) (lf 2089183)) (lf 3227941))) (node (node (node (lf 4630618117) (lf 3244397) (lf 4630618117) (lf 4630618117)) (node (lf 828755251310133384) (lf 1144016568389681180) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344827939109294114947140) (lf 97865930522636) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 855785088431358000) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000833945388945089052676) (lf 17046683715) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416572945) (lf 9371954901322555981888) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912724066449) (lf 7010528441314304147476) (lf 114912724066449) (lf 114912724066449)) (node (lf 7852679253) (lf 129755123646526) (lf 7852679253) (lf 7852679253))) (node (node (lf 936836693155233928) (lf 900799095143366672) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 7010609527555859234970) (lf 14161313828) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14564368585) (lf 130852622024752) (lf 14564368585) (lf 14564368585)) (lf 1139544861982818492)) (node (node (lf 1008911880453079184) (lf 123156845821996) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 97926681079912863791333380) (lf 101164197019656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 936852087592583204) (lf 876647) (lf 876647)) (lf 3244337))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 15772115115) (lf 1008919572671741980) (lf 15772115115) (lf 15772115115)) (node (lf 130306960629901) (lf 107761535320076) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484331) (lf 15570108464) (lf 16980484331) (lf 16980484331))) (node (node (lf 918828891648401540) (lf 900827139132686376) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3422855189) (lf 122604673695752) (lf 3422855189) (lf 3422855189)) (node (lf 102762974726248130400632900) (lf 9002812830075578630164) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1040503)) (node (node (lf 14228299908) (lf 7379562399781945344016) (lf 14228299908) (lf 14228299908)) (node (lf 35738356244511) (lf 14161477688) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826971) (lf 134153036365940) (lf 1826971) (lf 1826971)) (lf 3350935)) (node (node (lf 125905424130181) (lf 138551351017536) (lf 125905424130181) (lf 125905424130181)) (node (lf 13893181639) (lf 666609713886167052) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 1044926379994775590) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178821))) (node (node (node (lf 92918464454791) (lf 878307490117713936) (lf 92918464454791) (lf 92918464454791)) (node (lf 130303739125925) (lf 7822284265248361283614) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405666967755) (lf 93468018163726) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 130853829984306) (lf 1957999) (lf 1957999))) (node (node (lf 10671480971) (lf 1144024269602144328) (lf 10671480971) (lf 10671480971)) (node (lf 12819259559) (lf 122606285127700) (lf 12819259559) (lf 12819259559)) (node (lf 680007) (lf 129752305074196) (lf 680007) (lf 680007)) (lf 8389615731)) (node (node (lf 12550660251) (lf 13422362652) (lf 12550660251) (lf 12550660251)) (node (lf 12819325087) (lf 720652915320127496) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 8560036937906308562980) (lf 8389369933) (lf 8389369933)) (lf 3408145)) (node (node (lf 1892519) (lf 139652204838996) (lf 1892519) (lf 1892519)) (node (lf 114912455614601) (lf 10738565132) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676901) (lf 11408900138) (lf 15906676901) (lf 15906676901)) (lf 3539279)))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 1335435) (lf 1335435)) (node (lf 57727649128457) (lf 1144006672784883740) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893214411) (lf 9002776796880513089548) (lf 13893214411) (lf 13893214411)) (node (lf 15638257833) (lf 127554758180906) (lf 15638257833) (lf 15638257833))) (node (node (lf 11476787339) (lf 13423370312) (lf 11476787339) (lf 11476787339)) (node (lf 12819161231) (lf 7527172407557188288576) (lf 12819161231) (lf 12819161231)) (node (lf 12396576851988690042896) (lf 6567779561946705330196) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15973843176) (lf 13154877508) (lf 15973843176) (lf 15973843176))) (node (node (lf 88520417992845) (lf 105562780467216) (lf 88520417992845) (lf 88520417992845)) (node (lf 105016045559963) (lf 134155385176180) (lf 105016045559963) (lf 105016045559963)) (node (lf 2023623) (lf 882798996190953514) (lf 2023623) (lf 2023623)) (lf 139105067245805)) (node (node (lf 8191210140627843104918) (lf 105564391079976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 869299194305118368) (lf 8560027915313891016712) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1585320401457348696) (lf 846774597486788644) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211559))) (node (node (node (lf 9463472261) (lf 3342703) (lf 9463472261) (lf 9463472261)) (node (lf 1044936279962452104) (lf 1008911876090232860) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344827939109294114897932) (lf 101164465455116) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 12348489776) (lf 16846282987) (lf 16846282987))) (node (node (lf 81000834017453136398098436) (lf 109964249595932) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1369129474381414416) (lf 9372081006510169096264) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 15101206729) (lf 801722100888240148) (lf 15101206729) (lf 15101206729)) (node (lf 958565) (lf 127557308317776) (lf 958565) (lf 958565))) (node (node (lf 10403094675) (lf 1134986279256293392) (lf 10403094675) (lf 10403094675)) (node (lf 9224218816401005428890) (lf 14966669354) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1007709) (lf 103366039699506) (lf 1007709) (lf 1007709)) (lf 14093884496544902398014)) (node (node (lf 352291) (lf 109963645616186) (lf 352291) (lf 352291)) (node (lf 125907840344261) (lf 12617580552) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 12617809956) (lf 1990885) (lf 1990885)) (lf 3359035))) (node (node (node (lf 10134560903) (lf 3473789) (lf 10134560903) (lf 10134560903)) (node (lf 26941055131661) (lf 1144030862041055260) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 9003074034455920082956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 846777896961245234) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9961376916589078724614) (lf 900827140743299136) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 7852204069) (lf 950360685840629772) (lf 7852204069) (lf 7852204069)) (node (lf 134705007206597) (lf 9002839851673342902292) (lf 134705007206597) (lf 134705007206597)) (lf 2023667)) (node (node (lf 10671546515) (lf 7527172381168909221904) (lf 10671546515) (lf 10671546515)) (node (lf 1432179870104240158) (lf 134154580099188) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 2056395) (lf 936856485370658884) (lf 2056395) (lf 2056395)) (lf 3293449)) (node (node (lf 1026913085091496068) (lf 138551887888456) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13893165191) (lf 7010429357724455305228) (lf 13893165191) (lf 13893165191)) (node (lf 7852630117) (lf 101166210285606) (lf 7852630117) (lf 7852630117)) (lf 3342661))) (node (node (node (lf 110512261177481) (lf 1135014318145765392) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915460010125) (lf 7822320294045380313118) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297862) (lf 846774596010393614) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1648386740300103758) (lf 1098981675520393272) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 13892837519) (lf 1144026468625399884) (lf 13892837519) (lf 13892837519)) (node (lf 1107986675349635222) (lf 1098994317488193556) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 778263) (lf 828752502127525924) (lf 778263) (lf 778263)) (lf 8523833403)) (node (node (lf 1279038238836817932) (lf 15033171996) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551866527) (lf 846753704886501384) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305037) (lf 6789167521225479897124) (lf 15101305037) (lf 15101305037)) (lf 3391773)) (node (node (lf 31338833174565) (lf 756691601501437980) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906181) (lf 6789140486433576091660) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944167) (lf 8560090984400371990570) (lf 7449944167) (lf 7449944167)) (lf 3375445))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 918821190502694940) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668906121) (lf 8707601870102859120652) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257863) (lf 8707691958588081111082) (lf 15638257863) (lf 15638257863))) (node (node (lf 900812294115631238) (lf 10940039198) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1062952877763674276) (lf 7527136365566029725736) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1712209) (lf 1098981672701820942) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 107764488110136) (lf 17114718439) (lf 17114718439))) (node (node (lf 44531361898509) (lf 1144030866671910996) (lf 44531361898509) (lf 44531361898509)) (node (lf 466985) (lf 14966587440) (lf 466985) (lf 466985)) (node (lf 1777875) (lf 1071946882005975076) (lf 1777875) (lf 1777875)) (lf 17114816755)) (node (node (lf 1279072873654419468) (lf 102265185058846) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1581121) (lf 81372987424776) (lf 1581121) (lf 1581121)) (node (lf 1135030266232471756) (lf 9002776810074652622884) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3359007))) (node (node (node (lf 1089541) (lf 3178857) (lf 1089541) (lf 1089541)) (node (lf 101716168335497) (lf 954857684640038940) (lf 101716168335497) (lf 101716168335497)) (node (lf 8634004080183119200394) (lf 855760899175481356) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638012073) (lf 103366038798384) (lf 15638012073) (lf 15638012073))) (node (node (lf 1155085) (lf 15033720928) (lf 1155085) (lf 1155085)) (node (lf 130854635782310) (lf 9298077853035035983936) (lf 130854635782310) (lf 130854635782310)) (node (lf 123709085573321) (lf 7674584206371291693076) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577896691) (lf 15570796648) (lf 16577896691) (lf 16577896691))) (node (node (lf 88520417976457) (lf 138548129792016) (lf 88520417976457) (lf 88520417976457)) (node (lf 103916399583387) (lf 950357388916310052) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510288981) (lf 11409817642) (lf 6510288981) (lf 6510288981)) (lf 139104664395965)) (node (node (lf 123705863954577) (lf 139649252048936) (lf 123705863954577) (lf 123705863954577)) (node (lf 565315) (lf 6567806576947399835656) (lf 565315) (lf 565315)) (node (lf 1013431976714764496) (lf 846777896021721124) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195179))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532266470469812234) (lf 1008916274136809500) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130306155323589) (lf 1098981672567603212) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 134153036005424) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552868493) (lf 123156241842204) (lf 112711552868493) (lf 112711552868493)) (node (lf 16308986035) (lf 9372081009808703979598) (lf 16308986035) (lf 16308986035)) (node (lf 696403) (lf 1062930883168043028) (lf 696403) (lf 696403)) (lf 1135041812513980628)) (node (node (lf 1946329107) (lf 7526983229984559317008) (lf 1946329107) (lf 1946329107)) (node (lf 139101174472877) (lf 134154579509296) (lf 139101174472877) (lf 139101174472877)) (node (lf 104576584825608356753915930) (lf 1098979474886524984) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1148555359906676926)) (node (node (lf 1351717) (lf 138550948364346) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 720654015100207116) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 127554355527716) (lf 1892547) (lf 1892547)) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 3408255) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941055082509) (lf 8264898036627138740254) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028331806735) (lf 87970460073998) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980484269) (lf 1098981675117740082) (lf 16980484269) (lf 16980484269))) (node (node (lf 113809185431691) (lf 918844288233209928) (lf 113809185431691) (lf 113809185431691)) (node (lf 12819308723) (lf 1098994316951322636) (lf 12819308723) (lf 12819308723)) (node (lf 9003002018649834406036) (lf 12617678868) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1693418338862825560)) (node (node (lf 1269787) (lf 9298113855443775946768) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 1062972120357503038) (lf 1581247) (lf 1581247)) (node (lf 6510321749) (lf 13959954512) (lf 6510321749) (lf 6510321749)) (lf 3293453)) (node (node (lf 10847144904496058220550) (lf 139651667968076) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259970569) (lf 738678309214519308) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 127554489745446) (lf 6778560549) (lf 6778560549)) (lf 3457357)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 1134993975837704220) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262138234951729288) (lf 91268860657676) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 936852087995236394) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885787659) (lf 13087637548) (lf 2885787659) (lf 2885787659)) (node (lf 1062952877763625100) (lf 9371810772940340330536) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750412361) (lf 87970862727188) (lf 53331750412361) (lf 53331750412361)) (node (lf 2089199) (lf 9003074058645175894072) (lf 2089199) (lf 2089199))) (node (node (lf 26939175837705) (lf 1144037463741677664) (lf 26939175837705) (lf 26939175837705)) (node (lf 1531963) (lf 14966816928) (lf 1531963) (lf 1531963)) (node (lf 1777815) (lf 103365234393126) (lf 1777815) (lf 1777815)) (lf 16846250171)) (node (node (lf 10551960982613777399830) (lf 113260301500446) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926222979120) (lf 103364831543304) (lf 175926222979120) (lf 175926222979120)) (node (lf 778271) (lf 103365099257892) (lf 778271) (lf 778271)) (lf 3522847))) (node (node (node (lf 4630585349) (lf 3342697) (lf 4630585349) (lf 4630585349)) (node (lf 128105521160357) (lf 954865381221548060) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535388872717) (lf 6789203536828359393292) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742763) (lf 1098976173398310960) (lf 7315742763) (lf 7315742763))) (node (node (lf 42334217707533) (lf 16913031292) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416605737) (lf 9371873836529263165504) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448465) (lf 6567806583544469602324) (lf 14027448465) (lf 14027448465)) (node (lf 9224480056519836713138) (lf 16376103028) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 720655664502898824) (lf 774698303697944592) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 138001528610987) (lf 950363985986175012) (lf 138001528610987) (lf 138001528610987)) (node (lf 794713) (lf 114359947362352) (lf 794713) (lf 794713)) (lf 1139548161054572732)) (node (node (lf 123156108132496) (lf 112161729380396) (lf 123156108132496) (lf 123156108132496)) (node (lf 1613893) (lf 9127198728) (lf 1613893) (lf 1613893)) (node (lf 1013431976446263456) (lf 8781478931584518651940) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3457325))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 1008918473160097820) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323533) (lf 104463000387596) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429788191944845590572) (lf 12751192112) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7527046280383705464964) (lf 139651063988252) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3825623077) (lf 1826899) (lf 3825623077) (lf 3825623077)) (node (lf 1728659) (lf 846774596413046804) (lf 1728659) (lf 1728659)) (lf 1135041812513980628)) (node (node (lf 116558232961156) (lf 7084387473004291375120) (lf 116558232961156) (lf 116558232961156)) (node (lf 138551150198956) (lf 14966734898) (lf 138551150198956) (lf 138551150198956)) (node (lf 2056413) (lf 114361827065936) (lf 2056413) (lf 2056413)) (lf 3187075)) (node (node (lf 88255274378863047984037892) (lf 113262583201856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 78074720927756) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 93469628776486) (lf 1990851) (lf 1990851)) (lf 3506497))) (node (node (node (lf 9740205152082650513412) (lf 13087408144) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11068532857727317475340) (lf 9371783745845017919518) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100949364644900102929465358) (lf 846766899428884494) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307497500845) (lf 127555295051826) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671497359) (lf 1135017065582231587) (lf 10671497359) (lf 10671497359)) (node (lf 12819308711) (lf 9396019212) (lf 12819308711) (lf 12819308711)) (node (lf 729159) (lf 114359142055956) (lf 729159) (lf 729159)) (lf 1693417238545760312)) (node (node (lf 3959644171) (lf 11543085084) (lf 3959644171) (lf 3959644171)) (node (lf 17114341567) (lf 16376291444) (lf 17114341567) (lf 17114341567)) (node (lf 6241820749) (lf 16375873652) (lf 6241820749) (lf 6241820749)) (lf 3293455)) (node (node (lf 11342766215) (lf 139651802185806) (lf 11342766215) (lf 11342766215)) (node (lf 99135754527527676485877768) (lf 882793497290637324) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 103365501911082) (lf 15638241445) (lf 15638241445)) (lf 3408207)))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 918826688060915740) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302231115) (lf 846770197829599244) (lf 5302231115) (lf 5302231115)) (node (lf 7047028777) (lf 9002866885365735079978) (lf 7047028777) (lf 7047028777))) (node (node (lf 10403029131) (lf 13087752250) (lf 10403029131) (lf 10403029131)) (node (lf 12819193999) (lf 9371873825534146887724) (lf 12819193999) (lf 12819193999)) (node (lf 44535388905489) (lf 1098966279941685268) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040960209) (lf 936856487249707076) (lf 16040960209) (lf 16040960209))) (node (node (lf 10035389073414974177288) (lf 92368640737296) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11585104749883086422042) (lf 129756533358700) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1827015) (lf 801734202898137130) (lf 1827015) (lf 1827015)) (lf 1711436586065756252)) (node (node (lf 105014166282395) (lf 139648580960286) (lf 105014166282395) (lf 105014166282395)) (node (lf 106115557171361) (lf 6125057697579801018376) (lf 106115557171361) (lf 106115557171361)) (node (lf 1826975) (lf 1098968476816900132) (lf 1826975) (lf 1826975)) (lf 3309861))) (node (node (node (lf 2483200005) (lf 3309933) (lf 2483200005) (lf 2483200005)) (node (lf 1044936279962468516) (lf 918839882200645660) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100344237589254090412032012) (lf 7010591487311040937996) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 1044936275599491120) (lf 16846266603) (lf 16846266603))) (node (node (lf 81000834017446539126980612) (lf 17047249022) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215908654132547092496) (lf 8265096218100487585864) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101206733) (lf 8707628896098669903892) (lf 15101206733) (lf 15101206733)) (node (lf 958579) (lf 9002947964452679057476) (lf 958579) (lf 958579))) (node (node (lf 936836693155217544) (lf 918813493921284112) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9224227824150620029098) (lf 14966620196) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272265) (lf 134151156957232) (lf 15101272265) (lf 15101272265)) (lf 2089087)) (node (node (lf 123158188531856) (lf 138550008840236) (lf 123158188531856) (lf 123158188531856)) (node (lf 97926681115941660810297348) (lf 882808890184990728) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 1044938478649671716) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309873))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 8633913990596238000266) (lf 1135020364117164060) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854109071898132676) (lf 9002947933666353479692) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726093) (lf 1099008059235991600) (lf 15906726093) (lf 15906726093))) (node (node (lf 1171471) (lf 918841537642201128) (lf 1171471) (lf 1171471)) (node (lf 7852154917) (lf 1004403881100640264) (lf 7852154917) (lf 7852154917)) (node (lf 102762974726248130400632852) (lf 97866467393556) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 974951)) (node (node (lf 1237015) (lf 7527136352371890192400) (lf 1237015) (lf 1237015)) (node (lf 69823350956091) (lf 14966784056) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728715) (lf 1540256) (lf 1728715) (lf 1728715)) (lf 3178761)) (node (node (lf 774711505958748292) (lf 139650862661696) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15503794375) (lf 6567707499954620760076) (lf 15503794375) (lf 15503794375)) (node (lf 7315726437) (lf 11140464678) (lf 7315726437) (lf 7315726437)) (lf 3195205))) (node (node (node (lf 110510650499207) (lf 900827137522073616) (lf 110510650499207) (lf 110510650499207)) (node (lf 103915460059277) (lf 8265006123018195828766) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300559) (lf 103363622862862) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438291535) (lf 134152364916786) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 113810124955787) (lf 927853686511222860) (lf 113810124955787) (lf 113810124955787)) (node (lf 855785096216887446) (lf 116008409235476) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 974931) (lf 134150351650836) (lf 974931) (lf 974931)) (lf 8389615723)) (node (node (lf 12550627475) (lf 13690830876) (lf 12550627475) (lf 12550627475)) (node (lf 17114325179) (lf 6051162634893771505672) (lf 17114325179) (lf 17114325179)) (node (lf 6241755165) (lf 91270471270436) (lf 6241755165) (lf 6241755165)) (lf 3490065)) (node (node (lf 15503515783) (lf 138553498501216) (lf 15503515783) (lf 15503515783)) (node (lf 128106595147913) (lf 6272631652368769122316) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 6789203553321033809962) (lf 16443547845) (lf 16443547845)) (lf 3211601)))) (node (node (node (node (lf 1597579) (lf 3162467) (lf 1597579) (lf 1597579)) (node (lf 57728185999369) (lf 837764092583575580) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772262603) (lf 93467883945996) (lf 15772262603) (lf 15772262603)) (node (lf 128108608430249) (lf 9003074050948594499626) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624270987) (lf 13691805772) (lf 13624270987) (lf 13624270987)) (node (lf 16040583335) (lf 7600959383852160712768) (lf 16040583335) (lf 16040583335)) (node (lf 12396644407632368042000) (lf 6789140490831622602772) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 130857723298000) (lf 1044949475376562256) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 114908697059469) (lf 109960827043856) (lf 114908697059469) (lf 114908697059469)) (node (lf 138001528627387) (lf 1310803) (lf 138001528627387) (lf 138001528627387)) (node (lf 1630359) (lf 936842191719497770) (lf 1630359) (lf 1630359)) (lf 139105067245757)) (node (node (lf 8191210140627843104910) (lf 112161460944936) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115624304800) (lf 90169080578056) (lf 106115624304800) (lf 106115624304800)) (node (lf 1585320401457348688) (lf 7010564478907416199204) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3227943))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 1400875) (lf 1135012667535654940) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 882808890453426188) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943819) (lf 107764756545584) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743115) (lf 112161125400604) (lf 95117487743115) (lf 95117487743115)) (node (lf 1369129474381381648) (lf 9371900864724097204300) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 123709085524113) (lf 828743699055116308) (lf 123709085524113) (lf 123709085524113)) (node (lf 958549) (lf 134154378182736) (lf 958549) (lf 958549))) (node (node (lf 12013707411) (lf 1143993478645252112) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 116010825220144) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761883) (lf 1098976176351641650) (lf 761883) (lf 761883)) (lf 14093884496544365527102)) (node (node (lf 1351843) (lf 112162668904506) (lf 1351843) (lf 1351843)) (node (lf 112713432342661) (lf 107761266884616) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 8707718976887310499876) (lf 1876163) (lf 1876163)) (lf 3391803))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 59926672416811) (lf 1135030259721961500) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854107422429315212) (lf 129751768203276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484325) (lf 8707691962986127622194) (lf 16980484325) (lf 16980484325))) (node (node (lf 9961593089371192508422) (lf 918841539252813888) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 7852204053) (lf 116011094343692) (lf 7852204053) (lf 7852204053)) (node (lf 134705007206549) (lf 101165002326036) (lf 134705007206549) (lf 134705007206549)) (lf 17114783975)) (node (node (lf 1237139) (lf 9298059812248247402512) (lf 1237139) (lf 1237139)) (node (lf 12953575611) (lf 1540179) (lf 12953575611) (lf 12953575611)) (node (lf 1663131) (lf 1098986071956291652) (lf 1663131) (lf 1663131)) (lf 3326217)) (node (node (lf 1026915284114751620) (lf 139651399532616) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486430125394151096454) (lf 7231790286609372577804) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 936852087726800934) (lf 7315693637) (lf 7315693637)) (lf 3424585))) (node (node (node (lf 756683911430455428) (lf 1143993478645309456) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130304812884133) (lf 7822347315643144585246) (lf 130304812884133) (lf 130304812884133)) (node (lf 8191291231262545068174) (lf 9002839848374808018958) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1648386740300070990) (lf 12617973816) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 7600770206283894702214) (lf 1008922877850550356) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1107989974287171734) (lf 14161182740) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 974919) (lf 103365100175396) (lf 974919) (lf 974919)) (lf 17114833147)) (node (node (lf 10478164980977407000588) (lf 16912449564) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564831) (lf 76974940848136) (lf 1564831) (lf 1564831)) (node (lf 16980386013) (lf 846770199440212004) (lf 16980386013) (lf 16980386013)) (lf 3440925)) (node (node (lf 22542605918217) (lf 774706000279355420) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 846766899294666764) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 8707664936990316838954) (lf 7047274535) (lf 7047274535)) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p31989 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40c634785950dc21d22817c68f0e9540b60a28180a057199422f4fe182963eca2a4c5510a923f82814c5912021409e3ff8844a04b0c14811c6bf0dd5408636a8fba9f631624297856b1f611efe42c87bea03f00f406748099fb2210a282c8651012141280ec6db0dbe175280dc591097a14dc2d347d18fa61f423f9c83f0fe5406633284bb08b93b3676685430305405e37f8744a02b1aec37550138a5e15b42ce5011898616b2807c57f0b55402e780900aa01b13342b1500b86e60ce419d82c71fa10e761b3839ca01312bc24150078afa12dc2d350038686400a7dac5ef03b13e960c08fa51f6940162cb83631da13fb607781b68f0f1f243e7886510361e1c40c8fed031d3dfe2648f7e8f1f1f4c3c750038e0a1cba7d5cfab031d3ea67d48862a003165c1bc8ed09fff16541b8819d0ac21d127f2cfe50f0d1c1e38487070ba93ff6022814d0036034a1bec5950e160df43a544e7899216042734ffb8992139a271c3bb09c53fe605381829fef060c053812e9feb13242714ff390362062044c16b0301021e043800901113fc62ca83850e893fbe2ca868f070a1d227f6c4f30b393fae34787429f67131c7d94fe98df21c5a7f3c6810d0e17527efc58d1fbd3f9643288129f6b16347da4fe38b2e0da47f0c16303393f7e2ce881310ca3ed63c388631f693ede2bc8fb69fbb0e2c40c881b0f9d3f6e4098fd990ca218a7ebc7051fab161433287309fa70dd47e7c5971f9d3f4612a85d49f9f058c7684fb786b23eda7e6c1f506013f2e39e886310ca1f241c54fc986b2163c2b58fa71f76215c2788859102a16727e3c3d508213f1642c88569f87163c1aa816d031d3f0642d880109ad3efe40a8ece900321244004fbd898e149c26b8efb1d9d3eee2c686f31f4e1cf47dcc85710b2219a7dbc58d0de63e9c42b88590f12219c7dac18f0a061cf27d9c4d7100221243bf81809f631c5c2ce8ef39de6215a3c6c81b0f193ebe42c877c9f5b1bac426c819103621327d5c38b0f0e3ea643287c89f4f1bcc38b4fa590ca1dea78ac5911e293e8e0b9819c839f00ec0e74fa18b020eec272479b80da1e6c42887568c17183430585229f3f1c2c7cec6e10e893e6e2e485cd02820b327ccc04501a53e5e04c80ca9f2b092c1a847a78f4e214c3d982bc9f2717dc27086d095cb17b457286289f231ecc15d4f8f8386026413b82569efb0a0c7be4f8d8c76026413d825690730adc41c87929f171c942f8867281ab02842b140d181a2002c06a4f89827e05327c1c1c51f053e1e2fb86c89f0b18cc7c04f098a1614347844f83827e3ca27c0c09304893dfe2bd84e69efb01140698f5306a11f6e40887da9ef7111422a85629ef31c941a84f77827e3dd6022814c9ee718142ea4f71874e134c1db4f6f8f2620e415c4f6d811a04140594f6b8cb2175277ec04d1df920ae420882a9ed305e40bb80249ecf0d8419a476390a61d8a7b2c5ef03bd3d8e3d4875103c91d363a6800683c706ec30081e29ec31ec415c4f5f820a0ada7aec1e904753d6e3cd88510f620ada7acc6430ac53d5e42088349eab011c0efc1bf03bd3d4e39487211d953d4679f82be87a30ea422983d09e9f0e9c2f184d307713b260df8ec88e6b18b42fe864f0b6e20c4428881e8e5b1cb42a787349e9b0ea41e84f4b8c9e0ae47a4c8391065075e0df804704fa075a3a7c62f037a1d3a78ec7631073214c3d9474f811e10cc3a747a5837e3c723a7c65110621d3c3d282448eab1d5441c4f4790a21e6a123c08f08663c641234f45837e013c2fd81dc8f3f20c432847518ea21e7a412cf450c5e1eb42db875510493d1631782429e8718dc31c85629e830ae479fc79b10a21ec20fbc5d5004a07dc2ea80250dc6059417f4f3d8d561b2279dc08f04ba090279cc8530f4d3cde79787609e6b0ea402785fb07993cce1d4804f0bf60f3a798c1bb03c53cbe42887a488c3143c17f445b88c2153422d476790221d9a796c7651e5721043ec4f298d560b32793c1bf03ad3c960df804f0bf6076a791c8350f2b21043ca4f218c8a028c12b4f1f827e1aac19082cc9e3b17e435582cd001a077a78dc29b0d4520863a888210b6d3c663288f178f4a21444184f158af614cc2d441e5837a01640f24f1390ca1e1a788c5f30e553c3e35586cc882701542094f0d8146158a785c6ab0bd61b1a784c5910b4a1d0c2ae847c9097212c3f0c83f0fc13c1e2c88537097e16a2782c591099214cc2914b9d840e07ec5ce4f038b22128420e847e95cb0ff41f8852295c72b8c57285229e031c3c38685d49da73b4c0d18eff82e60092209c5ff03cd1036209850b08193bf61d484e10bee0f4231ec63f0c7a158a77dc8150fff21643ff417f82fe3be640088490efd3bde2b6817f0b363bd63be8ef390b22052778c417086d13f628184fd0e793bbe12582aa9ddb1c14125834506753bae2c884a71dd30f542414ee787aa1644253847e9dcb1c2c3a34ee38b2212c42be85a69dc31c143994edf883a115a76ec58f02da1bf40c8886b8e7a1e3440d886a9db71b8c2ea4ed982d60c4a76bc6450ac50cde19380a104ad0cd619b856106693b562fe86330cf53b4e0ae8171034519ae182838a8cb7196c33585d49da305d40ce4ecf8b12149c2b3859c9d9b15a424c84369d97025c04d85629d93012c0ef4ec78372073a762c0450199) (ReplayFast.packedGroup 6 0x50a407c37f21d5001e003880e9dbb14cc76e50f18bda0f32877c8150ffe41ca876c5791fd143ae0f482aca1d3026406950e78c82095a872c04f21c717ec0ef50e18dfe1d0a86fd0c70e85437620b846aa1b710d42a08718a11701341e6501381de4162804c1e905ed3f8621f85629f7b17b41e44f818f2e1d9c05e4f3b807e010c2724ef782ca01842914edd8af6169a769c04b09d12e760af802490cb058c4294859886a11ac3f687e2904b06f441242478bbe091a3c3c5731fc116262c4878690a7165c76948518b123bda424c16d2115211e2b38fbc8e9f09943a7484186b63b7241fc5932011073e2f381ce907b1624809483b83763e02419c3970619206e1028b9c8827082c20947d3837a3cea0c8c58f032107860dd81e08b4316242d04245837a0912120c1bd0481090e0de8242849306f412443b5874e0ed21dbc3a7076d0ee61d383b888db162c23644d7898e135a26ac4c709a9167e2c4859e8e7b163439e418d8b1e063239fc58d0e7d1cee2c6873a88e7162c23944718b1611c2235c58b08d511be2c5846e8f771f4c3dd45479036151a3bbc81b0eed1e0e40d87828eb721043ad47d790a61f5a3c9c8530f2520be42988328fcf20fc3f347af907e1eba411c849108d203642c880c8fcb21643f2480b90ca202a3dec8650f791f1e3e3883c90231f1c41747fb8f8e1fea3eec7c70fb91fe640887f88edf20443b7475d90221d722dbc8510b6d1d36428874c903f214441d476b90a21daa2dbc81f0b6d203e41185b68a8f203c2a3480b9016151a406c80d0a8d418e36a86fd02da418a86cc5ff03cf06ec0f3418f8b1e063a2cdc5890b35435e00d82cc89c714d42c084e28e8316343a050a1895242827d1c5971f4543560d59028a01f16548074f4f80723d3a7c2c1bd1f093c3e2fc8f0e9e5307147944ee58b2a3b920eec1bf03b90f261d483c8879f0ea41e746af899a1aba19bc1c3066d050e267814283b306fc0ec41db837e076a2d6c5910b5916ae2c885aa8b5316442d445a78b22169a275c4c909d5139626484e489d313242744427875a109a1e5c3a907950f361d483cc88ff164c23f45af8b2216ba1efc3ab07bd095e0e182568903164c240447d8b2611f2241c593090512162c984848e9716543a547438b2a1d0a3a3c5950e8d0b360e282cc8343165c0d0419b8b2e066a768c5971da106762cb819c833f165c0cf47458b2a1d123a4c5950e913d5e29b8f56a0b30dd482c504186d641027c6c1c31f193c860e18f209dc714dc77150d382c60dfc0d1c597034543461eb8522a19f107422e50cd90121baa865c03d00fd4326096808690af15ac37986d510ad431e36286c31fcd431632a901ca1870b7c1708da6a1830fdc29150bf86ea058c17d50bd8c92116a074c6c101d13d5e2c8857d096216a23ecc6511eae1f6285dc579011142ce36090b2a173217c3f4c81b0fd103a6263857901d142de402885ea00f164480350b582d206027e0c6f30af21c5a074c71702963f02071c0e301d200921bec68f06f942ce2bc8fe08b3b16242ce48578a5e215a858c6f91f6142be20e857d0942115a856c6d50de615e435d88578dd6211442c88570e2d42ae42286e6a15306c469c48199032206c3e78309071d3ed60df8fb4a14b1c0c38085d48fbf21243ef50a38cbe428a3c2c7d30f0940de4d590371332414485250a78afe4042852c3091352218c4dc50a38caa1752850c6911dd1427e2bf901aa13b184435150358612218e2c686fd2069210e376884310ca1634431873ca137164480750998ada1bf40b5835b1fbf3f7c27984f110d540462c881a720213fae2ca86e11fd5422e29786fd06b63f7a1c2c597070941ee37f8f9d8b2e0e0c7ce4385870a0672774c59701fa3ba281bd08b0b2241ec81b89b8a0f726644d5830920f5425e2c885ab0b4e425626181aca0f741ec4d5830d06b20dcc74250939f5e1f2a3a9c14b0301001e00388110ea542461ac838aa11f130409a508ba0f626ac0c481b1211542361ac9044a1172664844c309210f0c346a45085902a1df642c877d0305420e18386eca0db211c424906ca0f741ec8418984900b206c40247798fa61de23f6c8650fd9420e4d58999061215fc7e981a7061a24644cc901b010e2ed4840c06b135941fe765907d807a032a83dd06b130941e62ca8f9ca0ef151429e8180a0eb0b640c0504786ea411a839c4c70a56052c35f857309ad138e26484e29f4313247d043ef8c2e14c403583d309220fba822c589208941c62c286650e5541be2c2872aa0db1f341c7506b86ea058c823c1750b2e411c7684fab8b1e3eaa834cfa70dd60be617c8856a0cf1b847f750658b2240da831c35b10d716344355027a04e1baa7e5c58d1f9541861ac8e94a0bf0a5417b505d86d640ca82dc6f320ad41662cb816302ea068a82bc6bb1f61415628f851d05f540be2ca902ea0a710742b1502f86ee40ba828c6e1209f165437f8feaa09b165481b504b8d861752824c52f1d9e1afc7d650479fda068a822d0131032206c3e7866a9f67052c2b986bf1f653e7e1af85911f3d0be642c884485ef0bdc29082f8a0871e0c40d885e90d721ac0c750418dc2405e2ca9016a07f1be481ec6bb0e2d40ee2a78551067140e626386b909ad40de1bb8f9ea06b1b541ab8fca9f533ea41c650338b2a3e7a817c70b205d)) (q (ReplayFast.packedGroup 6 0x139293ccffb1fea04fc93bc04d029949d62a78551067549ce1258286a4e313043138410a4df1bcc404c6eb10121cea936d0a5230d49ae2128024a4d3120c240851f0abe068a7d0c5351f41499e31c8426a4cb14d42085263808a012427250df80ea03ac09740e3a49a038a862c6ff218a437a7acc5e904713bfe12b8f211eb1038e0718161a49a06840cf81611dfd498603c80750049483e023920ea4bf043c62c525d80fa04d2923c61910221e627ffc1a51ffd444e9239112a4b7157422b525982ea067a92bc3dd01da11fa92ac2691b01494e35f8d6ea44701f49115251872a355a927c3971cd149360b8815d0339492e8d583b4828705c40a1524986c6067a923c6670d494916125828aa487186403692418eba20b291fc4c122253eb63588faca47b00f406651318a5644c291dc6670e613ece2958fb2a47302b44f3523784960cd287fc16121fd48d6077819ea45f15f491752338a5614c44ec515186c20e7a7ffc36d01de06821b8c3710b5614342878ffe86e315442a7837122a20dc43a251ff8afa47fa918c537097e16ba901c341240548be25c85aca45b02b42bb8182a04f409c26a51038ade0ec4881522b8d7642c2384c25705361c243a5521ba43630ac1308df2a4533afc73682d71b89489e3ca8764a44b193438c52238c4e130420652218a1e16aa42bc6bb10ad487e333828ea43b4874910921f1bdd488612d8267182d487e1308c24a43b363c6bf825d17fd486e12d82671839486602592178bf2077a200c52f0801181e29e859c880314ac4f843f388020fcc29146058c0e181429152158bf21b328eec5eb23b9484e0de825b039d48467578e6905ae36f2907c5f50502077a85bd0b71f4d483635d90cd8de6433439e484d8dd621342cd520b81b247d2904c3b12331481e0498240a40b12b42d6520386c24806125833aa3ff12dc2d651fd8a6e16aa8fdc6bf0d7627ca8fccf390f6547de0b58579030547d65e38b81021e319a8f6c3d5095210428ebc56d235f14bc8c450b58ada42d28c5c56d23ae20f221ec43d136544d60568c3ca20b1d543284f178ca23c5c1224fb982d6060a21ec96f135610f40d4898502d2462c4db909f135a14a47d94c57a13e15fc25b8665226a3f52428c6f306b643b47dc873c887b25bc4d591af23da10f41a191f1135110f621e86b1235e26d42b9814b220910f68d789b50ae61cb43248665135e3b3c40a87e523ea069448c80d1093202b421e84390762150c20b89ad18ae21428fac573136a3b3c40a8faf130a052c85a51f3909226a262bc9b109a612a462b51f182d63eca0aac5850cca115a0a8c155001a0542171c4d7100e1eec17151ef86be47228f6d1af12de47b48ec89b6a3db26d44db89b90d7242c482689a8a3d715cc8eb8ecea3d31ae438b51e7a1de3b3a8f2c4bb0261478e405877aa3c3011c06551df813a00928eec5e90e59476e07e8484a3b31bcc07451d7902a3ebc85a51d5895a474e34886a2a3a30dac81851cf8a9a169a8e6c4870d49472e1d68562a3930c2c1cd47498d1e1d228e3c6a90d560ce28e2c3610735470e346847ca38307cc01251bf8e0e1d0a8dec6d50dd546ee0f482368c4b187c31285d4a37317c431a85d4a36f3cb41da516381b2458c23751b584aa0cea8d9c367073546c61078e3ca35f26cc29389b4a35b0c2c4cc51ab8fba1e628d4ce5109a6332a8d3c5f30799469625b8f14a34705a40c751a187be148a8cfc6cb1d5d46760a58ce6a337036488c510389aa440c21e51998ade3bc488184d48fc7202c3f151978afa12dc2d451958ef63c4c3f69193a2ca06328c8c4b71db93c0e1ee80fb1e05463e3be87ee80c7018c1ef518d8b8a1b228c5c1690a5642ca8c4cef50b39461e35486c8a30b0254065518390461baa8c0d07720ad1c2e385874aa2ff0f5423e50fb9f5e3f1487d50c58cbe43128bec417101545ee332917989761a921e5c049079545de2af845ca2eb03640c850dd87a64372882d10509ad45ce1e785f308b945c60d18edf81ea03e4012479f89463b7a2dbc5b70f3d45be348883ea2db3f942cd516b8c92117a8b4c2c70d5d459e2fd8f4ca2cb140423651638a8606328b0c5330af616aa8afc537097a16ba8aec0d91081456e81384d6a2b301241e65157883a4556348847ca2a7025406751518a4206728a7c16306fe06728a6c4bd036d452e0f886e30c1d45260218080a28f035c0d151458872450e3f387809fe31bfc7f8514180b6020289fc081227b00540a6513b8e161d1289cc5030dd544de021803d08b544d62ae845d08ae01241e75133808a032a898d0730d7e409a32dc65b083e115a897c5410e7544b62ea868388461a0c23e512b90ce3f1487651298bfa18b42eb86190ca220bc41451278c221a7a892c6f30daa1cea891c01b029944860098080a23f1bf488ec6d50e7911ee31e847b084d446e1d8910ca2330f4c236511780860f2a88ac41f0ac5444e03e8627026e04d42068049173b0254069416582ca2e72888c0f30901443e3488480a21b159c35c8ecf1df73bec26a510b8e42158a884c56d0b3a05a44098f130319441e7ed859ca20b1ffc40a859ca2071f9c4015101902a166a87fc15d004943f636a86f30e7943ee83b8716a1f317dc1e650f78afe16b2368c41d08f91b2e36885bd0d9543d641c8ec6a1e7176c763414382ba) (ReplayFast.packedGroup 6 0x408e2959022918712f42d446ef898e1ba62b7880c80e7230c462802480e301c4000807289e31ba427886eea6bb1a448bf52598d763eea813c5310ade0ec435f9026a4430de492c419f833e06842a89220a6b71b541ac8fbaa6a7058c1bf81a0a5f7142c2d4525d89824972791c26d1e454ba610392e8a4df1b549374709813a1c2288dc52d22354af612e92dea4d70b7c97d510d8a4e44327dbc1691f6d2e862be92bc870b02645d041cf82c60e120dcc1b9039d3c7e0e28f1e9fbf14cc7ef437183520dc28f5c6fd06ae44727f3c52b01d11e360a591ea8e0f0c4c3e087bf0f1a219c9a946df890612041ee926a8db71b7c36d87071fce1d1a859c48f07a611aa23dc563013e11ea834c6d520d1216620b885881d342cc2a280e8a6b305d42cb87050b0a158a9abc41725b9241635f86bb12094d560e492ae8e27219c7e28712a20714cc2bd8ff499bb02c443c4bad90e2231446088bd015e440a5d1cc9d19ba0b3c6544b978ac21cc240dcb97175a206c6ba820f17454d4e0b6935186b61cf40c7c503031d4d3e008801f0196034c9a6c4bb02a90cb61968562a697096c1318e38a6930d9c1cf53478e0a1cc29a2c7050ac545d61ad917491ef128c0aa48e991ee122c24a88e891ef23dc24788e682ab0ea41d68154a0570ea41d6858520554d0e6118c3904be30525d6cb97175a36540ff8dd4884b237c1d888e081cf039c212847ea68319d47f2c6110d393f7e2bd84e48e3707a41b982fe8e2b1c5429e871a968b05a47ef4b398b3e3f940c84b2d968a2cb459c43d1809217cc1e8533f8d161a142ea533d83d20bf211dc29f04754b9e32385d48827016497341bb8376104a99bc12901954b060e182570b960092596c25b16592d4e00780d29633011c9604b0596062c1c12d8b0495c717bc02381da95af2c0c58c8269160d146e59885170a32146c2848ad715c52d065a0826b16a54c9699287a895a72d145699336a67718cc121533793322b86570933716594ce6108826713314cde1338b44967b1d6c3d44af196962bc412e8b3ca5eb17bc1188b678082076a592c75d0f2d2b5e1368b6695ab097497a4ad195ae2b44592821315a92b4610c820d15a12b5e5a08b29041e2b5a99ac40501054cce155812101fd4cc602f805b0551470612691c08e9f177c3a74b238c5e0912569cad303f608145684ad395a6083c591532f8c5a1942996c05300d94cae0f48234a6531d9c059532785721ed4992c7511e614c8e02a930ca643024c122531f87d2186298ec7911e8e3cc298dc63304894c662fe8618a62f0404066531580b24c32989c05903c14c4602c81e6a61f1e447a381e0a61b18040f3530b81264bba15bc633056d4c2602c90d8a60f14bc2d05085a10a167a7b0cf2f1ec14c165468a8909162a1a981c06d0eb61ed2980c1e725ff186497ec8110f454bb604982b7a5da0ada97dc2db1b7548d691a807ea5f300d41da8f2d01694bde0168ec69e4717849798f230ca1491e2fe9246a5eb023c97752478bb6491c979c0331d8d4bc61fd8f34a5df18cc15d92eda3f20912974c05925d14bae15d8f1d016d4ba62ff92e785763cfc0f352e58b6216d432852e380da4b863ee875ea5bf023c122523586da48d296ec3d3091e11b291ac1a524694b6e07e9058a5b300f408d9298a5af326468482db1a914b5634483db08f94b4e2c0841d09461984968c3c508ad440e2949102a50b14b494252cf8a5a168239ac5d70e694b364e584e313993f762b68fdd0b394b2e6128d8f04da3912964c0430bda0ffc1e64ba184e6011c06948098daa20225ccc5f30bee1cb25cbcb990422081c10e8b9697332e6410b8201174139869648e48973339845cc52c99b7a099c6244db79b6e310c1338e42a58f0f841da52c5807e02126bfd2c51afe305c1318bfe9aff09946bf52c5988a36e41308e10a587007c00880d2a58317d40ed4bdf806e00ec0198bdea57f0c4470a52bd8942169a95dc5f903b10b9635f82e49aff09b46bf52b9808e3c9a95bc6411f1d45b68b6818c9b3736a4741920f186d30be12d825f04ba366c72f920f185d4ad67659132a56738c471e82d305a20b3c72d8ccb24323662788c5830d8a3c447fa510182d61e1a6e4d0850b351eee7d7910085cb41cc0a588070f760b926c3cd871b92097c6cb4c0b981637241358d96a5630b5c67b52af9b3230341358dcaa55b0c446934eb5859e342270cce0b059e3622627ce191c9e096c12f825d1b823ad49078c4e9cc3082c6b84da39c6236941348e7299ab33546d18e2d04b636826d1c25f04c6362a6bdc01b02a533566ff8deb04d235ea666cecb24c6032a64ecccd19aa368c16f8c9c99ab0b7416d8cd4999b398466682e11b354aae7318e770dca39ba954c5f503b1061e2bb80b1030905f60be853f030d4a9e35d89c6a54b1024119840aa54714bc2ce52a18b06197c362872aa53f11bc29d859a9fdf14347f751ed8c4e47b294ec5690b354a6e0249299812a0332766c8150fca3ebc2b68ecca52f1a9494ac4c525271a9423c869ca5230344624528f809613aa863c04b009e13922e0c5c1001e17440a686c91ff5431686390c50d414a3639890c50e5d4a2e25986650d494a262b68182a50f187434586a2a50b15ac2cd52838d564a062f886c8a4ef3fd493b8ffaa4ff1604275527d82ea06ba93dc6c90bee))) (q (q (ReplayFast.packedGroup 6 0x461c1e2890a94b750e47d8490b8be2115a478c56b0b3923363e38798909b14bc4264881910202a48ff89e4910314fc1a990308a7f1aec182838b0f9a208c37d93850a7e3eaa37dc4f322711bde4788faa8daf1a4ca01442b8aea202c21587188c9713947c38ffa81530e1c054834b1aad13662ba90da81b7410c0c140a9a09a1bec2ba86bb26b60c1418780db0312242c297859d1f62204c40a8817103a151437b86f51ade3c4c7e288230fa21c549c784f10dd60e3c324864b0c22140c36b818d0152136444088cd104b20941258d26910329a443fc6910d391366308810125d2344c26c84dd89821a9226cca4903d2185c50e40a981ae14bc2ce88151f5e10a48c581830292051c05380ad015210c42198d671ac2136426e85f727b62e54097805310fe2204003490b8df641342ba86bb26b6036c8b089f8921334e45ca820f1a11240e06c8417232a060a480c24b051123c63e688c389e6504237dc6fb118641141ac904d13f5230e37d85690a5e1674182881d0fa241348488a628df7036c480897f20ca15dc0b4857b0a663c541f988c3095a1bec29888ef06b225a456380ad231e466a477c1690a660c143358fab0f961f342818faf10461baca0081808df70c1447888ef0df62af2480c30514be2424485904d159a1bee0ac84f32811036e37d80db0d960e1c1a586bb1aa91bee06d86fb15360c141aa816d070e0d2c52d8577286650846a58d430f960b9c7d790751a791bee06d86cb070e0d2c37d86b91aa91bee06d852b0d7e507c3c38a3281b750dc92980db0ad214bc2ce881d0fa2240c4808a5b02b219ac565835320651af61b98d5a81b71b2ca1a925301b62b2455c89031202296c2988ac302b315dc0b483050daa0d648c194090cd63f2c35b86bd02b2056c3e487cb0f9a1bec7ec8faf10461d040c081830dda17f40a480a9000d1e1e29586bf0f0d3bae36a83590de63f2a06dd43724a62b2452d857701b62b0e8328aca81b705a4182890112061b541ac918326fe0e2c7e586b70d7a05640ad87c90f961bec7ec8eeb152e3ebc3a08ac3030219dc06d8149000d494e36592528f0f05a43c354398de21d12a1bc6cb286b1aec6b75433953650c61aa866aa85f0ec4a17540f882e503aa17c52b0ade1352427c84f0fa20e2aa16c37321d5434637190d0a85709cc9d85429a03a40baa13c6e10e170ddc38543c98be60f228c1c3590daa4dfc1c584f323061f32a12c5752449508e35d86bf15915086182816d06aa507c2798faaa83f0d540b683050cd63eaca0887cca83b1b548ae541b895a3b729f2c6d502da0d6c37e93e5223a219c43487bf10461b9c1698312a8330c14431541783d208e2775c6d51fb22a5c7758740a82b14dc25385a68c8b19142134ef1891a3bc2a09cf010ac5504641191388e271ae4389443ba17210eaa07c48d08d94ffe9ff843aa337125c20b919a9eff14cc7bf540d9f8a1c52a05c53324c643e2a04c6d526fd501e3b18758a80b1b841c08748a7074e0c4224eeb81ae19d47754f098d1a12b49028f090b4d4df60f4937ca8071b843a15401828a1ac47bf53ff875e4ff63589102a7f70ebc21a53f984b636f21f9c4c31e290f760dd80550f35019e033802481db0fcc314406782ca07bc03a80ed07ba019a9fbc6630bf20a229fac047275d46362dc918ca7e7369c72e82d519b14fc62df85cf0d91456e295915aa7df12a407f53ed85fe0bdc36e82cca7d72cdc58082d5169d01ae4d0806b12454fa618583a2a2cf013c8b353e78762270a5cccb9907914f9636a86fd06b6210a9f1c04b03b94f8602593b2a7bf04fc16653dda4323cd488150f98a663dfc87c8fdea7b70fec79d83cca7b33c842b153d78c76095a9eac1bf03860a120fbc1c5058a07da9e9cfd922394f460f482a705ee08fc1618316a1e30fe487853cf827e0ce281cc52b20714f3617482a4a797088415353c98bea07729e3c50d0a1e0bea9e2c5bb0b921b2283cc05b00fd1c4e379871286d70dac83c53c3860e268a9e0c1e9277f0bdc17f815f05991c4e38990fca77b14242b153bb83d20a929dcc6ab27254ede2f885f309d52ade2958531156d4ed6245929ca76717d40ef53b18132033a9d7c5f903b9483636a920ca75b17c436353ab86ce3a52888c4af0d2244429d4c24b054d4e9e74983971add4e961859008a747027415653a18bf63d529cfc4950932247a9cec48b1de13eb636a8faca73707a4153539984b6342236dc6db0e9111862868460a3830d6c88f513b855a4704155436586ca44ea9cbc64d015e10e29aec4a926b9039e1ea80e6a72b03cc1564efb892a0ec477d859aa72717e43645391866a0ba4153538f8c9a1c529c6c1f50ba94e2e8c386c9058e0ce27aec30b1eb94e26286850f0e354e1e17c84f0a70b0e2c7d587cb0a8a4e0e7e2903ca7030acc1c7537f86b23eac2a28fca952f3c4c7ec81910a8a4472534ca69152e03644a6537d8d1e0e04156537b84ae16ec0ef53798756132c2915377a6e6122c5225375817e030c01253738912125452a53719b6638f4746933918794dbe7438e91086630f26c3cd8726de09a412d8e1ea6df395c1318df2a6db16ec2e18628a6d74aa40ec85f90e554da65f08bd104d22f529b3c1c503820bf29b2c513099a0b3417e53639c7e391c2698cc0a6c33a4c66f84d31d0d4d7e02d803d0105) (ReplayFast.packedGroup 6 0x274c4e5853500fa488c26091ed075e04dc4e780a727390eee00388a513a60ddc1dd89d10a5e22942bb90ef0b390eee4ce89d313ae1b5429785770b3a205c41183bb1396185c28186ec8777160c4e989d70daa14bc2bb859d102e208c40a8faf02d214d418685030dd61ac483a92791a7505de2c284b500fa138c1dd86c3081a187c32d862480cf132425d8593083a1e7c22e8563078e03040bb806691533fec27585351e69229600389728d7b035c87546318f7e0c5230ac6ff20e1184e2f98f4c8a070c1c4ce437b8b7a0b320adcd0903f6344a0a3c13f0123012c0a9400786ee0fcc182800680d319d4a164007a24e1af4824837b0a620ddc0038069114a22a44fc866b02b21f243e689e31fb2208c25d8665221901a61ac89f8800f20f440e87d1071620f440b8823102a3ebc40987ed1e2614c47ee856d02d20d644e488b1116a22cc45b87050f0e462c4fa8183028a051c0a484c90b06029c86f80690c2a184c28180d701e606344f7850102b61bec24792dd0d6e11c40488631000d140e0f483531fee4eec1568ac300f2094c12a869109763da42138b210ac501a641e88170fbe208c40a8faf10263c4c2b681690a621bb4278850309fe1ac40c684eb01ae0ebc0348ff6a6ff0d1491b50c584da34ca35ec3050d7941c625d90c520e14d6e2fd83ce8d7b449c9ad86bd06b226029add1271302218c4b84f3f9e7e0782844c7c70f453bbe1b98eee90871b54421508780963c9a824c37707e641248939089134642344d35049a092421a303c60707154cf69f389bea0930c244b646078a5e181a816c3591ab540a68168ffa8c0f1f243e78fd91fe6181a807c6d520913c1e333834891df199425d86a087e715fc814437b87e60ddc2bf8f07060a403c4de837b13be1b541ac897502d21e1c7d58fcb13b213cc29e88eea01f0fcc1bb857f1e0e0c14828886313bd0dee1bd900f0a1a405a945c6b11efd495e36191689a970dcc6a55253840a4c8a893d05106ed443636a87410dda19d489343f3a21a0fca8d2d41913014436182910ca2df20743e89430a22707140e18334a21b0ddc2608d49061a189c94591129acb035c9dd43f387e6276c4ba83051fba26f4822904d06b2277a1f9c52f13b50fb6079916e86ef0ddc05489d486ef0ddc1f980a912e647fc0b484bb0a561ae42b889d311e2443440a83af1ac901a603483ec957319a4147474b8b26107496992d51e02158c92b8f6886ef0fcc05489d121b60fcc25d80a912e605a44e9856b24a6272c29888f1102a3ebc7fc8fc510263f642c0889911361d2c8d290b113760ddc85a8fa70e2a05144eb86491ff6139455c845d0bee0d442af938aa34b274c35891a509cd1d2e05489d324a6272c29888f1102a3f144098fd90fda15ac28686bb216226ec1bb90571f4e150437889d70e9619d434690b3139d4bee8d284eaa4a70fcc2c080a91f423c1c0a289d312e614bc47891d9902a3ebc85a442b860e42b21f5c3d309120faa1f9c42b07e602a44e880a912e641cc29586b912e6200442d90ed137641948ec89d687e70fcc215518f8be617c47fa442b8152274c215918ea34b051485a442b815210ac8269195a0ae1bcc4eb442b939a26ec297842b11e1463e0548972a08715e432690bd20861c628c1c259069910ae58f842aa2eb1ac4274442b902a3ebc0b4858f0df210ac8fb437786a60ddc87e89d68a7f0c1c29f43378c760cda8b9c649268609941358deca1271ae48584fa9871a424c0c14ac39586060a4b3cfa923d5257e4b3895f0762258a8a1c863138d181e303911ca273182431450dda2e6116229dc53b0305436e25c8f14a17b15dc85e4ee78a9a3b9a85ec0b10305424616183129fbb0d547ee50398ac23faa819c16d0e0d40c625d845a8def1bdc1c54fb1878a13aa7c3d40d102910ae40988151f8a10aa7abd33d13413c260b691749dd70acc1c64d659f5e3f140c18715014e42f26acc0ab03052b3676584269597498c06643c387863cec93190c700a12b26784868d095a15342a7847d0a3a1d0a561c0a702652afe24490dc94d3105c8a18436904b14bc47846f58ae240e229fc61709e102a6182853f015227ec1ac8863159a356a054c6bb0a7e0e1c53483051dd63524a10830d01521aec18289f9116a2724494852f11e23ec40f48815102e207437a8d131f8a208c3e8871509e24e042eb85ff104a26e2054c6bb0a7e29a41828eeb015227e429788f1102a205c7e288230e2a13c4324861122f102a629f80a9159529a655f91a514d2356255fca6901522792534cac90a7e2afc8d286cb1eae46949198ac30d7612dc6b28f571252277c24889ef0d2229a255fc53f0152458455f4acb860a3bac4f34ac987e62b245654d598d960c1429f89fb23f60d644318d59159b0dcc4e34acb93e61e1c4bf4ac987e60c1435d8ac909722b2a561c30515852b2e36583871aaa351c1a8834b061a19a40638137045a2402564c53f07e602a455fc3051dd6294c7f38abe95870d649064ab98976160433480c708ba116c20f83c528510be627882f90e292a6e2b88fe894d315f425092fb0da1298e11681d68b8300842e048818df6063229fc8810a7e298c4fb904512fd298e29f904d06aa271a52dc5d50cae107c12a86468317062c238453f91021aec29f9421209a1b841a98a5b1389242e365855d0a9e)) (q (ReplayFast.packedGroup 6 0x3c8431d80d504ad39c61678e70a91f07140e1833ea91b1334166484b90960fba540c6bb0d7e2a02a45cbeb02062e32a44cf2d01752b365668562a90f521c67d4d7984ca35e2a43cd1504c22faaa42c6bf1245520e0e081c3055111d631e8475084d408e36a9022a9030d34695547f9d5e1b9475350c3a186336272ece5d05a60b746ce4e5d9b4e0b5c72e50c3a18639f23a9c5730ea551f62f0826d25e549260d492488e0f05b41ad8706a8f70d1c1cd4ed98df23b62776c1751dd951e60db8fd2a517204c789816d06aa3f0c0ab928a839f40e40e7547783d20aa2a3ac6f306b21b541828fcaa8e70dcc74a547182d242f288ad1150ba93bb61bc8eeca20f14bc88391ea98af3aac6de82631c2917de25b86650afe1cc43968c570aba17daa37c705068a1cc2a36cfaf217951ae2bd8f3b21f150360b18feca53b122c94e940d10253fb60ce8fed03454ede15c87b50ea24c527b1c36104ad20ee7b1883aa5cf4edc2758ffb08a614d48ac4559899613342ab855925cd01ae03589d8a8d317b41e753218c5e4c82a33c42d07ca0ed2a32c4670939518e334845a87ff0ffca2854618c0207ec209545f8026002c041545d84ea4bd2a2dce67194236ec16c8d9c9ccf399c66782d719c9399e17082d51ccd51660838beaa8af101c0434b25805e2c94036545581be1dbc3d547a38f461eb4a29c1e7000a09123a3c1630e8e46fe2b081a28d1b1a3480e91bea8a317b431444bf897e14dc2d3544f8d221a820cdc1710335513607e81b726a529a62bb8f7f220605141d78a6902f94ab66ad92ad1a81512ea2582db05aa398aa25ccdf059e335a0ffc1ff041e375aa24cc9905aa350202bc05700dd511e6de8ce705aa39a2a22cbbd07ce3a72a21c5eb0d9150fe005943ea88304f40bd45678ace15a42b68a4ca87f02749ed4b25964a06e22cfcfaf102a167a8b6cf4503ba17bc207510982d214bc2b6916c82ef14bc0bb4d458a5e442259cc169167133f66a28cfca5c317641f3807125c20ed2a1ec041287717bc0ee5439899e13240a9543786da0e82885c72922151eee2ba80ad0f7647da825c5832542412c395543580a600a4081806ca63f175c2ff931ea86717640dd83b50fae1e726dcd0730296201c3c2817c97ff36e45ff53a3a746095a1e1c535078550c63c288611f4d50a63218256a83f399c6dd82cf1cf94b2e9838fdb23d54a2e409881d0f7a1f44189838b05864b4a237c7ed1fb211ba93dc77b10aa42ec87681452515139e2c0927b09cd32967298e8b041a3712601c27106424fec166801b26f52f7e10892f297a32f7c6528bd10072300a652c031006a32926d5cd8d1b56081c6b94cfd99f633f410d8d02993f327c16c8db09b7336e49658267188936e6136826918492ffe6dc8bff25953516a0f8211041a3512a0fcd31042a34a28d0c60b2341504e99f869c962b1fb47898b14a82315a424c859ea81b162c2b4917ca813160c37f872aa25f33dc74982db1b991b3e09e814c89ff132426686ce89eb0e1c003446989ea11a4406446f88e211bc27f912ea80717a431454018bd6463431453fb801a002c190827104ae172416653e787ce0ed2824c27527652b0e0a58bda952f0d6454b47f38fda3c4c824478b8f162b0c3f984ef08e13f5e1a18fd6a2d31b748b44ab78a5e2ada9afc11b26bd33362648ccc848f06f412346478d46111c34e441f883e191a9a8c16d1fb23c4c37e9350a59f126c96747418cd212cc22e418f9e263f6439f87410a8a063a9edc28b27920a125ffc26b17fd4e76409859e9f63485c7d881dea71f0eb41d4845e83ef0b1c0fb4c798de61c625e6cbcd021e31e27f9cff311e14e2e12980a48bef17dc22b53858c924fea255c3732106402a073c4ab01cd4b3631092cca5ab011ca1552d386060bea966c61b0ba94a7e21080a4a397132c8e551ed8cd211728ecc5bf0b9e1b328e1c56b1f4d464e26686cc894b03cc252918b883a1202779cef30e3140561829014a2c70acc15a8998a24f07d4153510d89661a7a86fc627081140362648593083a128c96a900ca0a7164c82950b3878e13923cfc593083a128c96a879f0cc2195c7fb508383ea0ab2838c7d71051412606c91630a0211c2384c709054d40661b391c89f9b124c2b4859b10263c4c3f68fcca01b4b4ca0946838946107496a859307aa1a0c7fb8661077a1e7a7fbc5d51e0240327e6c417162b03648c94ac38f163c4c3f98813253d22d620e84a3238522c609586a4914b1cc4397865f0d9918561ed883e8b1f1504859437787aa0fb20c5c585203105de2b691d90b3501a6318886680cf185c841400786ee0fcc00388a513a614bc2b6859d102a1ffc83989d1102e208c7d788131fb21fb41bb88b113761c1444c889b00d216140b4858f0976199430a89d70daa05dc45a86110c2e267403389cf0d3e123c1e98675162a14140c58740916b1bb437382df030105de44c889b0852272c96681770d62140c37548b186ee0fcc45280071132226c034837713a642643c689d70c2a274232dc3731f99187e007802102990eee0a284ea80d30ddc1f988a5000e27344e985770a5e167440a87ff224e01a483989d080d30eec00388a513a614bc2bb859d102a1f9430f8007114a275c84c89bb0a5e15dc2ce88130fda01a44e786910c4b03cca164069a6ae2afc06b80688c3f) (q (ReplayFast.packedGroup 6 0x5274926916102a214344d9814b0d7e33dc36a857322b63ca496954bf831225bc2bf8101297e12dc25689af1a3626c2a5fc5ad1dba52fa71bc1fd1c6d40e61c1816320723fb2a67c6dd058e0bea9f3d3e728213bd605694111dea05f2a66c3511891532e3e4866aa99316742798fc292cf0d5c4b354c7a2be26b29adc04526b553167e989a8a98315447f14fff8a1e3ffaa5fc1ad297b0e1c21e45058a0a1ff4a175209815a4822a59d0c7242d43e6007861f21f151560118011029a43e29f3cef524594e8676b833ea65b0d841d052ff86ce0e828dcc6a523721a8a7e8cfd1055544fe01f913ea51b0254762515194420ec45114ddb805e4f9a6e8cddb042237420c6c18d102613cc2cd500d8b024032878c34322a1425600f802302f6472a254c4a922fd4206056908116e93dc62e286289a6f4aa495d872c9a5b06a44c24d2583523f4a690d2bb251e3c9a68dc5771205345e8b090951db9342e2c186ff25190c7e18e831f1ef5319622490f08ee717b48ac42498126119ca2a82488c57011c68c406f8c5601bc132825f18ca09643b94b8b85e6148a0f2c5ff0c324bf40f2477399f634b49d08bea8c5701bc632862b1a2d1d360de809300a61d32315c62b00de097c698806f04ca19243b98259298518ae5c5806f04ca097c63282590c560f9c6858cfb1a36075c793804116e9346e1168b8c9a33448c0654d0b9a1631940378d1784be33ea685c06f04be1924a598d16991b13ac2c080d08c572e2c037826504be31943158cfb03ae2faa526c20b149918ae0378c650c56009c017825f04b233ec5c69217045a345a315c06f04ca097c63282590c5617fc68c462b80de099412f8c6504b218ac6468d188c5707e468585df00de079468d8829105a1f5c3ae83b5085207e4037825f18ca33ec686862b044604049968b8c9a3707e42ef86189a3333ec5f58d0d008e088490b8d179a521b9469b4d0b8bbe4bfa646c1f9149a01bc132825f18ca2e3412c8cfb17d6319c02094bc971701bc12f8d2a949b17fc1f385df25fe06ea3eac0470eeb0964793406f949a3464a5f8d1d0bbe346c6328cf90c920964a5987d5045a08bc5c587751a4201bc3b98d1729811f5669285df07c23c9c0ec804b008217bc6468b8b1a4200e43ea8f471a15345e4148c8d008e345a526cc6519f2192412c87750ee6011c90b8d251eaa17bc526403980723dc2a5fcc6519f2438e027825921c5345e3eb94c49a170b6468b82e90376342a7b2c581251d346e6328cf90c9209643ba8773008e3c9c12c8c6519f219243ba8773008e485c69285dd297e2e2c7b28ec90bde17ec6908d1d298a1f6c41694c11a35531601783e7076e4f9c268842926b7054c00d8f989ecb09646328cf90c921dd43b98047297e2e2c646806f1a3a3cd49ad84511f6101be01581f904b2319467c86490eea1dcc0238f650fba1d7c03783e71a42530e2f78f54a98307e4110822f1a1634842ff83e70c313d96015825918ca33e432487750ee6011c90b8d250bba3dc41f38f651a4152fe6328cf904b2010497a8d21242e3494980822d1a3552f608d9184a603096468ac0411e4d319613482631a29017602e807e80e308042ff8059260101be037807100a604048c28c64a96709642fc8f5526471dd43b94f9b8086469a69ac3231f352576217811112b9248649080af0162244a490c921015625da68dc6e51a31323e12c94b3296e18ac68d8be90bea323c764804f008234d412e8c8d1a3a2e2c08793231a4a134c491928f0e5252f405886bb12c552f635d893ca64717d4a5d4d35a96e2fd25f4cd3517d2096c5f34d3584ce097467c4d1b97da097468d4c8f84b24ecca594a4d8dca3482315d4b72966096468a8beb04c233ec526862b009e4eca315c2591a56098467d85f50e5219cc9e286351a6a18ac69b8d2d04c233ec69582590bea3b2464787290062023c9d98041171a178c2fa8ec9191e4aa41a781f9061e09243d487511e564c8c7b88d0d07ce08946984a4d97d6098467d85f51a56096452694bb8e4a1b24a5cc5c90ce5293612c85f51d92323c9d98d37251e013c69684d3124602ac0578a4ca96f096406854b587c20202a59c2590eea03443b94b15864a1ab416647758eea09ac1328d148eeb348c12e8d328ee72fac5f9825f17d114ee06c816901560acc08c87730eea2c547d7853aa963199ca3751a183e64682a57c1a7294952b676f8852a9573c942745085834e3f4a0c7c359031d21ae2b6816b0156421227cc4f909ee21aa253c537094e473c8bf44fd90ce1e2437e84fd1f8552a62f383b7235746ac0dc528f809e4a3aa53c34724755296077935288e30f4c2488470a72f105c9cb4ee18d623b82866c52b0d721b5486652258af24892a51c5850ce251ba9ffc1b1000d1f3e0d287cea17342e438c47818f021e143f388610e321c542a093fea84b42f42a29424a94315140c1549f807a020400980cca93b06a484d549b89224462a4cc577015a3bc2a4bc5830ac5482629886b9241152561a983a0a92719c41454819903220f254dc6f9098e1ae42a3885f1535240e0b480ad091a240a31fc63f084d1f3e0779220896b1ddc3e743bf8abe154425a83bf018a116294dc44925354f8e2fc93e2a92307140e082f6a7cf17649f354538c0218cca2950218ae21ae4810470983d24df4347870881ab) (ReplayFast.packedGroup 6 0x424c43547bb892622dc3dd886ba08222ba3ddc56d0a5e166c40a8fc51f5e0ea41d686f90f7647dc44f8719014e16048b545c7910a15b429788a10926166c40a87ff1f5e204c7ec83830dfa1b5439d886b0cea223c83988a30b8e22bc3dd91f7113e029c3348581271d171e2e385bf068e199c445901911ab18a434e488b8a6a1f8e2c183a90022008c0a684e48f13346c43d414f870622842e785bf029e06ac918922f09860fcc8b086c706e30ea444f889d115e228c24486b907623ada0a7c14f070622842c588d121ba2214444889f113a21bc0b5857706e206a420b88b722c21bf445184c707621f8a0a7c3830b220c3c4508189029e06ac46890dd28aa1e2484a8565110a227c481886e8f131bc48e88788829f053c008915f0312228400f8019111603fc040920b10dd222e0a7838322be004400c84c3026e021418592fe829f0044011838322c2053c8af91ff061e173c00f85c70b7e4b0c06684c307e61b1c445828304fa1a94166862906162e8a445c3830022171c2df801927d20e7c31480850d460a8c09a47898f12227a2cac6b911e50e0e1c185951135168635c8c508b2b16842ca850d0a6a22142b69107116e228c849904f115d1656442883d0ada204c8838f13116e16543709379184e055c7e188888b430ea4442816b0b42165437088d5244622ac29b901b26f2309c2a7874502ae0d4c445888906123eaa46ac8ab11a30ea400883ab003214dc86f84bd283d1686455909f0b4121862bc90bb0f0a21847f448c5875200440118df089f3372c62f82611c410e0e44d88a1070613e4442487d87523b7475c83b1118913e627c887c8b4322bc2bc83a9116e22bc1ab86d5200a3eec9fe88a289f323540b58591061e162c46890a70afe055484a86f10b42105c2bb88b709f2222246ac591061e2344853857f0dfe4252468c4c31dba0c3c46885cf0b7e1b1c1d4889f115e228ca3186b9069a3aba468cedd02d6162c20b8577115e2a6c451487da80a43742d0886f02d648b43bd8fd923d622da2d0d41911f913de20b84890aee42f405891448707226c1c188bd11da14bc0b5856d107a441c40988f51e2613dc46883551fba064418480d726fa235227bc8ed0ada441c47a907b245623ca1c1c89b114222ac29685a110fa05ac27b88b70a5a4ed440987ed26ae035c55f867507062224296916f276913de9da88131fb21bf41ab873d09ee4a7243ec8ab0b42228444d852d276a204c7ec91eb280a233a2d0c8a11156123c44d88fb0b4221e496788170fbe0fbc46b889b2596279c00f801907023fac9be8561281a03fa2d0c8a1113622ac47d848f0a5a3bec0b5856d0b4220547d78fc50112060c0a280a7205621f4055902b2596241c4db89110cd23fac2a7938e920f15b437c90930e3219249c7854f0b023fac483487d875221f485890930d6249fc4914efb9142226c77d88aaa93309745fa51bf9c2a392412f8eaa9df7123c18792cb119e165491588cb0b0a1bfc8df48fb891e0c3c1d488fb269a12eca31834d1d4923eea4c8efb11f55266965905113cd518e25d80c728c5507e03f840a9df715ac77d50db834e436a942c4c3034e3c52855cfdf2432440a3a3c59903610e0e1c1874698a31c5c7e290aa8fc71f8ca4c442587523b742128c50a1bf0ea41d58537097a437a86ec3a900220eb400f857d200e3b8c25b853321ba115c33480caa37f41ec84a4efba50a20547e2903e993f0e0c7ce8163237d32762938efa97472e8c64e82d305ae327a6c0c8132769306660c8d911b0209746004f09821e2b5272ece5d283d20362b0872a8f13105c0b6858b114621bc45b86ef0f123c223f0d34f20550fae3f083ea89f30d5c27e84f91019537e38294dea9c306c40544155896e0552a6fc59702ea472aa6ec3430e0a0ea400885cf004616fc397814d1fbe1b32a6dc5831b6305342754ba3993a2e8c16882d51b6150f6118943ca9ab0694a524df1829a3f7a613c59702c64de260ccc1904ce09846f84c19984e096c60c4c3997fa30541318c38972f15445cb51478e0a535233fc183022e059c8a3467d8cfa16d433f54d9844a421aa6bc307134d535681d8730a9a7160c7fa54d18afa169aa62c12b01a1259605880ab12c951b6a3688149ed7198c7b554bf8afe169a9dfc7c70f593b6e3558f29277e008c76d537b84e20c849bd52d3852e0e6a8adc22d275d44ae31792bc96eb04145ba509198462ff412d8c14a00b43f435c912a9fff15b437e911d1fb64a8a696c0a7031526c629890ac9087185c421484182e6439a3bfc20d1bad1df6a4e850f20091d4e7ff949c88f715fc84b850d209d10564db841520a226e220ac9b71a5a105448c94af12de26143c38d17136510564b78d2d1356040481b81e90afe1df40d6837f108226a438292db20b205d44d880d701ea10543a985450efe1ffc83989b3099214cc2c88563200e11ec32282a68eff0c1436a8591108a219c811873b136619d42648533054e158c8038644882b0c142bf85910ef61dfc3f68823204626cc2648edd213e158c24389ad082a44623a9d22d0ea626bc8c889b290831bf40b5886306ae47ac181886705ee1efc848477d8daa26ac8b089b30ae6456c6ad837f06e626144d481691082259c27e81050ef9456e1ac8357298a2612696c96f0afe0d9c86a8919297e261469681631a4a))))) (q (q (q (ReplayFast.packedGroup 6 0xcb6197832c9aeb00a4088806c9ae71b747b94d7187c6227a6b2d0911aca363412e8d7c9acb099c1308dec97d32fa4a434d5f9fb6449227dc6b9285d11a627d84689a6b00bca194cdd805e4b8264ec095287d227e01d889e8a0b15d42824c27807652a25efc53328d52f662ef946697af099c5ef4bad8ad23272481c4cf1205091e132824691d7179c4754b3984be4c8258fd3fb26f51df60d4877c9633047c94d45e38466515a01cc5e300712afe3539442957315fc90248fb8e1a23ea054c71101512ade020915a866f09e419b464585022c62051c0a30c8923de47b80d88957520c2554a9ba90644ea487c3732721241e2c08fb080cf14c403349058b324dda481c51526c9091e317824691ff031c55c48fd80fa49c247dc6dd24ad196e371865a8a070c1428148f58afe48ea476c57b281523ae01d83b891b705a46ac48d983ea0bfa468c03d230922f63869168914700f404c933691434aeca55489f8bce492c0dc489d80920f442299265234d222e2f08ec690fb02dc913947c816f00cc2188107016d050619181411e5118f669a863c90f309a41358be690eb0b5416c8dcc90e716048594871a352396a437cdad10db09ac5fe4215842a21b46d582030412365210ac86f1ba2083410a8dd490df35cc6b8821b1ae921b60fd82011c6d20ce31d8f8a90334ac465541d983b23c9c2dd87f58016095a3f5d39f124a125c4ed47e197b22f8c1698bd68f1f178497b478986160e823a3d36d0d391416246939689ef1d440f0446b82c64fb21b8cf6f28f905662b68b38829f1ae48e140d986e2053c06c815908d5131e157881888d706243a380a911350dc606c88af02b2226c0a780d9110a05641b88a9b08d6419445b89051f6d11ae0a780d902b223441b8c18929c2238a0acc0d902b20dc445588af20b622da1c1c6f320850dc682e8a9a83230e0c48641598b9e03642df86c911fa221406c88a1113a056447f889e82b30ea48819233120a228c24483a9076246646af80ad035621ba0aac52b098e162c1e9850481b32a6c0ac80d902aa22ec21288b882ab2a6c450814f02b2055406c819106e2223c212c3430e0a199c5cb920286e34d3400885bf11c626ac46f852f068a199c20b848b276a204c3f68371049649cc1b98d6503b90dc68b291088323053c0b480d902aa056454d88a103220dc4a5189aa8323053c0b480d915362284008801f06863f5c06684250a5e11ac7e6819111b111ae1a1819110e51096008801f15363f5c066834301b2055446d81918cce491206cc15502b22a6c0a781891142007c00c8259032203fc06c87e1084a1e2447c44258f1e05a4297856d163e37221b8c8e311be21d42978fcc81b3036445d8fd7118103660c882590022007c21480cf10e203640578bce832322149a6889f02d20644445840106e106460c8848b091223b20c8c169113606442c18ab706e322aca3693b483230d0c0588577082e1c14398864908721fac3c290bc82ab056454d8711114215fc0aa909f0c0e10549a7819121aa130c45d88df11ba02c424484248323053c0c487111536181c20a909f02aa1c142bf81591142007c00c80ff032222ec4608343200623ec39888c50d6219245d641918c0e4d3c388841502aa1e3c0c880d9179d06462bf94dd10e9056654d87050e22053c0c488a10022007c00c838702b215fc47a8155213e059c0c8837101fe033427984870c0e10543c7853b10f221dc20b90bd09ee0f4c3bd86490fda1cc4395846b064e485c33a8305285a30e4419806e8f1f02ac66e46078afe52c2279c57f035a16b21b8c8a102b2427c0aa84c31dba227444f83a909123ae41d888a28323427c0aa88c1117a12240c88871098621f20c8c8f502ce03648cd87f50f1e06448268359119d05660a788a106e2056445b83a586b20c143034159921e0d6443683a5119205a4475819123460364279887b269a056447c48eb86b23c4ca6548e9898218a21b8d04d1535053e0a7889711d222ac444817511ea3f4c0d3837111a314cc56743719142437446888af0b9e16fc363886f110a228c1b8889f113a121c90448e99112240c0a7889711d63f4c0d28175157e16641d480110046241c9f8814d09d6153c2c0920311d213142df801103be2da675f8cef05c2371258fc493091621e255fca9b157e241c29a8acf87520044011814d27e213a255fca9b11d70eb426588eb26b222bc44288a301d314bc07448eb910a228c29788a111d6227a54dc14f112d24461b4839a920722240a78903112d241e2c194de920705d42cc8379281923ae87793b48b2b165447548ff8afa435486e48fd8a6e0ea400883ab0032457c86f84bd081606ac03f48fb891a122443b48f58b220eb4265857f268923ce237939c91af14b455f87ed1b0121ae34b8c59020a394a430c1b724411fce1a092448f7718448dd478ba02606c238cc175249106362b68169092603643c587f303191bbe0d591608b8f0514358886087071ae447f414f829e22ac1c188a1110a171c38c934d0a5e227c82088b70dfa4ed440a841702d60c3c2c5929d0dde2c7c56788a3034a160c444909521321bfc45b4719915e15b40b5852f0752424c858882511461ac440a8faf0e32060444f814524fd1c667e28faf0ada05ac37c91f7253a1c642198b688b8f21bc44283831142171c3dd88b71146) (ReplayFast.packedGroup 6 0x146c742494197364954392871f0e4e0e5c1a18347128227f46b28f21168227fa59fc26b167d2d068588d5493fb0e5c92a87251736328c1ad8c1919364cdc055891692830e5c92a87251736328c1ad85971682306464d8941015627f2651d36918474abc16d88b91845326e39293549833069418389828a37334460c851b21624d0a5cdd2550e4a1c7c39386fd07260d0c1a380a72682326c6688ca31e52006c00680cb035606940938da31736260c0b683130f821e0c4b6928913452e6e0e48d9104322e6a6d1c3071331326e1a3834324aa1c9c38f872526820e5c9a28c9b13321c1c1068219166a2cdc83f8b9e99374d141a3834324aa1c9c38f872526820e5c6d182cf05b637b464d8099019600347948cd69bdb08fc12d8deca68b0d6c1a381a5130626140e48da3868e0d0c92a87270e3e1c949a08397166a1c1c6558dcb166e0b4412f8da31b124d0e0a093d8a6830e5c6d992ab1332512c5aa8e3d16ae083c7948ecb176a003409380caa55722e471e5255872e337a6d7cd8d1b5e36b412f925490df4aac9a0886f1b194d061708cbf04ce4da2897c2db1992099c134825b17c633cc7c68cb899bf44bc66f92ab85ba0b7c6555255a56e35f266fccdf05c236ca714c5bb0b7a435c12b4dbfa68238d2618d009257530061688c3090cb0d0c4328970966333447148d91166236fc135925518023c8404c92b50ac538a61678e2904d239aa432c393072e4aac392834720124d0c43252b5a56a0694a205343a57627fc99bc30712d927fe95988b99d2209a46d94865a5560d1c1c983971f7e402495d82f7292222e44cc92b3266e3a148ad8db306b63864107944b13fe07cc1498bb5007e219292ac25f24a936a62fc8f549b3f38d474182691b5133466518d9f19a1328e16782d119454d0672682d31c5118c637e816d06b647046278867047e18c299bc30720122662990d2b31c16096c12f825d1b663a449078c3ca5570e5c1a392ab1cc60e5c1c9916905b20b5c66f8d9b1b654aae1a38393072e0bdc99092ab1cee0b7416f8cd729b23692990c39707260d1c16782d305a233dc6e68d9ba012421a617c2251f690c4612d825f185e09741888d9aa59f07a468a4e5fa01207626d5cdab1cbe0b5c747516b9e4242c40a086ab0ac614648b54ded9bda0b6c6568263198d37b69a58dec9f7f41044c04d558282158a64dccb7195a09a464d4ceb809251a2369c6fd06b633ac81982d11d09149e1cb839309a20d0c1a38151242a149c3838e3c8a4f0e1c268843d1f7e05443698e8506b6149c35882e126c243946d9470799964acc16d82df1b321e9472d46d38dfa3efc16882df0e0e149e44288830dfa35544b5897d034a149c76789131026205c1588fd9104625b40b181e905fe1b4c37186dd0dce1cec85193409f7f13440a88ceb06b63554967897c9aab06a490a896a92a31afc2958d3d20e644043ff8fbf12a134f60558db8989704540848bcc9803312c1348c00992b4abc134826718bd17766a18d3d059e0b4c1688d5519fe4f8c64a45b78bba16da98ac14b09ad4b866b292a918354b4661a8da504c2380a717c2cf05a6373243ec26d10f9389661c826504da35f26cbcecb1f31362e7128d8b1c5e0b3c6cb4d8b85ba0b4c6c54e3b98420b4c6154e259c76363416b8e24a59f1afc42352cb82c60dfc8b850fb8af243ea95fd10321163dfa958c3971a714a762ef803507692e0694e810d022a2e0294ecb8d0216319a94dc5db042e3b1a3cdc20b07bb00a41ee402b80aa06ec1f4802b0f3549fe2fa827f1d9147e612f8109167242e68fc82ba8b3f15b42cf817c8873150c2a290b9087149c696c8bbca4d714943258400a4cb15742a792d0a4af058c0d1524f9d0a356a70cc3111c31036e0b5857901b643b241dc5ff1075492e6c093df1cb9492629992769cd33a5495f8e68a48b07040e182a6a47700ec87a513d801244f2913d22b13e148560b58fb2a4174e1c87652099b660b446d251bb83e20bfa8d4c14b13a1448e0059122a33b4684180519b828a43ba305c60b060145ce185896ca2df0c2c8dd516b86164f028b4d3a71d5d3a1674283971d2945968c7869d0bdb17b42f58ff4a2b7493c7314d9f85b6367a8a2c387207144ee0d88d56a21307a418050ef8a66192a86fc61f288d430e1508de29eb317d47ac50b382c603bc0d150b1899e5232849c37922e142460a8919c9e3b3c7415d502b820a104a802c62d086619427f4c1c3099a132c31d85f50ba93f7610393088a2b144c28a829505320bfa7edc5b5048919e6319931b0bfa1eb43e386789f9b1e4479782409f87086c15c4fbb899a132490a4fb1808208b403f4fab886633727b9c7db106e20b497286189edf41c430c4efb845e50ea309c4c90a22141c20784110892459a048c4c9099e0242021c0430c2508062ed82010bfe186269ac3e71a693ade02a81e09ce3043c15d4e4580a604240364e39808a50e227fc72509fd38de28393bc9be3180498a90890cf537be3d0876f01bd375612c825f1d922f4a6e8ce45184a09946f74d85a2e64d0c12e8e06983745cc71c4c07980e099c135825d1b09301e5fb8c0704b6306a5fbc25f04d22fda6e4cf3527c63fd26d5c2dd1ce113fe2f884fe9b2b153423e495d87ca2572123ce0b1d0e3a441238c3c9b03430c9358ca105ba3392197c4f30365)) (q (ReplayFast.packedGroup 6 0x40247d992a30f4a270c40a85831f5e4bea598c34706860c448728931122a05a47d98923215606ba4a8c1a51235149e804804b1f110eee1a3834307260e5c18883bb034a06a42938b31201207a45bb846b001a2c9c9d98b408a4f058c87283071226245c4a8900903d2248c3d282ff0b0614347fa43bb86b624540d5835b068e0c44872839707260d0c4c9896b0ada2dec9518527060e20544c889831f5e160c80480890f4a0eea5bdc39716620e4c80481e916ee0a94153811d02422d0434a8f5c96ef38a49fd81de9683361460d4b31a552075c0ec8478965f32fc65e8bd505a636a46644941a43249fc6df825f12812ca66618bdd04be483c6744ad1a9663fd24a0ce6b1d060b4c759490384ba09946df87251c9511e66c292e082bf0d1c1a1831107260e5c80487a503d2240c2c8857f035606a40af8b1527da1cac28780d50b4e1a5c153415fa01207a400a801b02be2c7c17f82a7054a143407f84790b4d22e6152869101fd21f63d28c30884707a411a8423024e00f47cb486f84b6097c6e547c184b6099c60f46438f82366227cc4f90c8609b46bc464397f2098c6084423846a0a9409388d0862f19940684311862e0c441cb864306860c5c0e2842306220e5c1c98cdf0d563ca401181e922de0a9c2f5933e8c8704fc4fe932a862f190c2118317072e0e4c383886f19aa2d345a792d10e522502321c423062e0c440fc839707260d1c1c38711256621bc6d2915b1c060b7473b87250c8618bc2f08f4a90df38646e08e19059e3a12383d44b241232aa321ce91059e39ca211c423062e0c440fc839707260d0c1a3900922de07a411a86430e0e2b4445c857f0b0a1ca42c18151165217241648f8f04ae11ac437808b013a06bc605812d225e3a247478c3b10fa31fa594c15103d208d480482cd0036003412b80d308021904437910121d6302c090912f124602ac61d4ad18e02435ca1448b98e5618ec34a93a28e0f0d0c1a387270e3e45aa321c311072e0e4c1a18347070e10f42c187070c8618ec8b5872a8e0f38a40e182571db6448c66f4423862e3efc1c9834712de108c318896a88470c441cb8393068606948b781e90c4e08d42358015001a020218bc34312e20d0c5948317084615b495188151f5e42d44c34423862e15b45948ad1072e0d0c1a38145130e05a495188b919be1c1c40a8725192a3ebc7fc431786862cbc4e2814516522b4418b8583072e0d0c1a3859103563dfc48d871f0e4a02ac2118c22965f2ca456883170b060c441cb839306860d1c4e28591035614cc48d80ab201249e438f87251f06108c9b44b29868606a44e28397034a2b441a1834716522cbc0a288b919be0b6c1688c0d1b4a2c9c7944b2f8ada46bc0be4b29834a2b441a180ab12352b461a3834313510c5e1a38387087a0d0c18b886d8296270a18bc151072e21b2188c34306220c5c4cd486d9996337c655872504d233d218bc34706860e5c18883170feb07244d44317860e36ca188c3172082269c18887f5062e41041a389b91f7e41041cb8343068e0ac40e4892915a2052c4fa84c90b060c1c594886d0e4a1c8497380d51ac92b460e48caa90db36b4436826b0cea2ff409586a086231fd418b9041072e0e4c1a1834715a2006c267813f027a2cbc18381510b0626e40e4831116523bfc6be4b2f862e41044d34ad18fea0c5c820834713fa053402289b9134e05441cb8b2f15a20c1c2c184c9072e07241358b411b592cbe5978bfd041e2dea597c20d04322dda3fac31720820e5c1a387f4964f006c00680ca8feb26e44d381c929ae36323e0cdf504c230b228dce5904da30b2211cccd0a6606ba18bc6fd0686108c0a2851b0fea1c947c18865164e1f041678cd5047e0c5a3e0c39725550c5e0b583170f821e0c0be826704da38b2593c34308461fd47c187250e3e1c9c28d839707260d1c59392af166a2cdc6d28ecb1c324ad49ec4b279b3e2cbc59847f58fea36642118b2716ab160c0a84b33801635ea593c7f50846146c45c8343164e1cac380870327be2ccc1698da119aa09ac7c78bfa9667361c7c78c0a8feb108c28d88b905ba2dc45aa87f504d2099c64d8b331c722b9a64dc3470b0a1ca46c38c5d183302647cc47f596aa0e5c1a183471b162d1c9ef813f0b922ccc39485831b0e1fd40a94b3396661caa5aac39706861c045aa93df04d2362a599c343068e1c8406a894124352c9e28d88b906862c9c59b8c18964f2ccc85882d3164d3066390851b08460d0c1a380d512822e6e6068d9904ba36224a0c72106860d1c4a0486d9b1a36b46d7886c96831c845a04b5586861c0439093df1b552d061cb8343068e03546b289419ea6365c95a8f7a91730e5c1a1834716aa36cc71e8b5704b622e470587290e42035228dc423072e0d1c4cc851b128245a46d98e3d05ae083c7318bb513ff04fc4fe49419c5e25046cc8da5043204fc5cf89fd807e05324a0c2dd041a396a28dc3471332108c1cb839306861c9c38f8f832566146c742820d1b81146e7c189991b462d546d98b5722b6083c70c8bb51e4200fc367856288470e5c1c98343068e4954393871f1736146c4cc8da316aa36cc71e8b5726e207eca25820f0bd637740e281410d563ca45a08bb50c12472c00a801b001a3c842ea92350c7a108c999451b97364954392871f0e4e0e4c1a183471282) (ReplayFast.packedGroup 6 0x25f47d989f0958709640a58ac319424ce466045398cbe096490e8b2d024e0474095934f07a22d4c15582a50d2a1a4499f82f305e210342668538974f18fc0af815102aa0e1c5d3843d17aa014416394468a7314e48d040518cbe057c1b391131fae1c148d988a5207649d416282e904a601440758bdd8d22036499f40eb8d46049415640518caa1a541568121023a03cc07580d9004a4b345cc805097ab057c3968bdd17fe0b1c5e9c8b123ba1b325d3c66724e52d4e00e8b5294db05ac5364b299c8e311c12e8e1282ab18fc0af8b290cce1cb42fc8155018640640ee41558c7e2ca43338bd302be1cb42fc86b1037e06ac820828b174e3d149d79463001a00445978125098212bc5ea8bdd17c21a7433a8295282646cc1b386dd0d860c0c1808157080218ac36a8809138626f44e08155137d202637e88088c5718ac4c04be18d320d9c314860905592f761af914697ab3ca4a3785831e1d2f4e096943d0d492e9e31f815f20312cbe098829b0d412ca631f815f203234da582c25d1891240e6e88903160a09746224b059c22240e135825f182d18fe1b3863e90f3006c00680d28feb054430f8b288e8f1324a4b463f873e0e841a3834306161d1c31f87f50d3a1a847da8879023e048c27c8909133121e61d0830b073e0d1c31f83430e8e0aaa3fac63f073e0d1c1a183a106161d1c155839f0e421c9431f834706860e8418587470fea039407980eb054e03640e081f5165e428a3fac87903ea1fd243cc011001e0e7c39087250742428c36e86af05d21fd631f839f068e0d0c1d0830b0e8e0a9a31fd4a507420e7c1a3834306161d1c481868b0fea039434880d910f24aa4332863f16092cbe2e886dd165e0092582c66517d22c14069800f001a428c0bd84cd221521e61cf89030fea0d1c1a183a106161d1c43c86a5023e4c8a43cc39f12060d1c1a183a106161d1c7da887896f70b241804b2f85921aba481c3a106161fd4150839f068e266469c8d1302b6081c7da8d6882b7056c69c47f5873e0d1c1a183a106161d1c15286910d16070417482f301b2240c59788790fe92dde6fa82691c412cc66c4886f1b311fd64cc92ad0fea3422597c1d7259e04ba481c7250e422cba3a3c7471f1e4adc7c689028e8f2ddc0998b310982002c9eb82570d0a1d1a5bbc09d05364f5c4818256966304cc09784c1010a004c02f82570d0a0ab223fc4af08fd061e0a590731df2061a597c6af21452ca6852904a90fb0264960417f829615cc0bf907282c33b7c0b0446b83d211aa43cc06f10fa21e46994951807a034a481c6a10d3a13049b6487d80de348a43cc25b1a091f863f088791a0a099c5f947e199f643145f544f9980e13e21bdc1671fc50c462c190e52966534a0afc347062243941cb839306860dec90c8bf902be4f1ca69415f868e057ca5e437b868e057c18890e5072e0e4c1a18387087a160c1dd84e50f4a4f1a0afc15f20823efc1a3831121ca0d0c1bd87a517f20eec4fa852b0c5727d48f889c88777160c275437b9f7e0c44820839707260d1c1bd83bb278e18ac39387251b5252cc23c89408c573efc1a3831121ca41041cb84e908f2240c12e8cbd19920b4c65f4479829627d21ddc34707260e5c6cd831086f70d1c1a18393072e0c4472f83bb241e36a47aa837b0c5604ac0a88ffd24ca41ba1ddc34706860e4c1cb83111cbe0bdc61783bb044611e40a2921924fe1f845a08b2905a637fc432c26b1bd511e61a3839706220eec0fc90e510ca0dec3928b4116620b446fe8dff182637ec7d58ba686f70dec6588e0905b237da1bdc37b19720b4470043bba576421c954847916520dee16f82d3195d057e188839707260d0c1a3887d077604040af837a90cb0e5c43280ab182a2f4c1688c1286f725441dd8101068e0d0c1c9839706220dec43280ab165e397c5bb47e19b361f825bbcc1316820b4c594437b96ee2fe41bd8b4116520b7c598ccb7195a09ac5e94b299be630741358e1e92a30eec188839706860d1c11f89511652029c055825d04ca21943d28b3116820b7c72b4b31877604040af4b2992a20eec1cb831116521c949078c6105be30f2594c23f02020c441cb8343068e2ca43d2837b16820b7c615825f18b92ca61c9839706222ca4597d00903ad2ca611f8b4105a230cc12f8c2092a308fc1dd810106220e5c1a3895110ca02ac481921924fe18ac5a08e3b04be30cc1698c5c92070c441cb8347165e097c5948cdb19a62f841698da912052ca6392920f0fc12546080834706860c445fc837b17ca09746654941928209741328cc692832f5412f8be082bf0c441cb839306860d1c95493b302be07a4006846b035d0dee7aa8b2706f5240e6648be304be483c67943bb86220e5c1c98343068e0eec481894112a21e945bb8e1705be38124a8c94120124aa40eb81d908f20b446fc49419282402484381d9196925065bb8bf91969240e188839707260d0c1a3890317ba2ca45fc894092070c441cb839306860d1c48187a51662051487283970726254416f8e8116f630dc2698c8d1245240e11f8311072e0e4c1a3900912064aa40eb8c0108f12fe676485bd27bd2f7612e8265198649fc7254b3184ba38d416f8e4c92a33934626825f241e3aca1ddc3bb068e0d0c1c98397062243944a88b3103562dec1838971130e27144cd81690ada))) (q (q (ReplayFast.packedGroup 6 0x1884352454998a211f20cfc19f0a920e342bf81a923fa0d944f08753124602b45fa80d1293e0d1c5ca93e900d515260cf89c3071a0d944f0909f00a2248c4c889d9092e0fbc4f49041095a27d41ad83671d610fbe68d8922833f24441c68ac512460e341b289e10352457c4ec849706d215240cf920501ae27a420b91190fe250dc3ef830b07de2682562c1a929824042488c991138627cc8e88c1d13e90e361c68365158a2444562805119460e32488c05106860e1c8788eed1222034421e830b1a6e3982651c1af21e12b164f989f1158a416c4fa4c518aba157c19c4c379f8a3ebca124ac5a0ba0e364e1836513c227c41c6897b02d627cc02893e712452aee64d8303237929f60b590bc871b489c4e14365871a0d948ff46d38af21aec6284365871a06a44c8897b071a1b4c25b94d10a1a0d947718fd70356248c2be838714fa10f44f989f514ff15e446d86bb286129f6334845d0aba157c90146d393860e348ff897b071a06a40d589231576401c2858ee3096e15f41c386d30bee2b1421e866908ba1a8420e8675186e29f453f84911d4930de37e835b26a21cfc3bd885510ce1efc6514ac584b202ac61b8c49230a0254004915701fd2aee1c681ab1246474425b94d11dc6142c55d86d31d4a12448ab8ac48da74744369838c997309641a74cb186b60d9c6ad4c1d86b647049a888670ef621543df8c1c871b10a41c689f0986f3a94644810d1c911176352845719d61172369c393035205444c886d313e916261ad93aa871b06344bd41a1a49a3b7c0d0415982d615b41aa8589071a30dc0c18113020a056261bc77b1f5e3c4c40a94c8831b063461b89d10b3219dc37090511fd60e044f9840120721bc4478928b132130de8e8818d13c230dc6584cb582d63562658c9f520b627ca61bc56d0b321994200859d1026205c7ec882319360c0c4fa86fd0daa30dc39d4caf9f8a3072651cc1d13e519de2b689d1220e27d22dbc6770b6d326e1b391b3191b057c1d040e5818210840bc80e5271531fe182838e989b098c72c44738a8211ca47fd4631e8a23fa622c1b31aad30ae7fc828a890b121406c418d938630ac2cc906b13a216640d88991187227d4a1386750d26001c0c6892298730dcc8164c2b93c2270c61589f320ae1bcc82e89f4986f19d47f286ec986302ac0be418d92f626440c689e898573f5c4e14c238d22129a60ec16b1db215e483a90ec983704ec0a64c178652305619380a30ac522a68638dc9275e22a22a3c54710be40fa608c57d20a523ae8d588ea9817070c0e28f66980f3f7c2248edc980331bc1708c628c2b1a2430a4bfd80824f225fdc04728752fe60e281bf28b52fce85c920697d746a44b94ac39586498409a42619c4a381c61c82611b592f8e6dd8e4704ce311a5e9cbd31cc6369416e8e7697c316f47b84bd59ade0b8464c4bd39c5e36cc16b8e92974f081c5694b2d913a1032582c0090026034a570c0550bfe490a569cf512611055e19e855f02ae3da2561c3ad02ad1e6e1f3879a94db3924517cb051c2925465ee82a68eff07ec6ee41fd83fa1dfa109c2131b66366410c8b9e8427084c5da820d175d084e10991b091ab38549fc8e4891630eac1d6847d01b121261178ae290130eac1d680d9095e45523f1c0991f1a50a439846afa1e2095a32ac09912a118fe04c82568c5705542ea456786864d1a29ccbdd0d4111fe5ee869c872b4cf44de40518c7e057c02891b284931a8430186a482ab160c38086c30e5d01460aa863f02be0e5418585390cce159c028833505d20a94090811d243a266440d8695121d03ae319824880a301442c1856711f618fc0af839522261c1429c86550cbe1994333830b02aa06940d580eb05260ba40fa83392146157c0abc3ab08fe0362075d11317ba132415680eb01ae048408e80f301b2028c6b98ad30ac60cc418081571cc225bc4da8d451309159e29c86550cbe1994333863f072a01442b381c327ae007c31586c317ba2f4c2ea462ba246006c005858324ee0eec29a91a68acf14e433280510b06055431f815f0ace1cbc380921127be49e416683bb0a6a00348d345678a72195432f863f072a01440aa815f0ace1b0c31582a705d2511c26d87e32719159e02886c30a72197c31f815502be1aba29cc30b0c7e0e54028815502be1cb436286c30a72159c357cbdd0c57071486f45678d420494155453983862f74350812509820ab40fa88d480a3055431f838700a222c421e40518c7e057c0aa80510e5a2e9c355862a80a318fc0af91b306ce2cb40a881ab04b2055429c80510ace0b1c315c151288d159e31f815504b205440af81ab23660d9c596853900a21b74266865517c20c0c80c8a6d034a41047c68ae101aa1c8c35782e9274619d434a8db702a210045ea88091586159c3158849138520262b3880914ba21245174809880218ac4b886bf10112f566db815112d62b0c4c840518386195432f836700a22f525f0c3670c7e057c8d98b2d04b205540d587050e021c0c5d3865f0a72070c5ead3d7003e428c99f8bd383ea4e8a5d3c72d17a62ffa536c63f034a06ac5d38a6c965b3f548bd86650e024774366872c94db29b459648b182be0d9c333921f050e02fc061872d116204ac0e1824f23b247746b986a102ca1b3414a86ab060129b65ea8a6d14192f560b4897c965b) (ReplayFast.packedGroup 6 0x1b7a686c5d7265d2fde1358bf6983304748c248a1a10e228205bc26d016d082e105931e8d0f0eac343427784ee3062664c02d25353196219929c91a3046c4684c4f86fe42ca419c27910652f660178bd897af06ac9174b758bb62f5a51dc19f14752b2e0248c648f0315d43c0470987021c2223ac54d08e9296e71c8f7c816f023405b40718bb601c2422c5f1297513f61ad84fc8eef249c05489148cff47d4a45810916e90f162bd8533051e0a1c04c8aca81b7036c8b040f78dc603da0bcc37309923f7c7bf8179078a46349368c108c173b2c56545c197ba420c67443559e024cfc52d40f5a18e0a1206dd405070e464407a834b01b60c148a189fa81b7036c18286bb0c160d546998863130d0d564e48355132d036e0d3857901b60f041a98357137e246c6a583050d7642b47d380ad02c62704277885510be12343f687830eee392433f8109281d0f0636a857924b1036e4e489e7125202b435d80da81eb0e1c68b83791a9605d40d383c1232215ec29985c1070e279449380ad02c6416407a8acb1a1a53321e0c3871a2e15ec42283c106ea33221e0c6bb078126c61bc8d4a878315ec422924902ba14cc93c91032322069c0ba85c1159e50142c884c91af60d4c4d883c1117a1082422c305189e051435890fb1afa0d4c42284e10a660e1c278861102c626c425e840d13fa0b1468c49b182c6313c0a290fb108a13c430887cb071e14cc2bd9191034e448c56581750b82501489f89b125b634349ee941722c535f63e5866a989f05d40d391910af650141c38f7f21de1ac438686ab0d4e35f46bd8353189d35ee6bd838a9afb0c0c85f4d7b8af21f243e58fd91f5e3f1487e871713ce151491689289a3335ec18692a503d234626bdd05505f62afc20440f78a3a1b74896406582c60c0403291a1004a03dc429460b87161f243e68f131fb2208c87e86fb2346265a0bcc57b0b223f7c7bf8d7b078a46349e2817888433414371860a82f305e42108ff69af715ec299859109923dfc87788730dba1aac0b2919c936324a448f8305136135e687290aa9a3314741804c07a4c634646034d558ac24b2a686c0d90af614cc26485910496355488192791a1a463c2fd89009aab463406c93f7278a109c7fb4d4b81fa1a4425692689a6715e40b483591f6e1bcc3588f7f028a3e92691c37f1d29342e93190c70511336e20b8cda91d34a842c186670e561b0c99f94130d4243ac156860911d1328e1bf80ef21d6439c9dd46878b7e173c65146818dc2438434386810dfe41346858f07209512161d583ad090933261c383030a0640249c492788a4314342908cc91fd9343645e83730cb6341678093a10ba930467818f69182133ce1a28d4a99d724a49f389e699d32f747e84cdb8912446221dc64d0162410c91285430875334e0ba837919a53356a088ef527ce335440a81450a8a0ebc7e291750e2d33560568ecd2821334ea47917099a33c0488a4cc98aa2059c8144cc78d9e2762661c04f081932fe8728ed28b8f3e842e384e2997b07040e182a4871b15f41c64c1d97323072657c31b06420bea651cbdd075a476c06c45b781622582238c26d17d9106e24883d3223211c4a07841b0b6d313e19c8f95067d110622080d098730e1c8354c31814e524a60ec3b11d392f3e1c39478958b3b9ca0a49f589421b424f9cc31082927c60ba8379240127a60b389d986fe50324e1c76f01b9135e85b84d69367189c26e43899d2a0e2473f49a18afa128486749919a720e246ad491181de0a923f8cd0d1a62082c5c647ef807a517c066444d888211342b1477d850e2fec1454719850e4fd4145458b8b1645f44f14677897253422d5c6630c461a9229dc711077f181c20a438d896e47b2184d405071a0fbc1df819f0b56248c0d68991070627cc279909b1572121c286850f13d20c2429d8607136516ae1c683ef077e130c4c889f506b251d44f994bf0a1a143c184860713660dcc7278e95189e0abc190910913410c264fa899106b2270c37e886320660c0c18482c31ead12d621492d8871b0fbc1df838d213e429c49189f513b250644e18eed136602ac15992db20b227a406b8491060a4e0425a8118871b0fbc1df838d210a248c4fa89f30de615e496d905913d2035c2d5830523f640f4856885510b613bc91987ed1fb2208c25e940f224a13c44f086750c2219a434f45ab87de067c4d982b30d960d448fd8e46871b0fbc4fa838d13e50efe2d583bf033e27c433b906b138516ae1df819f20710efe0cf81b1077e16ac4e889c3132230e44fa45ab93a22644003892302b227c21dfc3ef077e41444c8819f070627ca1f7c19f13a10efe0cf81b1000e26421c6c9c306ae47ac4338faf0f7e32ba1c1c189035a02a21b2c3bf1ed1067e4bd838d06ca27840cf838302ea0d8c0d4877d0e3206748af89f301ae143c4ec85ab0b5e153c24384c3095a248c4f4841722321fbc3f292030a0a26ca1c1c99106ca27841c6819f0fe2248c05683830e220d0c84f8607082a2764068849707de27a42568c29056247bc4d04383871a26444f98911203615442a7836513c2067c0b49065240627d41c189b292230d944f0838d033e1fc44ec83ef13d22b244fa86f30daa14c48ea86110da51fc60d58051098627cc7cf85af13ea14941b083a1060642b23efcc2d179e043462c47538cc6)) (q (ReplayFast.packedGroup 6 0x62c0d8800709ad063e0318387031606c405480071325062e054815900c60e1c0c580ef031e0e040d0856d098e441c4cd89d906fe4eec42090ea83430e0405480ef0316018c4e2816b0dfa47ac1ab88670f7e0c5411f837f277640d44d1418f831602a4809815900c626d44d4856d220d062e0c580a902b2018c1c3818f098e27642b081731fd6404c65189a6831f0e1c81c89f88317056423d89b881530564054818b034215b441e88151f5e063c88389a91236236c4c3418f8152068441e8813031605641de89151232063c54b84c70cea035ca168916877b20f440e87d1077a0acc63f43bd907a204c0ac8387130a51d40c78a97136e19d406b942d206d06860c5806302b226d4492899301560acc0b483591f523bac29e83bc8317018c0ac8387031615b441e9107102a3ebc0d089a9123627a46ac41a180c62f3a0c5c063070e06dc0ac89b5124a0acc4b38fd3138902a60318387036e062c1e3856d107a20547d7841b015224a48288776815305640d090510152261c65a898488370f1c41e88151f5e15b40c5841b209a05644dc88db132d106e8268928878f062c03189f913261b8482780a88317018c1c381b702b2062c2b6883d102a3ebc1e381cf12510f1e0318387036e3f4c0ac81cf034326e465a89c883170e1c0db8fd313f226d4492907b056652020acc42102b211e42b69107031642344c3418b884211e40ac856d220e018c1c389d90aa2059c2af8171034203bc88889c1078e1c4441e8817104620543f28faf02b215b48838891112a14bc36a82590302060c182814510da029c8de86ed03161ac435b89bf24ee13ac24584170a6a0ebc4de84350e6a235a1e3c38700c627642ad81670aa20dfc0b18597107a20547e28faf10263f642b69107138e06048e1912518f2051435886b90cea192418490eb055a1a7429084eb03ea2b920d0c38700c6108423c81590ada441c4ec855f02ce15441bf8163107a20543ff88130fda224c44b81b7123651349a981a11382035c249846f0836199c822873908d2503c4df80c908be0f1c31c441b88f220f440981590ada441c2108063070e51344e081b726a6035c48d849308de27640b3837f102e208c40a8fc51f5e1fb444888950a5e1b5412c89c71a72264491691c318f20ad437691290d66106a23cc42102b2018ca0c89c48843108441e8817104614bc125838102b21b541b98427068a49d418286671dc21baa213c063070e06c46ad8359060a42b44ca442180c60e1c1c081b102b2264ca3a835919e627da1c0c0631871056621080a9070241440318387031206c44e489f902b2001c494438188420e0441e88151f5e15b4054834502d2199c1258c2a8703018c82689f88153018c1c38189036202a44fb89fb107a41347f583810dc2271c378928a884310841c38427107a20543ff854708f2265c44488870d0218e6839830888f320f440a8faf0ada41ec4e480891f72029c0b588b3116e199c0b1881d0fa2018c1c3866b08f20d4c2c189d90abe158431c80ef11d118e645988b700c60e1c0db8ceb0342181e1e3845e8a8f108477684d7a09a265a213c42100c627e483d899288431084213447b80c64512213c063280a27244fd922b13f110862108063209a265c4fd89f9060a416435d883d20ae035c0788813102a205c2a089ef0fda3f1441192dd0e2a13c44ef86490c221372210c063070e06dc8268fd3132d0efe25684f2877b4f4c3e4438d9d720f2c62c42e59ed6198c0f6c1ed12a10b0e29586b909ad036e83686ea80c7018c06d87870611036e06d830500c60b0a171c6f90a8d036e17282e300c60c2435f852b01b60e1c880838d08f629ba1c6d07b214e254a172c2e505c6018c1848db9209a1c444f380b1077d0b96171871100c60c2483988070fa20c141728db9294610541338c7e85c7018c18490731002216c40387850ae6052c35f8151070e1b2c672834b20ee40f483289fa81b70c1403182c301b6018c184852b0ae6052c35f90731f6636e4880880710021514056878510b6279c81e89f305c6181c83d8a6a85c7419454c40db860a018c06d82c38daa44c418440db860a018c1c383090a5615cc0a586bf20e60b947d98db905c644043fe88071002059c2a18545014e02ac16187ed0f0a216c81e89f301b6528c4e48101070e41ec25b84f281b7071c0a8857d085204042c886cb1cce2e8c64b8afd06960c340d681f9117a058c1ba905901ae0e3406c84272936227c06d8ced0a6e0ef44568420871b10741c64427a0ca2b1a06dd0651579027e3828c49181a1c9462f8263182a307a031c305070e036c68b907b0a6615ec94290072036231487c867b013e018c130c92910c6246a04fc3870af614cc06d901b200e345c942941b0b4e41ec33d88c521f2018c130830d090e027c056857706fe07a421388631f72277c4f7877b07a629a43f686c30d8a503c5ee86bc884f036c2bd901b0a66401c1c38d17250a19ec87c81630b4e121ca0d88c5099216444e08a6918921b0c36283490e3e1c94a0989510c0a093c8254261a26a027e4f38863137d018e0b1941b0a66401c2bd901b0e2213242c881750e0a181c82c837511f6158c95084150622027c21080a3084e170c31c826105da018c29148eda27e2f7a33dc5330af6498c066912311d91806300867a88eb155c23a46df9162) (q (ReplayFast.packedGroup 6 0x2a68c886ef1242458476e81a9090e26544c685790c9a05e4210409f88f601940318259000e262404f89d102a22fac83988070f0a02a47e9834919cd02a600381a702fa02ac48e409f81ea14cc84d82590a660c442bf80071132226c0d3891d0156027c1a4818f1891027e003891d015614cc2c882590e0a02a480385330e0a3c44264857f0b22427ca0d809f257d03d600389d50af21bcc1e086bb0e2e0d4c42f8783100a41cc4e891610af6001c4ea857904b20d440d3891d0156356465a817d02ce26ec0a28f7f238e43ba032c06300ca27e426382c30626067c213834301e90c4e2bf82590a661bbc8b0892902be02ac6248c0701a10b0e27784c682f319343c040ad86424022032c06313f2019426380ad033e03d60a58573139241cc0b58807030e1e144f3818517ae02ac49440ad898e11bc4cb4065898e34944cb406380ca26d40568063058602b4032806301ea27e44e286fd02d20d6c8e088670f7e0c5411f8313078227dc1a38faf02f239fc27a82d10aee05f461889e282f3494474a40f5815a019403189f901ea160c38294a681eb0d040b489f70af20f0435d83531f82215442f824b1fb21e0c93a8335224a06041638675028a4ea493581e90856268a056c45f00cb018c0bc8711082a11ec1a380f500ca109c1a386ef015a162448d40ad8dde0d1c2bf91910b1226fc0568d1b189212844e04065868e15fc21386ef1dba24a403289e70a42346c62489ef0943505433d4065868e19c425884a10e5a277c4f786b100ca40644d340f58afe0d7ca3790030cda03d436686ab26fd03d61a394a30e0a15fc2c885330dde135c125901901ea4f6a290d239125113d68e088691046219c7d7816920c641d404482d10df5135e264860a88f705a40c480071f66345c4e8417980c605e427a42c38f0e067a0bcc4d702d20b0c4db888d111e15e437983c10d761c5c1ad885f13521e0c4029073033e14cc3778919245a06044d781451f4221cc0bc42c388f614840cf86cb02a2052c16191fb20e633943fe83411fb247044e342c3829615cc16145218af614cc377892707820d4c1ad891b0682092c19a82c724f24ee4940828688f705a47d9819f0a6611ec36a8521138e4d448ae877b13da48b45d089e48a4305a47d9819f06824644290447b82d23ecc0cf857b0af211ec29f92a70daa0f047e0835310be216c3c18823245a06044df814521de3dfc7d086ab137a14c403390ad13360c0c804453f82d23ecc0cf834106be05a42bc857b0d763f0442f824b0f060cd40c082c7233514862bd810120363924476867b177a043c62444f580c6135c277c9fb1fce067c37789290a663b7480384ad13ce346c4f744d7800e26ac26b84c6863b0c7419182fa89af05a400389d50af21bcc36a83c10d761c5c428835310aa216c4dd8f131fb2208c89286751dde4ea406b81e90a062202263c00713ad11ee9a8927a878b1b7416390be80cb212c29f406380c6019400389d3132626d477689c502d611e400389d329aa160c264836902c6165c1a388a71156199ca3d94a7239205547248b970e5a1c0c4d181a30d8a1c642ea9413052618146f185e3040a2ef2032c711082a15fc032834708d2265c36a8367236640641cf8303035644c40cf8533213e199c80388a9078911a61b681a9073d019600389d713123bb44dd816b00ca3ecc4e84065800e52bc77689bb06fe1bf40b5858d0a66001c48e909f1a96401c4e789cd0cf6105c2bb922d015a2bac8f1406380c626d403189b7000e26ac4dc898503520db4a63924d0a6210ac4cc8fd308d5018e032846908be264c1b689f9138a27dc379816b00c621543de8fd9224a19d423d830b27a111ee03188551fb2449433a885b10461aec36a857902d61bcc9e189a3215a482c03384ed0c22276c850818b0b1627aa235c36d061611aa234c06508be0d044fc846913ed117e00389d280cb117c032847b130e265c36a899500c6217c4029073033e1bbc48a857b10b6208c3c1816b06ce42ec9168145131a3dfc87785c70d56262c03393a5130511ee0d4914f02ce11bc23ccfb3033d11be0d4916080cb001c4c4800713aa0dfca57800713762474003806310be201483989d10a6615ec264878302d6226444d81630b2242ec9168145139a3dfc87785c710e61b743558f050286019222fc45f1a4a0d044ca899708d31b54379837304960cd4163830f000e0f0435d835d1f821f0c42a8f391fb21cec33a933b2752384c0f492810e31117e003898906e6001c842905925b627544eb891d01ae273c37986d50d763f0442a885b0fda3f64411873b0cea4ea40f4899d0a0610ac03384f109de272c308940f0316273221ad43d1779109e848819e884310e485e441b8dc646ea1e3c15d02e23fb21deccdf07034a0c38341a19c620b546cc418f8b2e2c9c05492631aa9062e334910c82b302ac2db40a981a2160466640638af240fa003c063070e0564054818b0362001c36a84f513262614297856d107a131c8838813102a205c4c189870fda3f643ff882306e607a4213830520e646f437683090d6218440c780d701e6263c1c084e30342262c33a848f11e50e064c6923f19b6262a0d0c4bb0cca1a7a0c7d25d055a262c33a86910e76163c4c74007870e018c0c581b1015205640c78007130a265c26389830dc21c24054838700c6) (ReplayFast.packedGroup 6 0x10e44bb425192fa3924172825101a2312422f892f08cb29b4730826b00824124755445f84a2034462482e51c9210840828ea51aae32242d285a300b612f406880812292010479d8e9d1cc24544513425185ca392420b830f04b2119449b8251203612f42bd8ea50ea6010c62492d9007a13bc6448ac51e9a385449c8e9d240e119c2168f2f1d5a3aac3d886950502117c15d40438aee10bc75580431d390946232825905ca392420b830f0a8e312496c803d0fde322406681f904a22fcc70a454788ca24dc1728417087212c612580a704820a1401a92f11d3911961728e4908423a9425e84651c92108475284bd04b20b9420b80a7020a322402d824b1c2a0a2c142808f0d2e01047568083263607e411187a91bc61d440f142e59c922ef417280d11892043c49b892f14da39841358eab0bea18ec339909f126a10e479a84b085cb2ef472484170b1a3124172901b097a3a9421089370a8e13be128827b019a3aac02484ee8b1f391459e920685cb09647248417061e0b94644810900a64194125893f1c2a481c04987ab1e5e1dbc3d880dd057a0d64a3942e59c92163c25680d9082e02540668009001e011c07f8dbd049627c41bc820f050e1c34172896c8b1f3b7475283cb08423a7449b89350762248a2c6cbbd1c92105c087858b8052090612c830f0496385404782411e6e02ca2c4c0a71d560a3c21984e48af31b5406d4577886210cc752857387f63a722a3c37324e914fe17685228a43092c20b44399dba10e475244f1886213c227ec29b191113d60468103016513c6088893689df10b474e44ed9e8e3cbc90382410486322400285b50c66079c8618eac89cb3cd474e44d79d5a378c3168df08943439474e44719e5e1f4a21dc1271cc110e6218842f0875105e20b897d0942355c0d48e4909ae10e40cc8e95280a25cc4c0835712e110e66448471126224cc64f8439127d135e7248d570352406c25e854f1d4a3e74210893f126210e449944718212041423844c789a601aa258c69b08f512969748de28943069c6ab447ba88a3a9a238cbbd08cb527c624443986ae348a20bc46508e225f421c8d1716be2d8ca02897308f225c40b68977130225e44bd86fd09fa105c3744479a22203cc348883f0a9a142c84b447188ca280c500940508df50645084465a3a225ac4c0858912e11086089810d022a108222fcea7042236f221ac20703f6081475384351b7910ee75583c91d3910e60d68d5688570d5c4a144278aea31e2210cc8924e231221e0cf3726350ebe05580b112c50dee36a86f30b4106162b986f5100e20043c2885b030a15148f44315829a1b3c9e743139a562fb41338cfe84df1afc67241c79aa611c467f4187807a448406540f589863b72054c58124c5027e25b86a480cb08146bb4063830e03d4054809f00ca018c4e294d506ce18c44c9418781ea02a402881c7015203d404f806500c609644fb818710be1e0c4029073033e0c4c4f1858104de43948e2830b210e4aec27543138f9e51c44c9426f80ca027c4fb818710aa3f648928675015203d43e7899302d21bcc2bc81c70b1a018c25289eb097609bc181830b215a268c27681c9101611946da426f815247140e3c0a901ea0d7c04f806500c609644fb86bb1f82215442f885d1fb220143d79073033e0c4c0e38303061642b429288a0838f071c892867504b20c544f180b10c9a09bc11f82a703d24f0c0eb92bb18750c5687291250cea12ec18a90310d3e3d5431181d6862b4aa493f93b3271221ca189c0a9013e01944fb80f50f9e264c0b486f300c60c4c82189e286271aec7e0885f100a41cc0cf88551fb2449433a885b10461e0c37986d509760c4c181909d09e10c4e3e7899302d215e418980a7030a05147d089db0a62019c36987bb13450c4e1af8313064240244d193c3039236ca189cd65054e07a49e142c38b7a52e20c3c6bb1f8105f637188d881eb027c0318259124a02ac07a80d102fa06240d78bf482fb018c12c80f501a2027c4f18925015602a44c9817d058602a40318313033e0dec0c34313813e02a403182590b060c520bec09f01ea278c054806500c627dc49286f3244a217c3f4850513d6201442a8fd9015644948398675033e489442f87830c9a15dc21d904302fa0ebc21c8145090e1fac8bf85350a9a139207ac09f0152019403180f5124a06240d78a7f13ee3f5c65889c481eb027c4c9809f124a03d44fb85850152018c12c8313062b0c541b48fe3249a158423589a303920ac49b58d98862b0d8c7e74313813e249407a89f700c602ac054815f1fae161412c866518921f8c8df40f580ca018c055809f01521aec7e0885f100a41cc0cf86bb1f82217c3c188550fda15e445388ab030605f48fb81670a8605144e28fa113b6403482c89eb01ae526a054c45f013f018c04f80a901ea0c540cf8151084e052c189815f07e503d68c8819f02a2109c0a5815f193102a607a80a882f318448b740f581ea05e412c86ef01a2248412c8d7922c231246068397187a30b416e8c95108a31820bcc169232211e2054c17901510c5612c86ef22c2248406882c382be31220bcc57f02f2067c0a8814b05864354189c259124203445f242c382f2109c0c7c15f23fd05e612c85330dde4584a4e815f122a02ac8039290815302a407ac6cb02a2067c0a591fb19ed)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12647c846ed807a1bac0fc81fb0106017c6f146eba4261e447a38f2f28a63e146f18c8904564d7a374cdbd1c9200f42cc81290dd64ec437446eb8b3204a413d86e99c2a188434d8ea70bb6084437483e107f64c6474e88290f26484a374c69b1d4e08442628f9b08c63a7476a88cd24251b8e5de8e9d288a1b4e01785d91c8a490498c46819b7a176c5de80531c92083c0168e9d288a391459287570ebe23547a388111fba4c64318cde3052a3ab2300c3e1041e00b434a86271d5a266413d8e1525de0aec00293028b1f1e44002827b1e5e163a26bc5db041e18c2201cdbd0bb62ef4724820f005a1a5c756849f1d3a511498c8827105220b47a387930eba06e472288d50d0232221fac1f9007a2d845b281292856385426b8ea7040e086c6f18e7f00be017404183f508062e2a26bc62f0252101437084c526be017c34c84631912378c7568b39277e18021ecc59903ca1a947528eab259208c474e842d0d422524249869115210796724803d1d5604a49788e9d0bbe50ac70a91bf07b20f8420286d31d4e322459c81e50f523cbc6f1882b0f62017c98c82b91f623ab414f838887b304a475584c508c60f64644887f04621b8434c805f09ad1b8601e812926691b7e216889e8db33cd42388e9d005e4b8c5ec46d39d563a9c2eb8047012a047c06782731c2a18bc35e8de305421a7235ec5ff0c3220443d146b7823e4a5235ac04723f250ac70a46b3a4a642243004681a4a619ee1498de28cf3494c6f1806102120aea2daceab1d4a2f6474e87730d4916ce15d87b50f6220ac79782450b6616d430c415780521d9c3ae8157016519b601484f5280e3912305c75d0166001403641bd9c2a06f4047860b0ad21a5c75686330bfa4c6c33c87a910563cac4109319076e1b6410d86b51099010e7248c491d4a044c336825914da4bd475386a300860a6c0468c888cdb10bc08980350c2a02f42d985d90ec23a9c797945d25be3852302c3e10aee177c632826b0b4a1f6c30a860b020a20dc752808f1912181470a466b9d5a13f470a463996ea0844318c79910224c64310c6971d59185601a8113085e46dc05e460b806a52241da4605880a0a6c7538d0d1d59171e10e882b0eb64c640368e451d5a16de02a85ada18632222d2c03504d610cc6328f2d0179168e6248e49021e00d46de8e61041e06e45928797000a4ca22d0c29b1d59163e98d8e148b1b02347ee80591bdd162e091808288cb00d407584650eca1d847958f2f0b163a9c2ec83e30769162e34a945d1d5a151e70a808f263514866de81b916ea07e40fd8ea71bc617a489c44b1a6363ab2232c11301d602f220bceab0bbe392413580350056166426283d919123db43b48755200a1a4475643d98082016c949823101050cf60968d5684a33a94014810f04d6177c21980bd0eca1da479587551bb6401475382418d323ab20abc0051ae9055610e810f15aa385401483e70bb24c64570882d1bc61d74a1a806185263222021c3e3085e176497c402b882e094401588c9149e231c0218e4900c2055403e807700f6046c50d8f6902ae19146de82111d4e188434a84aa82af13047528eab09ba10b49648e9c82ab094403084c11c92010c01588c71192105c5de81570482189c91186a307a217cc024889d0c6a0f5c1ec85d51e023da40aa867304f64dd4165833c8483286c322820f1b79055e5de825100c213047528e49008600ac5278eab136613742168a1b1d3a083c02483fd07e245b46de4061808600ac4638a4f1192094420b8a47048204a408d803d1d4a4dcc30a8465234e3a741f18ea70bd21a54780883f0dbe018443c827b1ed60b2c0ab44659d4a3aac352842d08c9127e2f9915884832ef412880430056291c120847187d20f9475384658ee63a72172cc89055f04746ab424188be3a92021c02b149e09446248043048201f450d8e4909823a942178e9d25923a9c1088f451b7909060218c490056293c1288101082e1304752842f1d3a090451490e51cc109062c58bbc8087312401580431c9209042328a28848309440158a4f01d63a9408084b1082d03ae218842f1d563e6c74e40438056291c6248bbd05ca28a47248e6104d63cd47558e9d288a0f94753869b1d4900ae1288101082e0c3c2618edd1d4a090425f92310086049c08e8e49177a322402982af26b6339c2388e1524ea03ac756829f1bc6081401591f91d4e1a54755447184a209049188043024e2ef41578e4901320e140698dbd0092083c911896c855f090412892310086049c5de8e49082e130c76e875301863d3474e9223081a14842a3877c80870944120923103560f842618ea51dba0404624847100fa04840218e491912127c51b8a17011a1fdc1578763017111c662482510482427c2618101082e0c3c5de802905ca3924098858d1c2a28bc04780b308e21d822c6c29b0d421a8c12a84398bd219ca172c58d1891090612882e5177a13bc12884c31dba0b945de91171d3a3a94624843914860f8c753824114464bd4730424184a2130c76e82e5177a445c74e8c49006a0902172c25109863a9476e82e518920f2c74e83e512e9151e2618ea507ca00bc080830f04b209ec1408e151b7a083c2c78b251912001402a811d25de378c2d68ead053e49d2172c25109860b92277c1271aad117e0958d5684830404120841685cb) (ReplayFast.packedGroup 6 0x3c40928dbd02ae3a9402e8c491cc200cc0738e9d25923e6c75383e116ea084492387970f323ab43b388111eda08042d640e79b7a00cc21081250bce10bc30a80bd07c21d943ca852080bb39240ab8ea5084236f4078812500564b6401e8c8900ba3a9c2ed821105ca0f841bb80d101a601f4073848e86ef096413d8e1501260aec3da87b110563cbc7ed861885cb3a9475380f1024a00ac7cd8e9d07c6290c8e9890480bb03c40ab8ea51b7a3924092802b09de017406841579b7a3924078812500561ba4624815707c2101475385db0c71055e6de802b01e204943748c490066398472485991f363a7429087970f261a6c3b387b31d4e3db41088c890246355c15c8387036d03c65de812500563924078815718920b94752841708e23a9c206821d0752459c29a8fc708220f5c20183d906ee18ec5174403882e0f840878259080511c65de80f102ae31241728ea5082e04942388627255111c65de80f102ae3124724810f0052049412c827504a238543b0808f1e5e4c6c37644179e6a3a7421783e514850b965de8e4901e2055c62483d51d4e049417286971d5a055425042e5821e00a4092825904ea094470a8761011e3cbc34b84b084a3096413a80b3011e38520abc0f11c922ef409283850502011c3228e1525862e74644815704a23a94172840d113a459c1eb83d907fb18d435143d98bea06fc315867286ef288c2458a2485cb1a541128ead1bc618cc23386b284a303c4092828108be03420abc0f1024a0a0402380d3013603445de802b08be3a942388a4322222412078ce49177a2d845b28dbd041e094408080f107c20b947528377189239842d181571d3a1e5c5ba92f31d4e17941fe83f11d5e3bf4673944705b639fc175853e86ef2ef412880f105ca0f846de8e4906ee3a9c206804907b2096487488d487b3083c01683d919910dde1728ea51c9236f410781250056105c12c88d516a621e458292c301320094024922306ee123e50b848b1431105e08086011b790f663cb875d0e690b961f081011c9236f4107802d024a0b946248e610b463a741fc8ea70bb62dd42e387970eca182a172ce491b7a083c016811f191239143ab87590ebe3d1c3c988110d363a9c2ed8cc91fba4c6431888d481e309440808bbd1c9236f410782e51d4a0f646248e61026203c475383e916ea055c3cb40f19cc231240808e491b7a083c078840382ae1edc15d40f1824a17a4080820f005a00ac24a848f07ca22fc4608a17017a288c5258e9d0ece196433380f10c3a422c3db868d14a2281c67382e105823f2452943d985ca3a945de802b08e2290c48291d305ca3a945de84710056290c4828e491b7a083c50a82510202049434a8ead07b223543128f8c87b3049424f8e9d041e28840dc858f16490b961288bbd1c9236f4016812505ca312473083d51d4e105c5ba43d58d360492172c101093e047c644869b0d023a9a128cbbd1c9236f4107812504a23124730810f125e24b41ea83e10b463a741728ea502ae1e5c5ba86271d4d0b961f083f905c90f5601589370ad204943248935092a14b4752859b102a1a6c33387e51f8a3a9c49e83e709b109466de8e49177a049401580d104b209441f083d91d4a108449b848b12720f543008b2c87b336f4724869b05cb3a9c26b8cc884a339245de812504a23a9421084711269094634d84031d4d04961728c491d5600ac724826b024a3a9421886a10d4a09449648e9d0bbe18542478691149509461728c491d56392413581251d4a10c4511828f0d4a17bc35083d902022ef40988029054202f46f18765040a3cac50b8bd903a2189c1e68e9c824b0f64092833d1779049624383d902020b946248eab1c9209ac278825107c2169474e83f91d4e0874092866d191109461728c491d56094427244f1989200a47558e4904d636f4107947d082f1e5c3b384f5191204960928d5687b339241728c491d560f647528421086224da1ecc3d9177a39241728c491d5613c414792f11d3a181420b44f187b22ef41728c491d563924135802b0b3224bc5118105086615dc6448e9d098a4b2494943d985ca31247558e4904d600a408784f1126e24bc75284330b120a2c74e83e107f23a9c2eb821d15c2378c14a869c85cb0b9427782e525b200f47248eab0056166406880cd0132026c14383d907ea3a9421089370916443c49c42e59c923aac5de85b5070a011c70a91bf0cf21b64753821d23f20b9236cc5b5008e1b640fc943a8db33aac7248bbd0b6a0e1470a91bf008e19e422f8ea5020247e464486a10542378c02a86d905760f843da87b10eb63cbc0368003164519e60158599019a022c04a8c890212014c59c87ab1e5e1dbc3d880dd03120af41c38c448b6b2ef47248eab1b7a00b410782690f1e1e5c3ed875d0cf2117c72485b507c21cd672282e48cf32ef47558e491b7a09a4107878f0f3220443cb875d0fb600b40688287013203340248e9d17b23a9433c8ead0d323a9ca2282011c8a16b2384c2a1191119e65de8269041e1e3c3c987b30f223d1c33c470380c2378a37dce491c2a235498546f98bb617fc100882710523d1c3c981e700023b1a37ad31b00063b1a02ec27b1c2a09649648e9d00ba1bb634a8eac80bb00f45b08b650dda0f841fb84070dea07e410681fb1cfe378c179805d0a451bd6909889f0f26)) (q (ReplayFast.packedGroup 6 0x18142b9407f9d563a9c214807f05ca04a42eb8e49085206f46f182070bfe055c70a8273067a08b44cc433d84e60a6407841bd8082017c11184b3010501fe7558ea71c923ab403f8de305ca081c68681bd106101fe094804100be088c03f42e584b2228c8df405b80b6162a128c4bb01050906021943d01b9082e08980331f022dd2100ce1502af18bc075d1050f4503767558e4901ba3a940158dbd04d2178421480eb1bc607ec0928ead02aa322414d8e150c5e194441888351e5e1e54591800311150556086841305763d24972412583f609a42f0932f106220d47a38795261a000444540eb9d5639246de82690bc200ac21480eb05420a546448e150c5e3c6459c40eb8d4203767558e491b7a00ac21480dd18920a3c0758de3024a3a9c1088f230c5a18bc75682951c2903ae0198e4904d21784015842903f6222c3c887970f323cbc3b38755225603aa092c043080a36f4724826900be08ac4cc820d1cfe0ba4962944681d73db4997866a81bb3aac7248dbd04d21784021802b0852112474e803b01ba3a9c108888b11d61e6426887550ca61c4435c919e81bb36f401d8eab1c9209a42f080b51bc607ec44587910f323d1c7978755265e3ab406e8e151646001498740dd85364c4c64440b580be08ac37040439c9200ac2148bbd0086037409280eb1d4a04540aa8c49145e055c753821d07d202d4644829307ba378a05ac029011a50d4a0380b482af2ef40158e4900860374092825901d63a940aa8c49005228bc08a8429185e378c02a820502ae3ab414d8c89011a02d427b876482af081402a802b02aa312401481150852494c3ce87a11e8e1d8c3ae87b1016a35d415f808d07ca322474e82971e4a08bc1c44155822a10a422986451d3a07e41f2815719ba3a9a075c6210056113c62484471d3a0554075412581ba010c5de8e49005610a40928ea5022a08046248029017a1d943b087510eb63cbc10582411d4e08741f48d750cda16da120c0dd0056010c7248bbd024a0804624802908523a9408a80bd0eca1d443b08f2f0d2a082e6248bbd1c923ab49298de30a8e3ab47248bbd1d4a045413a8293191204c48c58467129508065de81251d4a0454015842908a60a043228e9d07ca055c2068a2082af00bc0fc82251bc6015403687570eb23d1c3eb83b50b62079a092c02b0852111c2278e9d189200bc08780bd0eca3cac6ed80eb8d363a9a06ec043177a392401584291d560374624802904d6043c05e87650ec21da43a88f2f0eaa44ac70a80eb0d4231241358029005610a408780bd0ed21d543b087650ea23cbc8958e1525ca0a546f18205262213f2075c42904d603ac756829b1912014c14a8de3040a0782075d32f24a634342ef8de31d4e3a74304822507f2514206eceab00862ef472480dd04b246fc0928ea501d60a546f194c31d4e06ec97e820a81d72ef40928ea5022a00ac2148ead0c5a03ac79281f902ae3a9c2eb83e92632209c4168f470ff2494ca32870282af07e408a8849044a378c92986b31e8e119c3d88c89057e0a5c1c44125977a00ac21484491d3a03ac75682951bc634d4a618ea681d73a742ef8bbd005610a4a618ea7043a51146ed80e7a0e24c6206ec0eb01ba1a94a61804281bb39245de80eb1d4a045475580430056031c1398e150d421a940738c8900a62ce404991f90f563cbc102876f0f621a3c6f180dd057a24fc14f906081cf010c5de8e490542378c102892d045e0a8c07340eb9d56010c5de8e49005610a42248e9d0bbe03aca618ea7043a51147b98dda81e339241c4839b135503ae01584491d3a177c0218bbd085209cc70a862f01d63a9c3ec8dda81d7010c0158e49177a017412040e79c920e241cd893280bb112474e85df08524cbc41888351e8e3cac9298ddb1bc63a9c1128bfa80872ef4724802b085236f4016820f008601746248e61021e02f43b387b71ce101767248dbd041e00b4214844f08a63a9474e81150bce0f9444f83b511aa1f743af8e4500da322402a867a808700ac2148e491d5636f42f08269177a00b4107888b0f321d549978ead0f223cbc7a3805d1912014c59c80431c2901766de8e4904d22ef4107802d11161e447a382a11d6e378a021c29503c2378a015c0f1024a00ac724805d0bea010402180e71d4a1084075815703b601f449b848b0d461a4449c415780ba055c07380f1024a03ac1f08c491c92010c7538ea50842010412c82751c2a023c2d981f927b503ae0ab8c4901ce3a940218ea700ba03c479a80eb1d3a0f8c521415781ce010c02e80f1024a0a0432282e500fa0342073c0431d4e03c402e8041024a17d49788e9d0bb2055c1f080e70d2e076c75681f9044617f430c8de3104e06f67a381e281cf055c1f080f100ba4bc474e812501ce312401a80431d4e17641d384871c9200ac12c82750379055e078833d024a01742fa81570d2e3ab472480f10082076c1118de300863a9c11681f901ce31240158599098a118c1008ad50b1a385464492d3052e0e24499420181e20174020812501ce31247248105228232220abc12501e201740738c4904ea3854047825925e23a7401a80431d4e00ac2cc86971d5a4c6c3d587ad0ece1f1c1288ed50202118c26240e7850204a4068404380ba3924078812525ea4b2412c82811d3a31241ea8ea500860f84232405d9c92) (ReplayFast.packedGroup 6 0x1c0fc8059085a36f41188bbd02123cfc15f442d8002001c13485e105721ed43d987950ea220bc97b81b926222ef474e92e508524b22209c22d25a50ed6642825f18e50b06093923c84033d4492941e5808e2c9c0a6890682ab026413991e080bf0f3472040038006378a017c10925d9000e7248eab00063a9c352869d0bfe081c017805f00e23124135899905160a6c8158c8880e301fc0f2405f9c92081c7558001000e36f41348999050e0a6c644805b9e823f72017ce4900063a9c1038eab0bae17fc3528bbd00b6017c08084dd09763cd474e9445005d017e0018ea70d4a17fc724820700b62ef402a8eab0002001c02f8c49021e09ac16087b50ea2436202fce491d4e081c75585d70bfe1a9402f83e1096618641c288111c2a46fc209405f808e392475382071d56175c2ff805f1912461435b825904e610a4100405f840e01c435a405b977a3aac2eb8e490002001c6de8269005a33244cc90f50f320a3c08488111912186458c9444800739247558001000e10d421f8003177a016c301869907fe3a9474e842d02aa32247558e49087e1a64752860307fe3a74a1e89991d5636f414786df07c24d7a02dceab1c9210fc4cc8001000e1a847568405276e322402d935f00820a3a001c43f133201540de8ead0d323a9408a82c10f6a1ec43ca875b1e5e1e3c6de83b507c2017c0368c49000609cc5918e14887f0964135826918922b8c6de4435886a3922017c02f15c106ee7a081ba885f096406544218aa245da20bc1b71aad104e31787a28807100c74c83e9176d100e1f183e517750fe61fc8d9d05a232821fcc2cf05b6333a11dc223044208ea1e6c10b18ed09061e6824087bb16042f643d9a1fe068a1eac2990db500e67958038847708ec1cd43cd822a043c62043c186021b745ee43b58c0617bc314438998de31f416a8c62817b02f45dc810d17090dde0b282fc867b27d42858ba084832df40898bc0841704546a741e396ba2d642698af8837b3d0492940f181e22eec10c8e7a81e3087410d8bb281db182417882f301d9039e1f083cc81c30f9c36940bd822a042464140b9823a0e8a045c1c31e0250a2041c7650ea206ea038c429089234d474e405f87c23cac3ad8c651aea3a741fc8ea4808717f45de842908a63a74a2285d91ede376a01dc0530216037a015d47f1cfd000601584291c92010c041808b1d4a00ec03880410bea017c75380b904b2076c0fc8223045a378c0008e9d08a631245178113053632247ee8f470f620afc14c8388800317fc2ec83e3000102e6724808b1d4a017c75380710076020c021802b085202f4624811301c2385404780b90ec21d9c79787b70fa60aec103821b1bc639fc14f82e91cd103862fa804104ea0a6c0ed8c890446129205ec42908a6191474e81f9044617641f18de30bfe000630c882710523d1c3eb81e700020ed2038c03b01163a94041802b1b7a017c75380bd1cc2235414a829b08a6378c6448e9d07c601c205ecdbd1c92017c753821101163a94041802b0852038202fc0830d2a00ee0458ea50106010c01588b1017a096401d92f50d4500ee12c8ead1c9210a45b08b651b7a398446a84531d3a00ec2f3805f1d4e08441f180e70769017e22a84451f1a0cb402f88d10559017e2f481c300be0a4c07840bd81163ab405e86a301163a9404180431c9200ac214945d25ea3854140863318924b7c089808f03c61eaa05ec08b1d4a020c724802b085236f405e8ea7042203861058c4908a635c474e40bd9b7a022c7528e491d5a02f4644810d01c251846f140e181163a947248dbd017a322408680830bd23ab407086fb055608341778e7e81c3010c02f81c11d5a3924644808b1d4a119c08688b1010600ac21482911d2a03c4624808d01721d843b3876b103e1edc070867d06b20af2078c03d1f1a3da425540bd81163a947248ead0106010c0158429037a378c0fd80bd1892114c0788e9d1c2a227c1f086ea817b00cc0898f1d017903c613d8999052e08cc07841bd811622c47568083008600ac2148b6116ca0a4c70a81bd189200cc12041bd8456070401e809526be05941fb84070a46195c36e92cc8117010c0de80830082022c172c2592765022e0418621010606f42fa8043008200ac2278c49088e3a7401a844b087e39242148b6116ca090470a863b04ea076c0fc822d01e20cb412b82970116322408292ea8483023c1e080ba837b020c015844f1892111c74e80351c9210a46de8e610bce06f43b287951e564b1c29041bd84823ab4041802b089e398462484471d3a00d472484291eda02ec644808f03790906041802b089e39846de8c49088e3a7401a8e4908520904753821116ea17f43c887971e8e1d9c7b680bb191200140478e1503ce19ea120c0830056113c7308dbd1892111c74e80350086392421484050a421e443cb8f470ece3db405d8c89000a023c70a82931bc607ec98641e38ece02e20dec29b1c29020e12080830d4903764688c8881073aac1208ea70bae392406e8043005610a403f8c4904d606f40418ead03c6378c10385ff02ae385414d8c8904a3041497441e38082017c111825081073aac015804301ba090403f8c49037a39241358ea70852343441888371e8e1d9c0418de3040e078a041c041005610a402f822300b6020c6448101011a02e20dec0431c92))) (q (q (ReplayFast.packedGroup 6 0x3a94233806d01be0f841f2808d1d3a3124229915883cf04240298001000e000c34b86951d4a3a9c1f4806d0eba1edc15f41bd9c922ef40008007000607e40de82011d5a079c080810f022a3124752844f1632034434d8e9d04b209ec1408ea70bb2385403f8dbc83cf010c0de8bbd03ce09147534201837a0a8402141bd83f239240218bbd0002001c0018c89021206f475382011d5a1a8c3718447057e08ec3da87950eb60a8c6de802d16ea391462482b787c2127a151c04f209108066448e49021208040dec1f900061a540de8eac84c739240018e150df62b543228c48848b392410e8001000e0a4c14e82bf07361ed411087951b7a2354664423b9c9200040038e150df6024c15b822104b228bca6283a284033924753821d0002001c14a823b11aa36f441c8cc883cf010c114829d073506f6112822907360a4437d40439bc62ef400080070006392410282011d4e079c75686a324a606f47a382590f620afc0878c491aae010ca6241e79bc62ef472482011d4e17fc10280550002001c00186971d4a04545698c89048a079a100c2050002001c00186950d363ab41008ea483cf3d6c0f34245853623549078a2e80db000c6ba806d189200b43228dbc848309645de8c491cc250d479294448403045410040ed880603b20cdc5b9033508363eb87b283bb0bc45c541bb8a1a45920cdc5c30ce500be017849509162a7a078c69301b2070c1ea40ed9d3e2ee41f38e96817303b405c80f082bb01040ee412582ba066a076c0ed179503c663b81071c8103b6612810d1881037623b80a28173044c0828c82816b0de415640618132407a02fcbdb187e134c623405d8406081c73d405b84822eac61281111c8100be55084891555000e00181e9000600bc14a8003005e01847558003005e016c7248ead0002001c02f8273189201747a28e9c80bf3924000800705263c946448e9d00be01762ef826b020a40147a482bc80b7016c0f4800280b736f47558e4904d200bc001805b13320a3c7558e490bc209a414a8001000e017202dc05b1b7a392414a820f04222ef47538291073e1a84038c4052191016e6de8eab1c9209a414a8001000e26ac1478eab1c9209a42f08001000e016c02ec69d0d420a4c56580b519123a745de81092475016e724820f04222ef475380b50d4100be001805b00ba07e4038822304422ef41cd802f053a3222038c05d03f2016c7558e150002001c0018dbd04c61784724807f00e23ab203fc2b90f6a1ec43ca8f2f0de901c60388227053e0e6a038c1f9177a00bc384405da37e392402e805b1c2a00040038eab000602e4145807f0516392434e86a100e202d473f839b177a0a7410c802f191102e67248eab0c5e00040038f251d3a177c05c82a119122ce43a787ad1e5e31243aa87b10ca20af4214810101a102e67928e9d1d561a74571874f1891017602d8eab1c2a000c6de82631c920a1c4cc820d1cfe0d9c1748e69066a26a202dc00303d2385400080071d56000c02d8e49237e26ac145805d00ff0a846448b391e5e1ec415c82bd021204345de8ea50d3201fc1fa405d80b6000400391bf13560a2c70a800300ba39fc038cb6516c21a7435085ef01d9017675680471c923aac001869d0d4202d45de821900ba47e422f92991911017e95c8c4880b700040038e151d5636f41318287135501660788e431c66087c5d54005817a017c5d54003800607e40008eab1bc6001c0388e49000a02e4624826b00b23a9c02d8c8901ba104c21a40599d56392462481f900b2322406e822f25a503767558e49189209ac000800706e236f202cc26b0002001c0fc80591e7e3d7a05cce490002001c6f18eab03f202e475380dd191204940dd81550236105a0ddcea71bc607e46de8239023600f437c83e1228104960fc8de31c923a9c06e8c8904b209a44688dbd177a293425040dd8002001c569805b0212043412c8bbd11463a9205cceab1c9207e42168c89017236f421f8bbd04664b4a05cc155045e02e2002ce490002001c755800303f238548df862f000a31247b092bc800b46fc70a8e490002001c6f18eab000607e40028ea70bfe175c0dd805b02ae2ef425a8c88800b00141438de31c9246fc0388001000e000c0fc8231045e2ef41cd802f037a32241518eac800b46fc7248001000e378c00181f9000a3a9c0dd805b01ba2ef2002d1bf1c2a39246f18eab000618bc000800703f20ae421687b50f621ecc64487950ea23cbc41788d1012a09145de80050f1e079c6de92e5008e10a406940719bc63aac00181f9024a3a9c2ff8e4900e231241358001000e4c9a21ac251191200040038417886a2ef2038c125000607e4232841700e21a9220bc465024a3a9c7558e490002001c6f1800303f236f4134805b1912046c20b4465824a3a9c7248001000e378c00181f9177a08e40dd815502022b4c644829b0d3906ee7248001000e46fc0dd402f9c9200040038eab1c2a46fc317802e824b00040038e491bc63aac0928c4904d6000c0fc89ab051e08c45de81bd1d5a0a2c34c8d57165e06da092c0031c92378c755842d191204941188bbd00aa1194157815488cb3924000800703f246fc79f82b8824b3aac6f18e49085a3224000800703f236f413489ab050e10fc5de92d908520a6c0928eac887f09a40008007086b06f42d0442d8002) (ReplayFast.packedGroup 6 0x11a600b846888eb154c23a43a3802e0e8a215c19f085512c600b85f68957005c47a449f88a6127a252c5d30d0d128665e85c0893b32f4674449184b24c82242c4851535123e6ea8bf688ef15ec87744718e1e46d222fc56d08be2472237c16b0ada20f440a89d91f5e157c53e81831a5a2732233c813102a3f647d794a10e790f564e383d51ffe25fa22fc52f231232d2210c669018e12ec210443f9192001c47144379422001c53d443584b22fa49eb87e0882b325428d92ae87a7190c3e08b9a876729dc0038a0c872b06c46ad438f8936126454e438b83124ffa1b5cef3104901be0378d6a83771a3c1b792450d1e0dac1b787490db6153c0dd437d84ce34221bdcc3d1c7a09ac748434d8c9a3172036c3b10ade01b2130cd61086635aa00bd405002d08ee76e819e84033ef41e486a481eb0dcc19f401780d6005a036c3d310b1005e07a806d002e057c1f98912802f03d403680170dde244a00bc0f500da005c4898981035608ec4bf40f580da005c1bd820101ea15fc25f8d17130225cc36a830512ee09841ac8fcb0a8a1bdc35f897a84c328148138a0a81eb005c036837b040225fc07a8973086a2602100c937125624fc49983590daa0804182893d0afe13cc243834d04c23f2c1c589230e0a151429e85410f961bdc3f286b122064e14395437b80da52bc489423b870e28ec35c823b0de63e9c001885506063f64a4a911c80db01ac036837b22c206a41be83411dba25ac256898112e250744bc437d802e0404036837b01a20df41c7857b0a663b7425e896f0c9a02bc62f918f108a4afa1c7d16102be25fa1bdc06d002e0e3c1bd871106860d1c2bf815f213643dc20a819f23fa149424380af0ade1afc1d9907302fe200c2a1816b0fce0e5421b43b392ea0ec48cc8ab912f10dee035898100da067c1c7806d070e14ac2b786cb12fe1bcc00186b90e2e0dec42a885f0c223f643f48805224a13ec26a86750bfa0ecc72d821b0c321a8c8ea8811097a29143dc85051f850e3e035837d802e25da1bac52b048901b6151800700da2604a0c897080db0a8c1ba837d0e22001c080806d136225e21bec375000e25fc1a28981060a001c080801701a21054159838f0f9a208c21f8a4b2836408c4f04375802e0dd41be8711068a1054159845f08cb001c4c0445f860a14c438283e10daa15e422f86b10a663c4495f445f800e25dc4bd8305204d0df600b8375000e11744c0853106fa15d4122445d800e25fa1bac0070202005c1ba8711068a105406882b3213e290c21fc0af18590dd623180d90202005c165915f203612f40d6857b06fa123421f86cb097a406c2a8854f0a9614dc2c8816306ea22f4868948f1ed61d4c29c443f86fa001c08080d118b202bc4b7437d800e25da165c00712e9005e00b922f034e06ac25c8edd0596001c184878713110b2e00b922f034e06ac25c8edd12d625cc4bd86bf069a2604165942112e10d361828359109e408a165c017059619da197ca57000e2ab20c7ca79000e283a00bc0170d220cf206dd1d100d5005e00b80db23fe0e4c803850d0e91036e0358017122625e40c78ee312ea12444bf9007096e14cc0cf86b90d963afa00bc0170afa3b8c8038665096e14cc06d841d08b9036e00b90070a6615f406d83ef12e60cbc90a89ba865f0fbc332946f135634f448e40db800e47fc00b84b7065e401c2868ee301b625c4489897512f212441a68ff113010d361ab837f1d61036e00391ff096e0cbc80385250a1a1994388857d28de0df4382841520de1ac44c089130daa0acc18280da859714348174017802e47fc8038fef0359005e00b82a280d716640314017800e26041a591ff035a05d47718007096e005c4bf90070a1e3b7486e857d06a219a403585ab08ba1a842ae83790496523c19f834d17ba0b2c669406b860a0c34001806b17690d3633480c908b63ccc4804017a00e143c8ff81ad096e3b7486e857d1dc610fc1a68669226e1174040855f002a005c965443f82ea0d4433491370102005400b9092847715c411d4435800e25ec1828002885b11bc500442b94ea001c5054417929e001c4984413928a001c495440594e2001c502440392aa001c49a43f5a772402210bcb8d1a62085c67d40698dfa01a2131c26312890fa64dd835b13110f564e3835b13290e0e367914e82c349340b04371870e01b215bc35908550a8e2cc806312e5098e1ad894e848b1bcc36a9383202909067e9834a847715d44f04201800e51d449541e7800e25fc4c0947512d506f6086811316e5037e0888bc8811b16a428f8d9480db001c4bf838312d5010e4c0902112f5000e2b886b90a5641a2000c043177a000400380031c9206f4036820f043a36f475386450c121a5434d8c491d5a3a9402d808d19120a4c70a8a2f0c661e9c96f408d8bea001c029808d08ce037c3b8876b0ff61ec415e80b1093a01fe1f0862880db06f47248043177a0004003800300da32241508ead03ce0404087811518923a94227864501a21a6c6de825904f63a9c2ed807f1c29079e1508ead1c920004003800305260a7470a839b15aa0afc1748c490f62483c73488d509d901b60de8e49177a000400380030212079c7568263057e1ed43d887950eb61dac0368ea70dc6191c1008dbd005a332472282b70481080613a8f2480db014c00185e90d36)) (q (ReplayFast.packedGroup 6 0x4fec044826b063b09946fa420f86be0e6c25a932d06be4744004831d08da105423594c5041d11b62b587110c9211b4286850f0a4a32bc47883d3102a049c7e28c37042631e4549446d908a22f456784bf07a63ff408e84e90be6128218ec4b506be47443888009097607dc235820f8d42269c33a820e83ef13240fb85090a1a143c9e3831d195e0c9423641f78cae19842c084bb29222b3c26c80c1018a114c0fb81651fea533c17d918d157e46e226cc6570cc2160425d949107a60c8422f82f70d460a4c3048d7323ca18a417d8f3b18363e8226bc2b7134d135600480d1073610541e98845097f0c845e942b78de60ada25ac599035e4cb2258cbff1f2e315a054cfd320b21f3c004841501a202a460c44aba77211a2239c0db130111b69548f7b07a511ae1d08415024e084a234d28f1b610fd687283f50a4e13a2233d0e515a110ee68a843a88bf0c8482f4425a0b628aa200d3b9250213e21eac52d12e9045e54a811712990e8e0d583a287870034011813f06ed0d862b68b4486bb46442584217926e015c4b04009842e002464d434782ce25fa1a0d05b143906060c08a30842f0d741a0801723a20d1c10b897086bb00248d941cfa45628d206dc30710ad002600481cf01b64744377819f06062604028800312fd073e0048051039d0d1e0b38062843f39240008de303f6081c6de943d1d4d085e4be8071a45625fa004c00901b601c48b9400980e2002410b821f068e085c8b98057035e355a10fc16722e5085e18589a28307269c84c898280e301c40c1821f00d507fe02b8062830707fc0388469043e002418184ab213e1bc44b8898112d625d41ad818280e307fc1a381f906ba0da41cf81630012199c10b872d172e1c640d1829b0d421a74252824f052647740388d7306021aac166800d275e01921aec1ff068e06bc9a4421fa08207fe0ff80db039d085e00e800f037e070c9ea80cd0cd20a1a0ffc1cf001211a41b3940512e2260400b8e9506b625aa0e7c1cf03fe474403141ff92fa073e004816712fe00240b3922b12e1060651988571469035e6558ccb042233c204fc21703022e2410e8d0280131094004406586ba087c0ff806480130d041b0824b24ea035c86a834106c2092c19a80d70616349448782c705d20d041b0824b054a32746058bdd039e198c00487f30efa027c0664363978a2efc2698b8686bb087c5cf81fb1749087e5d781ff1b31073e12588b92751035e82e80d700c625f406bc0d720ba073c02b897f0606215a0e7c0571301035e82e80d70377018c4be40d7a0ba06ec1a0836104960cd4181890f05d219d415280d7039e27ec4ca86750daa20f46a288130a021fb47ec86910e7611cc4f641cf839e083e6af883c839f265c41e8d450d76230c40b41bb92fe0d04125905d0606243c33a89810a5e1aec93741838a62210a0c0c2170422083c5c9416b840a34420b3c16b138e47440b3416b8972015c91583d5115e06ec4fd4167a0b627220b0c26b1c8105268f989b88233067c02b814b0f1a2a0442341178ada335207cd2b11c9103a675a8d4081132dfc61e821f18b5015e04485990302015c0db81ce8113015c00389d70b32060482d89d5107a20543ff907313a2160c7d7891d113622640db856d02c63f4c4dd816b1ffe117c9f3818306a626ac4e680a7033a0584333855f0c0d019e46a87e31cc1015e033904d00ce0d8c02b834302ea1c1419d8597107a20543ff9073033e1d1c96d8fd70145015e03381750302416406b8057125227ec074883d20ae1aec0cf8813102a15142a086f121f613243f693e7028a279c2c08fa120a6277ca4d89ee80af019c82c80d7061e06040c4856d20b6249c45688af0daa20f440a87ff08024b6c4f6849311e619d40448057136d022682c80f902c60d8c1a089f104964ea42a7870d066a07d40f482c51ed652b438c928f050d015e249881d0ef220547d788130fda15b400380ab1ab204642cf811708ce150c158814906ba526c23687c50eb6015a033d1d100ce12e44e4883d102a3ebc82d89c70b06058c1b481811236166404481671fc6068c0af91c90002021c83c803f078502262b685991ab2060c04489a880cf11ac0b5856d0b320da425a8067107a20547d78cb5030626e4044c0a7097d019e25a8369097211ac2c1856d00ce14bc41e8815102e3ebc4118089028a3fec3588aba80cf05ac2b685990a4a14d42ce8815102e3ebc4118cb50306029c36a84bf135a019c8d68c9a897f0d1ca3d8667243e000455b872c896b12e42358583030215b4494852f0daa20f440a88171f5e208c044814519360c0c18591bd122e1ac40338ffb0a6a247a235c4b9097e11ac91589fa88d705ac9f3816306d215b491589e50daa20f42c08815102e3ebc7e28823011205147d084b500ce2694185846b03d2402416482ff0a1a192a25fc1812456249a25cd1e7033d0606a02818088df03bc1bc82aa8303058ca6a8599208e001ca6a89d70ada16644dd816b0dfa12e47ff835301de27641e3855108de1b5441e8fb31356204c40a881713a23f647d788230e76060433a814521d612144ce83c300ce272a25cc00729aa26ec91589d4896b40fc4ee44018ada16640cf8401096a4c521b5cc5b187a1b9463042b78ad60daa131c2b704c512d626891fa891f09ac247406d891201b2070c21d01c1) (q (ReplayFast.packedGroup 6 0x1c00c84a502d6033c1d580d907da173c2df86c702a500660b580110046007c00c88cb0d7201ca0a9c1b31add046621f80cf823223240a98119101203641d6935d039e033c0cf911b1181033e00481670b9e16fc0b586c70022172c00f88770b2a073c067867311ce02bc1a6415382d6232c08cc00902ce05ac08c890d0322067c2e785bf0d8e0044011815303be41cc0a588011952061442d826d0e2905ae0b58007035e05fc21f91e711c105fe0b581af04f6067c25c805111a605a4004816710f602ac0bf416b835e091c0088023003e00644678073119214bc767881700b2208c0b588ba835f036425681ae84f7091c10f827b03fe0164464427b843e03642bf81a92409091e37f86d701b1087e44d80071109083e251845883ef2ffc0b341e592060a2c0b341cf81b2128c0d7c6911161060e13d90e883030a346bf816682f35124684416b8daa40920b3c16712de018c4b7800723a226aa0b3c96f000e059a034c35b00d2447a0b3c0591355053e64481991d2905265528007149d045e0038a4a81b70c1c54640b780c6286a056d1d7217902a60048051062d016602c80b70152002482080ad022e015c2b680da822f02b4004896e815b059c0b18369015202b418590410292014407c8117033e053c158896c822f00242c18d21022e34247d1825b04d210d46938f8d1ad5059e05480ad061641040a4830306ce26044b8896b06b6493a0a4c4b90b06002469081171a12072402b81831335045e004839700cd0376a4c8d26815b326c05640db8292261205bc0a9068d02b60548167015902a60548051001202dc06e830b00b20d7c23680da816f016406e80db015202dc21d80dd80b200242cc8117134a05ac68a8fb501ba00020b5c059022e269400489b701520d7c1a08397222623545b28e61101204ac093806505d207cc14a81f504aa314481d86a10d4617a4339862906ca3fda08bc059001226dc1af839b022e4aa47da81d70d3a117c4d283071681045e1af839b074201640548009136e269406d846b042607dc096812707a6117c31d84390d4503761cb811681b704644bf40a986be02a406d83431fae47241a180091a6e0344382835f070e16641cf8e6124fa06bc497843d14460cec2cb90590e8e126406e8ea4829f24fc4968307201d036e05480ad80b225fa054c0590012166402b81af015243c44db40a980ae16640d790f100ae16640d7835f00b202a41cc830b134a02b469540a980ae16640d7835f0f12016405492b1134a02b615889268153015c25a407185ba35ba02cd1d100b2067c38881191d9e20547e2814f13010166388800900e201640b3922b143d0166004835f00b20c2c239805906160d7c38880a9015a0e6405bc30b06be4e24804916f26562b3c16386230c3a048424e40ad86be0c2ca4881e9201245bc16383210c462542054c05923a201c400480a91456209429786d50d76205c41181790dcd02a602c830b23a201c41af8009107a20547d79181028a4e2480482c70e22139c0564059a3a201c405b80090b32266405490e511423454793908725524aec7da84eb0a1a143c29a80470b020c1c21289af01b601640b58397000105ae0048f27008e3ed468a90e506be1c44097811708462e3c14987f1043a05aa08bd2b1172a08746b4405980b20c3c657824681b716640d79081123102de0048057084902a60548071001226641af91d10736109441e88151f5e16648c0821f028a0ba4a2340ada0b6045a054c00923a201c44cc80a906be02b405b8397107a34240ad881505d23ebc6a082d5230102de080800923a201c44cc80a90ad60e1c41e8307102a3f141d082131c7a36cc0968121024e32946408c3d057a26e43d98c790ec602da056c00900e2266426484b501f20e5c5908d091212056c108808705e20bcc6b48535218102a606d8a2a8113079406840718152002403880890e220d3c79392a903b2011c48140a981121c44004834f203101c68e880890e22059c05483030b320604388807081531c440048089069e02a45ff8c570132095c2e493c5249502a6388808902ce474432482b7039d0226388859901121f3c82c80a9015a0c2c1e2939306160024872835f0e2216641fa85250a6a4f1c23088f1058a089440a84691f8a16041078649252d02b600490e520b21f3c7e9835f11423c9c95492bb1f6a14d400684690b0202b423083970d3a0a6c21140ada0b20a8434f92db098902a6054808920b200242cc8e6111a20002054c0891fa60e5c1e2905902ea1f3c02b859706be132400484d50b0202b40548415278e118419282a10ac6110435040ad8e221924940820f09c6217c1ea8ff281130d7c0048089061602b4239c71108db4e241fa420f8d761c52056c35f01120c2c00480ad041d10ee185932c88470cd493a82c5095502b68e484230159099e4b28c46815b02b41e9420f86be1e24044c35f23a20224133820e8683072468442678012166413381af072e10ec000426781f213242b5800904ce228479392bb0a4a011c94788f10b0220547e28c3713ce31e41358bf484cf03e4004839f1642342412d826904ce349c6b584d717ea0c9c19489091ef61952044d1d10112083e2398340811312d41af91d10ad6002410790e51142345479392a91f6a14949e3804711e240c440a8fc5186e279c63c899f00b2) (ReplayFast.packedGroup 6 0x16a22dbc017127516d617782a88b67001c4bd43a58b5a005c1d2800712f90e9600383a5209a26022d6c00712e116a61c3834a8b4701cc13c912707d90f7633083dd22f1168600b89d888431a449ca429f836234020f5cc4b179a040c61441738c82095a072c35720b228c205ac0b50842313a05ac0e5016a12ec07785ab037e0a540b983d5053e0f641a685510abe07ac25585a108ad05ce0608173253d039625d81bf01de16ac072801b02e61092072c0b50d0a03940778257034b0dfc15240e5897603bc2d581bf02ea0de407283d8816b12ec07785ab0b5216b40d28131044602d20d2c0ef037e12ec2d585a90b4606942d681a701820f5482345a3897604cc06085a28b5b12ec07785ab0b5216b43508f8d28ed16b625d80ef0262137435145ab808e010409845a98b42076c2d2c5ef0d3d168e0928ac28b4317d40ed849c8b3f30d45f282d918c116766658e3105b2396a2cdd18f091d11de76786c11f0d11a623b82c524f2053494093b924c6060212cc25908d1165612c863e85870964161459384b221f2233c25908cd12c612c84b082cf1d040b3458fa46e059a004c00902cd066e12c819a8b1b09648a9406784b2019a210c42102cd061e12c81868b17096483e458984b21952044c2590111018612c80608af309645b3444184b211022bbc2592265004612c80108ae709646bc418b8316059a2b8cd0b02cd15b612c8cbe8ad716ac0b3455d84b22e722a9c25926b5151e12c88788a8b09645a9454391fe059a2a0c2590fc514fe12c86ae8a7b09646d4453984b24782296c25911a10c4612c83108a57096459340d584b20352293c25927ad0fb61f681668a4b0964843452184b23ed228dc2591a6d143612c8f788a0b0964422450184b23e2a27ec259257513de12c8f5489eb09647b144f384b250a2278d3a902cd13be12c890689db096490b44eb9dde059a273d3f702cd139612c93e089c709649d84485890a059a1cdc39b02cd137612c92f489b3096457144d784b24aca26ac2592309132e12c92a8898b096490c44b984b23ff225ac2591f3112ae12c8f24894b09643d244a38cba059a13fc27f02cd0a06140816683a307440b341df84b2077a141c28302cd09f613e8166868b0d140b3427384e6059a064c0c902cd09e613c816684eb09d40b3427184e2059a127c24f02cd0936126816683b709640ed44a18cb2059a24ec66902cd123e12c867281a70964069425784b2095a147c28f02cd0a26144816688e719bc0b341d383a6059a236c66302cd0a16142816686a309641a8434984b20d2205fc0bf02cd030e061816688d719c40b340c7818e059a234d1331c722ccc2c08eca80bf2ca49b1805f04ba32cc2698e0c868707640048d3683b3057c1a181d923a20164004816700c6342422fc1c912d90766004816725524ae40ec932281a3002402880d082db4d8c02f826b19c63a6c2698ea880d305b4034443f9aa633fc1348d2a8377474400b80590375022e320834680230044045437780220dda1ecc01107b110f60088cd081ef004407b443b802234121aac01106a910e60088c10886b00443fa442580224b2a211c0110db50fd60088d7287db00447b543d5802243fa1e2c01120950eb6008879e8757004434143a9802240321cdc01126e905960088164873300447b440e38022038a1b4c01121490d96008900a86b7004480e434f80223c021a6c01110a50d1e00885d4804b0044012433b802212ec2c084c90e950c960d5801726910c5e2b88712860f00247308166809b05340a8804d29a5092e125816685e729cc0038a0685e306c496b428d9d1a36cc7058c3d16ea0a2e0478fcc84f706cc13d8d48850f366471e82cf1c6109ee0d980e884db2d5c59b82cf169d09866e282dd1d7d091e6cc8e3d05ba396a038cd4900e234220e7c009039d091600b9422843f318462a84d317c9083e7118cbb09a6386a06ec0dd1a7107de59d8b4904ba2bb20e7cbe902cd06be16c8d46832306440d782d1091e32b20d7c865182506464a0825f04ca0b44610418596fe09ac5d7417f80120c2c95d416b968205fc168816a82ff38b4619825d1bfd05ae4a08cb682a7002427c816681b3199c0b3407380e6036444c41198ad614bc12240d9800e220a067cd091a820b5c6b740cd90ea2062065c1c3037e4f5490e816681630a1c62b816680e701cc00b8059114d01ce0e181bf0012059c62b80730ba24a0430f8bf880e701440048167038606fc007801d01964872011c54f24b5007e00881c323bd006671e8e0b04be3a42008c3ab01b20fb405888f701b20064a0d85830b260ea4008801f019a046403980230e3e054c0b58009068a10fc0db909500ae033a0b5c0110b7e059c0ef83d282a70eb4058801901b2164c08c80230e3e1d1c2c18327094a425208cc011003e02c447b80cd0b7e04640b381df1cc1046606c8019283600242528c448047006405883a90022008ca6d40cf918209845fa40b1843e033c02c800902ce172c2df86732586046448688c911f219340588c5e823300641d48017215607da067c0590012006406c80110756007c06780cb0dde232445a8062819f006406c83a9075a160410740738032160c06c8593075200441d684cb0e4a442c36784ea803306bc0b580d9075a033c08c81cf0032239447088df0d722eb49ae88dc8033))))) (q (q (q (ReplayFast.packedGroup 6 0x1604365400d8a7a1c94006835109da01049c98cb90d5217e479e84fd051a0a7c0bd833e853f0d441c38cb906360e84110822f0d460a6c33f8c6d01f235a45d38d12851b0d4465c8697053e0c6c3c4400da1c614f427e85510abe05040068725066e4e4c16184590d2e12ec1468351053f05ec9e583a0851b005c93e8cb882f70e44248400d851a13b4006800b053e0c9c0bd8cb906da05fc646429f8a7a2d041cb9322851b14f41458017069206c41939322851705d41a4408b8c06022a141c22d260109fe2448eb884b30964a5b427992b2015c4994277802e06da123c24704ed098619484f2848f0cdc7c683291ef50876395906f0b06154a109c21300124652109c711001241341a541eb800e0e944b541b9804e01cc0a89123227a3c7c09f84df0ae20092074c0e91a9102161f08084836b136c36541a193c2248c24c848d15810676086810716f1042e08581ea81bf2f3408a80de831b1c94066417d9b1232ec1708e2282ef0bac0a082e70339036e6cc8ccb05c2396a05dcd991cb60b5c7184035806a00247a784d30fba1da405d8007031a2ac206bcb4f166e0b5c5b84027893a009a04fc44b1fc1009e013869702fa036c0048d670067005c0d840278066009c13c82e905ce0a9a019c0d900120d2c013803300e611b43558bdd013d00ce13f8027006627fc66f4033804e036c13f80330d36035c1308e8a81af11b406c8f3c813f0c642d14033804e11b406c8f3d04fe08f400480d9042605f41a5827f19be051412380090b82036c13c8283061e0a341828a1302ee2992018c1a11995009e01981b5013e00c406c817d00120d2c34d869704f209fc141801700120c3c0d981010982009a019c09f04fe05e2013c033004e469c5e8403383720a2c06b82bb0f6a1ec43ca8f2f00660b5476385db19e100ce0198d8881af035c16a8dc7043a2e7a145cc351c062ec473a8e6f043a2b520dac09f006205f413f8017001205e409681b4813f027c0be8017001242a20dcce551b3230b46fa8baf0516332204fc0310d2e0364004834b09d60024018869704f2005c0be81b90366027c998803f22464fbc8a0409f8d2e1a6c13c827f0506027c5ca8d6d1a4e3c245fa41b988da00c4260908b02020a7c06c800906960c3c34d817d04f209fc1418017057a06c404f82bb0f6a1ec43ca8f2f037234743e98bee857b1a5c06c80090696048c275429f801205f413f8017053e0af4096827f1a110af60d98d08853f1a6c34b846d04f209fc141801700120af4260908b053d0af60d98b891a0e33e45f3809f1e110a7e06c800906960c3c34d869704f209fc1418101098236240198f2f0f620af41d284051b86371c1f38b9e80671f4c1218633181100c617c80310012036c0be82f31dfa0364004834b061e05f406d827904fe0a0c00b81b1053e054468f8bf11aba13443e980330bce1ea43ca8f2b16ea06e41db8d6303f20f84a0042f3802e06c4697403181b609fc01883791b2500c613f80db01b200241a5830f02fa09e4141801705e630146c18ca7011e1f4c01887ab1e5e1d9c3d88d01065e02cc00382bc85e7036c17980db19dd0de671582d519890cbe08081b485f3036c13f9228822f16d415540cd819a369408b8e7684832f54684417d801203640be824085e70b5473642b7802e00240db417d81b200242e3846d02fa036413c800900e6005c1a58175067e1c345ee846f036d08ae15083c082fb036413c8073001205f41bf82e9054e11b45ee82c7069505f6039837f02c605f411594cf07d908ae06c821780120d2a08bc2e119ad03966978bf1020a31aa06dc01700120adc06d849d0291036e15b822b074a036c0728117042e12744a34117893a124c08b4217856e036c00b849d042d0396072827900120bcc07e82ab06f203641a542f3856e039406c82f2856f08ac1d280db01ca121c00482b705f212641978ee908250cbe17c848b093208ac00380db12710be6115800701b616dc15b822b074a001c00b848d14aa428450642b78456001c06d8017056e0be424b8a4685f3036c1158017056e001c49d42b78012126424a8402845708ac00480e501b611b425080d9056e01cc00b82f8856f002424c891c8457002400b80e501b6127406c8aa512ae0e3c2498aa321420bca06dc0e500e6005c004832f01b60adc1158aa508e6128c17cca3d0696109c03140db81b608ae1d2832f01ca09e400480d9002e0d2c23783b281b7039424382790506005c00480db005e03cc09880f30552120c30686a30456500a06dc32f01ca121c32480170012036455986a3002e184431386bb01b60be2197c27901ca002406c834b08de0bcc245837300e600241a584a108da109c13c846f055603cc197846b000e416c557446b94720e9450442f3893a0024039834b094211b421382f3074a2a9c82d8aa8884f0d6c38540e58d22039215bc017001211ac0a440e58d1e127406c86750c92005c00482b70292018c5308a3d14be295421386f3074a123442a83b312763f6407780e50e7d0ade00486490b9e122c24985d115520adc55345d18696001c1d289372026281a2e7c00906960cbc2e781171545173e24c85cf000e0e9449c90131411173e00482b7155d172e1d28a3c8b8f0de41a545c1802e299c1d28a8c8b531e340c643a5874a16a42dfd41908c916a682883a5061e) (ReplayFast.packedGroup 6 0x46fc9078a6c838b00242b38541010d06f61b993ba8353006c1e141a58a7e002207cc0f91a51067628680268117070c045419989f20a220c3c501004d060627a800882af0dcc889834f067211c416383468297071435583468217097c0ab40f7840e1af206fc3c922ce0f2c0434043808602f40038003002e037c256801f12f625dc4ba83b1092e0e3475c80a7079203da081ca6d0509037e02180bd000e000c081810b12f625dc4ba83b10a52037c27d410b8086001c00180170b6625dc4ba8c1d12fd040e00389788087001c0218c2312f103de8b381808087406c2b284bd213e02f400180171d4a123402189e081bf200c1f588030fce1ff43f683b10ade3bc40818cda81930ec413f40bd819202f4a57800712d5032605e83590312001c2618edd12f6000c4bb8387002e032484f8b9912ea0ec475c848908f225e2064c00712f640844bf40bd800e244a05cc68901ed021e5ff828e810307a40f6895107da074c0584043800e0dd45284003810e0204003940506ba000c4bf898103ce069c86d91970086143c1a983571da225c2001c0870102001c0018912810350141514003a80a052c0ce800303fe25ca001c0070006465c28784b71e2a0d74a02814b200211744c0897106ae010e0038042802b01242174003817a037c0648ee30006052c08084b7002e02e413980050102005489f8187033204346c78cc105c20b54723810b1c4d06666da8ce105c20b54751810b1cc9061e1c48c01190e042e82c8f28817b037c24e8003096e005c0858187033202f41e68baa8333005c00180df093a052c08580b1044606920c3c1f9016239046418ea11c1e02f431782230462377c41d8e9e8193037c00b849d0192042a06fcee3000612dc00b81010172061c002405b96762d0c12f8b5a8007052c00b805b093a000c0648199096e401c35086a505420a6c0588efb08c1032606480de80b704040d484d5096e005c02d8ee3228106a625b80170352052c0cc81bd002e0404005800303e2487429694170d2a4e6a0d4c047035107c60f28539016107b62e285b903d906f60a581950536000c007800b096e005c35186a10c3a188c1b285268353010402d419d835247fa0a5c14b010e25cc080835d06e101aea02806a810f005c80c80038296042c04384b7002e000c11d8503061a117c6d340038296021c1ae801709a205443658d8106060c348e8897f000626020a5c4b706ba005c76e81510d960c240a5826e821700241868017010e12dc1ae8edd02a21b2c6c040878afa12dc00b85911e8a067424e854308b6115c5fd93f50aae440c04385370215021e0a88009061a140c043419d9e8a1f54265845a82f70a6434f4087810e39e45d98e7d098e33620b5cb2b16b609a45a1410b881a1024865851d1ded0396072810b178e044c633410b821a516207ecb811a5e31ac0848b9081f707c4326893681bf0744147401f895a1a4400f816a811b02345e0819d037a2e0a046c10b01bd007e079817b003e03ec31d869101fa0a5c04e808d0bd2475207dc01717fe12c4a5b8049215d023612b84ad002e3b74253833d0d421a8c24787050afe0efc45291c917c1007e046824f0d2212b40e180f704aa1b7407e80f3003e142c00481ad095a16ba00fc0fb052e0a4c0e184ad0d22093c04680f704aa007c00480fd01e62b2400b859913ea11f42a691d50c4e080401e829f035a018c5c7820b1225007e04e81c3003e0b5e0b28b7a853f00240d68d2a840312b400b8edd0b4e080423085e31d3a3a94624895d177903de1ed80f684ab0fb41a386230d3d03de30e914a811b002407e8293052e03cc34881c3053e06b4256846d01ee00241868461011a0bfa0f8c93d127e0c5c491417b895a1a4404e817b0d420646293827482f712b434881f1052e03cc07d809d002e092c12a817b03220b5c24794bf0e0a15fca0d872f0a163c3c2a442d78d220a7e25686a083e317d42d2419183861b442be89a1083a14441ed85f508b20044027843882f7070c02392d5073215f41d483ab1e660eb20b5c4830902142c8e7400d83220034181853d09fa13b4262817b27721b2c9e28351197205ac282887306be4f1a0b5c3510606002c0b584f5201105ee0c8800d060614f4262872502f60b5c0b5417b8e4e1c7c392800d060613b400584fd0bf206fc35584a502820c6478784c90622142428784611c6e106c112843d02f50646006853d09fa13142fc81bf0c920bcc0c8829f0d5608940f8834705f20d443938f0f09920c44284863d0d390be6179829f0bf2192400684c50a7a064417a8303191a4ee2179c00d05af13b40058b1f060613f4804831b06ce0d2214fc649001a0c0c29e84c50bf2064435584a50632118420083111e1d0036006853d09da010427e829f044208bc1798e5905f214f4276804109fa003414f8221045e0bcc8718e5505ae394217cc53d09da010427e800d053e08841178baf05e70bcc0c28bc285e7438c1798c5f021e37a4760879b1d750bce1358c5b18aa09ac175ca4d181d0b5e5268dd6857b307c12f8c5e85770a7c1cb853d001a0a9e5fa8d6b04d634e214fc53d001a0dea146cadd167e2d420bdc6a508ea1a72006c72509da002c27e85f9001a05ec9c98f3d0d4e1b2c233850f053e149c146429f86a20e5c38d428da3060e5c24841bd989606f20bdc7250a0a)) (q (ReplayFast.packedGroup 6 0x1b0c23f861d045e0f14127811682db0c3409dc16d01e9045e07a8725022e0a2207fcb6d169609a459b403381ea0d1426287250e4e159c00b807302a2132436286c3061a0dcc0f480ff1eea00cc14589d8806700cc3f040ff827a04ec09f83010cb6146421d40f5836a005c03986cb09be03d418681e9038a44f4891835106e6009c12584f10ae206e41528691029a05941e3822b01fe15ac08f84e68393059418040f58606002415d86cb072e0e1c26484d1231a3e4c0da8073038a44f489181d1008a3dd425c8577027604fc214810107ba0cec25d86c9230e1a9c07a81c9048e148c35086a507be0a6c1fb908e83932c0c5838b13039a07240e582bf041a0ee20e8c30300120aec1cb80f906fa2fd207ac13d01e9045e039871f0e4a07443508151022e047c186869d0c3a08a41e282a9083e4a320e8c7250e3e01cc3458685078a05420e7ca8d000e286a0e3cee50e8a18d41ad41c59972085a0d5c04119850696023858c83371c142794069951e29940348a82831739cc16c8cf48303380c65d82d91c45016e00b805a82ff005ca5b8351069206cc220935882cf02444ad8007127d048e1fc93f2814b190431a80b080b3244c003891d014a016449240a59226001c02f891c8123024405280590153005c0db8fd308260e9448e40a5814a105c05280a9002e506413c40a9814a098c0549419128902a637e8091074a0d8449940a580b2024600b873700b7018c49d4035806a13248b3805b21c609f4052405b806a016c048804f1df5024601a90e3006a17ec2649167037e13345ee818a80b7048c048805b0c2602a202dc12300b600d41fd86a480b7048c264803522ce14442898507088e10440b384ab00b6088c7f485150c1d059e01a84c9093a459a091c0350c4e3d1202dc4c91676016c1e881808153132401a9167014b155c2a581668123438c01a40539672042402989c30f5500d60bf80910152010401a84ed05ca0a0c14681ab034a2b6416f8ae6806b06fc0bf80a900821444283943d0812066c13880a51676009c7dd8017012200d2052c55b0aae133c03b8123014a009201ac009036e00d20cdc0090a22141c054943d08122c34096914c8153066c2838511081e17bc04884cd09921b3426481e30151066e2838511081e17bc20581bf038a009c138819a838b189c29041ab851a2bec16f8b6a834b1924135828d15ee0b7c5a3419b8d32186c2ac403595b62c5c5888433006905fe0bf85110a0e066c00487d509ee17bc207807d296d066e02385110a0e066c207862722d9066e2888507287a1024094817f008e52dc13e81bf0ab6133c21285110a0e102425e81b31619060656f825d168500d62648adb16222c6c579808f006905fe25985570a22152c283845708b2102c20484dd050102a60cf85b313a1028e26481d5009e012c054819f0146056626491928153012c05481d0816f043c3cd40a989922bcc586834917d6001c1d28fd312d501460c0800900a2071400b815880a305fc054800907a602dc0e2817f03020144004839705864a040d585f503be139487184cb03364a3c0cf887104ba083a0cdc0091972161c9c4856c82b301640ac8a4f015e24ea0c0c1810012071405b8397001a02a41b58181034a089405b81c5072e00240c0800d0336057c24790e324fe0e4c65c80170152016423082f709d20c8c122858715ce2ba47a141c5815205fc5368008834b06042658008833717d40c0c17f01520f4c004417f8c7602dc054800902fe0e5c0af8833091e17d40c0417f82fe18ec00485f5091e40641a14187966a2cdc2b141819cc212fc65c40d19b0204fc72e40b7816e18ec00480d1091e17c42fa818119720c840674181816e18ec00480d1091e17d4054831281a302dc31d81a525fe05b4005865f01a205fe054830682db0c2c0ec40b7801202dc0548a6c81a3077c00440b781a202dc05481ce81a300246478051265a32e205bc0090616132a054c00901521624068920f11a902a600494b701a202a41d180008153002405480b701a2483c2f8848f0c76235205bd20f01a202dc022818302d902de054830b00120b0c0cd94b7241e03442a3817f064a483c8e8805928b60ba40b6833102ae17a440d80b682ff0b34a2d416d91aa0022068c16d004e12e490780d119bd05b60688397004e12e4907824081a303449e2818681f717c494091871ef60b0a051cb1115e6134c58d40678bea012c0ed405f802e017c1ce832502da017c8b080a322be000c00b839f01be0d4c033836f01f5019e00480a30616005c2bf90030686019a07dc009296e067c18180fb02fe257c1d7948518a505fe35c90cd04cd03ee07d893c82db000c0048101296e017c8b0819f01460c2c8af80170d7e037c5f18525099605b2051c05f22c2000c0bf8009002e028c0c081c70006002419294b683030b0c9d640a38006002400b83f3296e040c84d8ab90afe000c00b80a3038a0e7c0c0871d014238da02fc0030012005c0d594b70402017c0bf8e6080bf06ac0018009296e080402f80171cc200241c3801704160fbc8b3830b068614940b6823b8c7617d4247420b8ae6002202fc003002e040c0f285f502fe017c2bd901b257d017e0818009070e0fbc8b3830b0a4a017a100c0172365060631d818083a7074c46a41f1889e52da0f6c69b010d079ea02806283a7) (q (ReplayFast.packedGroup 6 0xfe09383a0806700fc531803300120e5c07d403780962cc406f8b76806700fc01b803314c603f4093817881fb00fc01b811b00960b9c9e640fb809603de69380fb1a1100de01f8a630066012c13b8d271932342401b830d03f2089c1198d391a2635a412d80f681f7096c69c403f81f600fc18640f78bfe4c7487940cd809603da01fc04b007d00ce025803301f60c3401fc00905060f4a019cf7701fa0c341168117007e00cc066403f807e0e0a08bc12704ed03f6181804b00120e5c1418d27273203e207dc04b045a03de1e981de81d7012c05380eb03be029c075804b07a503ae02080eb014e056400481170a0603ea075c0a700820564a1e804b044603ac70e8df51b9e094463a8d2702420ada075c0a7045a03ec11181f900820564013943d027a39546eb8e590bfe18bc07e85d701ee03aa0acc2e5016d04f609e825d004e029c11680fb03f250f40ac8ec10bfe0c149934159827a0974053822d01f6088c0fc943d01fa44ac3d487ad0ea21d5479885b101ee4b9209ec25d004e023c053822d01f6088ca1e8de71bd2175c31780fd1e2e03de3178265085210c479a92f107c23af46f280f71ca503f613281f90e9e39448958f2f0f620c1415c40fb809638f4705825d004e0a24748943d1d1a03ec7a2874f1d0d03ee74885d70c5e07e41118ddd0bfe03dc08583e108523cd49b740f1845a057206fc04b166221bc62640b7809602dc72c831d185902e60c0859f04ba1672050c72509fe03ea034c87106c6043c10f404b80d2419c03481ff0096002406f8069068a005c4b891a5027901a602580df068a09c40138009017205442c1806900661cac38093df019901a602580df017205441a280f1002e00240d88271047e028467e81cb00d208f44fe813f03a903c606f804b004e01cc37f94090d8a093c1ad80f08173005c0258009036209c496b80b9002e012c00480df068a0b9c176901703960e541f489d68173012c0048017036202e206fc04b03b102e6138817881471dfc6d9404d96e2061c1708b008097012c0dd850d009600340268414809706ec025404d83760134025c04b06910136051804d02a1028e0dd83510e4e1c9400681bb06920c8482680df0bd61a9410980b90145037e0dd800d009a1c941a48321063641349f58727013201cc36681590d4e028c05c944f0d420a5460b80c5039102e60dd8349025612ec2578ad7182d028e0dd8349064e026413094b702ce162c051817f15ae1132051c1bb0692005c350829b10c206cc07e404d813209840dd80730992028c39286c50d861c9c1a4832106360c9c02692630a1238dc21d8bdd0492037c220404d8132034c026842e814706ec1a8404d91de022c8bd404b86520134138804b014649fc83783508147013413883510096085c026827121c60ca41938321063601cc83783bb0bea071c0b483030b42018a025c321009a085c025827109ca0b9426580a306a21ca42fa863b00e622f41a381af0172305a025c225009a09c410b804b1a710896026838517ea085e13b80170f1502d60d880b5036d0136026824a819b005c0d880ce809b0c84066831b06a201340674213969a2cd416a8afe841f112402484e28087001c0218980841b14cc2bd80170496163c1638468805f00bc0038904841702dc72442018aa220320fdc22d0af107ae7c683331ef503562b085550ab6154419880d483c70104172416982d2078c64b82d11a7d078e16982df1921076612581c48123005c2e583b280b7016c048847712d102fe08e80bf01860f620e5c3a5000e10b208bc22d061902b618c93ba809b005c0d883c7009a411a031c01700c6072c1d283b3086e403c215404d8a1e0132031c00700c602b408b41af96122bd416c8b1c82d334ec0d78c92829b0c8c1a4413d92e6015c4e940df8d4223bc2578c168143005c00481b501be0d140ec8f8303aa06d40508045002e002466340a1836a037c1a281d91f06009c00481df050e078c05081510a0613442708db31bba4dbc74381fb11d502860ef81e3036a037c1a281d91f0609b438f8727004e01cc11a803f287202841ea814d1f061c7c3938073027a05a417e41e3836a037c0ec85eb0c12009c127843483bf009c14441d981be0d140da802717a64f7c3568b550e5505a62f585131dae0fd206fc1c502d222f45e981b5004e037a0b4c017001207142f58abf1e7a42fc13d81c5217e00240f5816883ab06c407441b599be002400b82f10e0e002400b814113b105a600b838b036a280a056c5a902d202b20e5c0170395028676580a083a3165c0e840a181420a220e8c01703662c7458182dd1615073618289728397290451d900f147906e600b8a3d042628fa06fc0df27bd06d6003898881bf0c847bb8198816f325402582bd18be312400690e318c206d406f8c5503be16f42f78c0318b630d41698c3d050608841758b7e809709ac12e8eab1c42003476180b700964fec0c540b784d63aac8718ebb001a3b0c12e8e2103be1dd42de85ef18063b0473982d31d220a0c1108bc3016e37a206fc04b01bd06d63ba852501bf4fec2cf40c9800e3b74021801f01be29745248a53019229620b6c6bf033d04ee2b1818705c22bfa08bc01714ee280c8f3842a81eb003429e81e481e303c43a140a181423c32019c0f50e4a1c7c039803302760d240b681510d8a) (ReplayFast.packedGroup 6 0x398404986a300c2012c24f84c1041d027e00588d51cc2024c04f869b03d208e4030c12900c1027e00580931cc2235404c863b011212d4943809f052a1a8c11480631b01027e0058e6111aa3e34943808901aa024c0ab85891eb1022600580888127002c24e8e6111aa2d9401f8089012303540f5408f8016132c044d211008a511a043c00b0161020e26c827280e709340b240638bd6052a02dc00b1d5501560058e6080a7002c07640458016131473080450016131446a4045808a014c332818280a717c431d848f088a11540e18595013246341aa8011099a002c5b2800b008a0cb418a404d80161a5c34d812900973a747248c891d4e3ab40708bbc807f002c5b0403b80163a9201cc00b11a900de00583b518ed00ce0058d508063002c8df4029803252dc0018029036e005a016c00b0e5900a60058087001612c4a5b8003001600f400040278016355a00cc00b010d005e005843e801b082c005c00d20ce002c0048017001a062401380330032012c0ff81cd1c7a3a445da80391c15005e0058017001a0024019804b009a0c3200bc017005a0514006800b001200cc0398037039a38f418680290062036c1738141017e05da00bc00d002e00cc00580cd005a0514006800900e6073401d830d007e0ba40f78143073500b6016800d02c6002c004803300e60c3402980cd018600fc17781ef01c604741a6403f809600fa029c00b001200b4186800d0066012c026c221007f0dfc488402d805a00dc0058009039a00ee00680330312012c705800b004e3a4400c8bb5007300e40778c80805b00dc0058027001200cc00c804b00e6073471e830d03f2332c6fa8baf1cb2054489e84d1005209f40638f77073602ec6cc81391dfa00b43c78e510f220e9c613874d07ca31ec08f8e5280530064019800b175e012c6fa8027020206646168221045e023c0148dd71caa020c05940398126014a01bc00d002f419c0ff400d801600240068017140600dc1a29405039500de0058009001a005c50180910696063c08c904d086d005e0058009074a00340dc8345145a0244297802720a229049f293510c22204c8e69306801b001c00580091312002c0048033002e0e2a005c037001600ec27280cc801706ec1a48039064600dc00683510066012c01d81f715e20f4c88581590016499c25780f30b5500ee01b80b6807300dc0dd8351016e1c9402a4037807200ec01b853d007e01342ce80df04be062a026c1bb006e0034023855d03ae0d2402580ac807f00ec0dd8351006e14f487183bb001a011c2ae803904020d2402581811c4632ec18c82df24ae41340314037807200da01dc00d097100e600681bb002e00e452d859703622c8201cc1bb06a21c94394920f001a0d2438280330096063401f817d25ce05341e8804d0136499c231805b011204740958b6901b6096c6388dc31956024c01d83e500721db2044c1bb06a2483c392824080b706ec1a8920f0e4a012c0be8dcd04b6036a026c04d013e158a006c1bb06a20d243828585001a016c90784450e4a02240c6814d009a3dec04fc13b16dd0226006805b03760d44392920f006603141a487051c723ddc36780d71ef5016e00681bb06a20d24382906f0a7a00da006c00d03760d44025866509f1003601981bb06a20d2438280190096005c05b81f715e2003427280550646027c05a813680ab012c05c40338032012c039803300aa0224004839302be0f4c0ac80b7001a438c27285f50c9201442118f65033e01a402d408984ee0156019801917ea2e5402a80890152043c69c40898096037400440558096349c0198bf5038a0154004806f17d2097439284e501f235bc16f8c9880ab00645ca803317ea34e4087940502cd00fe00c8b9f170e0b845e24033806600fc01980090a563dd41cb815f00aa14f4907808902da037a02ac3bd006d00fe004804b00de483c07d40338096005c0db8033007e09f4907806e807f00645ca8b210096342412092d702f2050418682e903f2344c02a81e10f3a1e4c01f80a100dd00fe00c8b95004e1e3c6b54033802e06dc00c912302a23ddc2bb8ec509a209f421489091a12033c47584e11ac10066019803f01d6006408581171eee03a2085c019021600cc0da410b803200dc00c80eb0216049c07d410b803203ac01f803302360d44085872503a1046e00c803f0066067466f410b86a21c8412c401981d600cc025827d241e0064075827d241e14f406f82df027a042c075920f04fa14f401f80331996046c26b413d81d609f4907853d01be0b7c169803f19ea39cc08dc351027e2c5410e410b81d609f4907853d01be0b7c16984f70b7616e401f804b00e6097c65d8e0306a204fc58a83c5028d03ae01f803301d6012c5758aef183e30f408d8041287a30b40ac8c5b004e317c0858c0f0446140a085c5d70c5e086c2ff93250f46042c59182430eaa10640b7864f0aea0b8a08dc0eb006630f460682db059e2f944ff8c34807f00cc075804b001200fc61e811b181a054c16e82cf18c24b443929282823700fc004804102b100fe004803d007e14f490780df023614e4a5b912309de05b208dc03f0012483c02580fd824e01ba06fc04b1c463b0c12f8e5a807f00fc01b8008807f00cc01f8cdf1eee2f4a01fc051089e002401984ff0e4a07141c0928304da0c7c01f890b04b1)))) (q (q (ReplayFast.packedGroup 6 0x51c243855100fa007c0b4817b0345019e01585850232001402d838501f9017e08c805d89ba001202dc02b0b0a52dc006402b8b06161408c80490afe1534391802b00b252dc02d810f00b2459c243805d0d4612a426e862700ce01a40d0405d829a0a6c083405b8936125c0a4402b82321c8c024855100b6017401585f5029a121c09880bb013a18740ab819080bb051408c405b82321c8c322800500571374116802a80a7049c00240498092014c053800c80a701240538723000a01542fa84dd03f600aa024c585017e0124a5b405182520012024c005025200ea022c0a9025a03aa020c97f03ce25fc2cc805700be25fc2cc805702de05b200dc6dd0082006c16480f106ed00fe06180e100ba03ea01bc0a50206021c01b804505520aac043803f0941011696c852d094500de04385c90b9a170c00283ec805308dc0b1401f8a3e143c25584dd081100160288029000a0124229849f0be60f4429a854501a6025c04d8037003e145c1eb83f1015e1d1c1fe848e803f0144014800508a652dc24f83d10a6a00dc47e889d09b2007a01bc0510052001424f8453098202da002c00500520144044810f098203b40308052800b00a40288059006e001402980950a72018201bc02903e20142014c0510052011c022815509aa016c066804500b200dc084809e805300a4022c0eb00a2035c0088045023203b408740cd81aa097c06640ed80a6488c26c40eb8976035e0288119070a00c2028c00d00a20532057c54f0c6e0da42cd4051815e014405d84c101da043c08c8f35011102ee78d8130815f02e4057810f00a21a6c09882930c4e027c05d8205012102be04483e100223cd403040ab8b0a066c091405180b2014406b80d501d6061415980ab015e016c03280ed888e1a6c07640b780b2027c05c81190212069405b40ed8966054c08740d782260454076811101ad045608a925e822703545e0811301d503e676e916681cb04cc072805881ef04bc33f805881e7046c07b405d80ba04fa070c21b041203ca061c0f90186081c0704117822e08440194093812604ac1f18032811302240a941778982043a0bac537021d041e3ef8175020e044c63d417590d6322a05ac69f0536051a000c001016905ce00081cc829300040a44171800210da0b7c001071505b6000818e82d700040d94169800206c20b0c001035904d600089d2823b00044eb40ff800226ea032c001146d00d60008972802b08c41198cdf046608c478587068023004422990e300a9004600890e3003100460088003009211248718087002a03fc08e869f006a05d40b880650b26170c1ff80ef026a065c0f982ac806b000401a411d8002021c04b817302ea00d207fc011002a438c04b800301fe04740008087036205d40b9880e81ff438c00b40158022025c00a40358362005a008c01121c6007a008d0e3003200d42298449023217ec01880990492004201ac45301fe058426480351e6503fe229844308a2158c87180fe82cf000452080571569014e029840d021d058e10a8090828700044ec413b8566027a087c2cb0002272a058c0011a2d02b600081b6812300044b680071339023e000830c81131a6c022404d807a010400c403f809a0bd4177803e80cb00642ca808680bf00040324051813e043c05f4045827602e41f2803a801702b411d801e8013002c000c05f0002002201fc04517a500260048039016200fc0478055011202440284119803e02c604f80b1023100060a180090faa000208dc64500dd02a6054811a8017002c89d40d1801603420b0c00b02d5029600580a482bf002c189415d801607b20abc00b02ad001600580048103002c0404159801615020a9c00b08f5032e00580ca829f002c0a741518016163a015c00b00550176005805c829b002c536414b801617720a3c00b03c90516005851a8287002c80c41038016040a0a0c00b188504fe0058de0827b002c61f413b80163a7209cc00b1c7d04ae0058d4c8247002c399411f80161cc208dc00b1d4104660058dbc822f002c67f410b80162c3a07dc00b1c8503e60058e7a81e7002c6e940ed80163902075c00b16f903a60058bec81c7002c68740e18016376206fc00b1a55036e0058b8e81af002c61240d580162eaa067c00b066903360058ba88193002c63440c3801638ca05fc00b189102ee0058de28173002c5de40b780163222000c00b0012082c005800903c60002059c26b00b502c6134805a815b002c0e940a98016058462040a1801639fa04fc00b1c91024e0058d4e811f002c5b2406d80163a52032c00b1889013600582ef05ea048a025c00b1a8500be0058b0c803f002c04980510c92398446a80991f1a413404f804b00c252dc06984b50b120124032802f09863f7c00f86a3081a19d40648a85150e2a2c0368a88805f002c0258e61012623542c48065296e018404f8051005e04ac08f804c805f002c0e78e6111aa026406980490b121a8c01d840d0d2200ba026c00b1cc2024c46a85890132034c02494b7009a04d2030c00b0126235431d85e9091e39847c6809f00961a54a5b8099096a0184391870516ca00fc050808e805f4c140178007142d02867c6863b01aa0cac2108acc80c3002ca2d832b055e0ab2025c00b013e398446a8f8d0c76070c02585e90c120d1c163808e8097002c46a8293052a) (ReplayFast.packedGroup 5 0xb67a280b7009e17ec0738069014e01bc35282810059018e059809a800f001c0b94057800e019201ac007006901560038a608097094c028404782ea14cc03d400780d6001a00ec0730551003e00e800f262e032a004c24b00a1001e0038009026900de2fa8578805700ac0a14033a84205c2017c0910066036c01780e3040a037a019c033005e056a019d43d006500be019802f287a037c01b829301860ba4063403781be00bc01981f901ee020c06d821900960ba4062402f805e00dc17480ba806f00cc304802f03f200dc062806300e100be0198293005e0574072402f921207cc0e08341049e0a541488099052600f42428165006618240e081f9008e17ac03183f500fe00bc17d404781a20214017c05500ce00ba019c0df022e03040fc80d5019e00cc32285f5008e015c14981fb01ed011e13a80ba8067011c06780d5018200cc13980bb85de02ea019c0cf028e03a401980df052a0a4c34f80c9020a185c0534047819e037c0fc82b100ae0a5415380990d3e011c04e80d2819f033c06f40d581be030417480cf81c6081c01940c18182037a066c37300a1031e06d82190095031605d82ef0295030e14e80ba8183012c10d803281774ab40678050805f042c01781dc816f02b4013402d805a016404b8168816b0ad404f40b3820252d2057c10102d502b608080ac815704040b04059826e0162054c13300b101de03b8058814f05dc02c406980d20162029c05300b102960638058813b12ec02c409b825a016203cc07900b1025e0778058812b069c02c407580ea0162046c0c100b102260938058810f048402c405781e60372010c0210351002602b800880fb08ec13a400d801a14ea03dc3e1079d01de03d810e80df189c087406980fa043a033c3f7021d0156203810e80a701dc08740518b5a03fa024c465023900262cc8008808b12f40874031811a00b609880588047006400fc0d9001b008c00f811f0e0a00340ac8030801b0034011c00503c6015433294b70046014c01680548057064c015402d8092014400c802d0bf2011403384c1016a06ac098807d03b5019e028805b80ba0062022c0510032019c011810f1e6a01a4022805d00b501161f1804480cf0144008903080a3014c011c08900de02240338023070a005a011c067018a02240608023012a02aa011c0670112007c04380f521c6048c0288022812b13b400b40898cca019c002803d0306483c01c4067854e057c024c1e3000900ae0ca81970699007e01585830b0a04648b3804900be019c00f810f00b60f8c034c13d016604e202dc0fb0166050200fc049023200ac02f800500b615fc03382a70242)) (q (ReplayFast.packedGroup 4 0xa5400a808f000500560a38295009a006406585ef09ba022c03f824d00a6006c012401181361a82005c0890136002c00a80110d3d0056000801f001600ac03c807500d2501404480cb010e010429881e9101e43ac154816906a601f431d8023005217a403083f50162093400e80210029008e18186bb241a00cc08e400b80021a2c03c80750112032c0f480390032008c0818299001609341f680250dba0b5a01cc22d00b100ae03c80750112032c0438047045a088c066803905ee012c0158024808f040c08c8008804300849b38024807f08340284039837a0142006c00d00a100c60a88050805f4164028402d858e0142015c2c500a100060008026800700fc0484001800602b40004017813e02fc082814e802308c400c4001813a000c0168001000a005c0088169005e024c0344001805a025c015922100020462015c031012e001403a80790072032c01580a88073025c0468089024a164c01281bf007100c604b8017005a1a9408c80470c8a00c2023c6a5006f00dc08c402d893a00b200bc01700be127200bc02d008e013c0028089002d013e02e802c808f016c016c0a508b600642fd804f005a019402380450059019600180e6808f00b42fd804f008e534407c402d8bf600b40788059800e0282016c0b7005a029404e800100b1) (q (ReplayFast.packedGroup 3 0x33401f4011808600d2003c001000e004404a8097280a0054297922b0082007c2df816700ae15a486992a31f5a080200ac13528320152008c169280a00d405e80488017025c01740038016000c01b800b011e000c23684a100160224065808700221a541fa801505560ab412681f507da01fc03b848502ca0b2417d4015800602240088695001600540008003003e002c04382a900fa024400c80a31c7900660fe8d99040635da008c0030016004400c8bfd00510066001800b011200561488bfd02050046001800b00222ff4044809b02060a5435140118002000c00f8087054a01f40144003801602240a380110d16) (ReplayFast.packedGroup 2 0x1a8001000a50140368357009100060018001004e0dfc0574001804e000c04f835301560004001814f002e042408680b9007600f416080450026018a002c007000a000c05a8090800f04ec00140058002000c0078009019a00140168080800b03340184003804e000c0028007280a002c0b4800d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31989 : (runProg 6 (evenMask 217) (s31989,get4 s31989 0) p31989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [40, 46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h26 h30 h60 h64 h76 h78 h87 h88 h90 h91 h120 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s31989 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z993,(R Z5062 u78 78),Z993,Z993⟩,⟨Z1880,Z6938,Z1880,Z1880⟩,⟨(R u49 Z2588 49),Z7586,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z189 u76 76),Z4047,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1140,Z5301,Z1140,Z1140⟩,⟨Z2046,(R (R Z7136 u64 64) u128 128),Z2046,Z2046⟩,⟨(R u120 Z2815 120),Z7741,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z353,Z4685,Z353,Z353⟩,⟨(R u91 Z1412 91),(R (R Z6232 u64 64) u128 128),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u43 Z2223 43),(R Z7301 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (R Z4920 u12 12) u76 76) u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z6732 u16 16),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 Z2360 109),Z7415,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3769,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1017,(R Z5093 u78 78),Z1017,Z1017⟩,⟨(R u109 Z1925 109),(R Z6971 u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2666 120),(R (R Z7629 u64 64) u128 128),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4096 u12 12) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1193 87),Z5756,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2077,(R Z7193 u30 30),Z2077,Z2077⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z7783 u30 30),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z384,(R (R Z4743 u12 12) u76 76),Z384,Z384⟩,⟨Z1497,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1497,Z1497⟩,⟨(R u107 Z2240 107),(R Z7327 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3193⟩,⟨⟨Z775,(R (R Z4946 u12 12) u76 76),Z775,Z775⟩,⟨(R (R Z1676 u88 88) u128 128),(R Z6794 u88 88),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7440,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1063 u23 23),(R Z5156 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1973,(R Z7003 u30 30),Z1973,Z1973⟩,⟨(R u113 Z2720 113),(R (R Z7654 u30 30) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z277,(R Z4160 u78 78),Z277,Z277⟩,⟨(R Z1227 u56 56),Z5838,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u120 Z2094 120),(R (R Z7229 u30 30) u88 88),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u26 Z2965 26),(R (R Z7845 u64 64) u128 128),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u65 Z449 65),Z4768,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1547,(R Z6456 u88 88),Z1547,Z1547⟩,⟨(R u45 Z2309 45),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5005 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1771,(R (R Z6873 u64 64) u128 128),Z1771,Z1771⟩,⟨(R u113 Z2510 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1101,(R Z5186 u78 78),Z1101,Z1101⟩,⟨Z1995,(R (R Z7036 u64 64) u128 128),Z1995,Z1995⟩,⟨(R u120 Z2772 120),Z7695,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z324 u23 23),Z4568,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u26 Z1327 26),(R Z6068 u30 30),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2201,(R Z7259 u30 30),Z2201,Z2201⟩,(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨(R u107 Z556 107),Z4878,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1600 87),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2327 109),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3372⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R (R Z5030 u12 12) u76 76),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1837,Z6913,Z1837,Z1837⟩,⟨(R u49 Z2529 49),(R Z7534 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z998,(R Z5066 u78 78),Z998,Z998⟩,⟨Z1884,Z6943,Z1884,Z1884⟩,⟨(R u113 Z2605 113),Z7595,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z193 u76 76),(R (R Z4056 u12 12) u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1144 u88 88),Z5375,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2050,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2050,Z2050⟩,⟨(R u120 Z2819 120),Z7757,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z359,Z4701,Z359,Z359⟩,⟨(R u60 Z1431 60),(R Z6252 u16 16),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2227 107),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z724,(R (R Z4927 u12 12) u76 76),Z724,Z724⟩,⟨Z1630,(R Z6764 u16 16),Z1630,Z1630⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7422 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3794,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1024,(R Z5097 u78 78),Z1024,Z1024⟩,⟨Z1943,(R Z6976 u88 88),Z1943,Z1943⟩,⟨(R Z2678 u124 124),(R Z7635 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z256,(R (R Z4103 u12 12) u76 76),Z256,Z256⟩,⟨(R (R u87 Z1197 87) u88 88),Z5767,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u120 Z2081 120),Z7200,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u113 Z2924 113),(R Z7792 u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z392,(R (R Z4750 u12 12) u76 76),Z392,Z392⟩,⟨Z1501,Z6312,Z1501,Z1501⟩,⟨(R u43 Z2244 43),(R (R Z7333 u16 16) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3204⟩,⟨⟨Z813,(R (R Z4955 u12 12) u76 76),Z813,Z813⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6809 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2483,Z7445,Z2483,Z2483⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1068 u23 23),(R Z5164 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1982,(R (R (R Z7008 u30 30) u64 64) u128 128),Z1982,Z1982⟩,⟨Z2734,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z292,(R Z4172 u78 78),Z292,Z292⟩,⟨(R u91 Z1296 91),Z5855,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7236 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R Z2994 u90 90) u124 124)⟩,⟨⟨(R u26 Z476 26),Z4791,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R (R Z1566 u78 78) u90 90),(R (R (R Z6490 u64 64) u88 88) u128 128),(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R u109 Z2313 109),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u26 Z894 26),(R (R Z5011 u12 12) u76 76),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1778,(R Z6889 u88 88),Z1778,Z1778⟩,⟨(R u113 Z2515 113),Z7484,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3614⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨Z1108,Z5221,Z1108,Z1108⟩,⟨Z2008,(R (R Z7059 u16 16) u30 30),Z2008,Z2008⟩,⟨(R u120 Z2776 120),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z331,Z4596,Z331,Z331⟩,⟨(R u91 Z1388 91),Z6096,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2205,Z7268,Z2205,Z2205⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u45 Z622 45),Z4903,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u91 Z1604 91),(R (R Z6649 u64 64) u128 128),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 Z2331 45),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3380⟩,⟨⟨(R u91 (R u87 Z967 87) 91),(R (R Z5036 u12 12) u76 76),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1856,(R Z6919 u16 16),Z1856,Z1856⟩,⟨(R u113 Z2549 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1002,(R Z5072 u78 78),Z1002,Z1002⟩,⟨Z1888,(R Z6959 u88 88),Z1888,Z1888⟩,⟨Z2628,(R Z7601 u30 30),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4077 u12 12) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1185 87),Z5390,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2056,(R Z7177 u16 16),Z2056,Z2056⟩,⟨(R u120 (R u87 Z2823 87) 120),(R (R Z7765 u64 64) u128 128),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z366,Z4732,Z366,Z366⟩,⟨Z1477,(R Z6266 u16 16),Z1477,Z1477⟩,⟨(R u107 Z2232 107),(R Z7315 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3158⟩,⟨⟨(R Z748 u16 16),(R (R Z4931 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1652,(R Z6773 u16 16),Z1652,Z1652⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7426 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1031,(R Z5143 u78 78),Z1031,Z1031⟩,⟨Z1959,Z6984,Z1959,Z1959⟩,⟨(R u49 Z2693 49),(R (R (R Z7642 u64 64) u88 88) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z267,(R (R Z4117 u12 12) u76 76),Z267,Z267⟩,⟨Z1213,Z5774,Z1213,Z1213⟩,⟨Z2086,Z7217,Z2086,Z2086⟩,⟨Z2946,(R (R Z7807 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z402 u88 88),(R Z4757 u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1509,Z6320,Z1509,Z1509⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7338 u16 16) u88 88),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z4959 u12 12) u76 76),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1742,(R (R Z6838 u64 64) u128 128),Z1742,Z1742⟩,⟨(R u49 Z2490 49),Z7451,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3545⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,⟨Z1076,(R Z5170 u78 78),Z1076,Z1076⟩,⟨Z1987,Z7016,Z1987,Z1987⟩,⟨(R Z2757 u56 56),(R (R (R Z7672 u64 64) u88 88) u128 128),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z297 u78 78),Z4220,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u26 Z1310 26),Z5972,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2155,Z7240,Z2155,Z2155⟩,(R (R Z2998 u90 90) u124 124)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4854,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1571 u78 78) u90 90),Z6554,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u109 Z2317 109),(R (R Z7365 u16 16) u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3322⟩,⟨⟨Z921,(R (R Z5015 u12 12) u76 76),Z921,Z921⟩,⟨Z1782,Z6902,Z1782,Z1782⟩,⟨(R u113 Z2519 113),(R Z7502 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3619⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z3980 u78 78),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1126,Z5268,Z1126,Z1126⟩,⟨Z2021,(R (R Z7081 u64 64) u128 128),Z2021,Z2021⟩,⟨Z2780,Z7728,Z2780,Z2780⟩⟩,⟨⟨Z335,Z4615,Z335,Z335⟩,⟨(R u91 Z1394 91),(R (R Z6100 u64 64) u128 128),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u43 Z2213 43),(R (R Z7286 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3105⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4910 u12 12) u76 76) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1608,(R (R Z6712 u64 64) u128 128),Z1608,Z1608⟩,⟨(R u45 Z2335 45),(R Z7399 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3390⟩,⟨⟨(R u91 Z971 91),(R (R Z5042 u12 12) u76 76),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1866,(R Z6926 u16 16),Z1866,Z1866⟩,⟨(R u113 Z2553 113),(R Z7570 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1006,(R Z5081 u78 78),Z1006,Z1006⟩,⟨(R u45 Z1899 45),Z6963,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2651 u56 56),(R (R Z7611 u64 64) u128 128),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4082 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1189 87),Z5730,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2064,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2064,Z2064⟩,⟨(R u120 Z2872 120),(R Z7777 u30 30),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4736 u12 12) u76 76),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1493,(R Z6280 u16 16),Z1493,Z1493⟩,⟨(R u107 Z2236 107),(R Z7322 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z758,(R (R Z4937 u12 12) u76 76),Z758,Z758⟩,⟨(R Z1672 u88 88),(R Z6781 u88 88),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨Z2435,(R (R (R Z7433 u64 64) u88 88) u128 128),Z2435,Z2435⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1038 u88 88),(R Z5150 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1967,Z6997,Z1967,Z1967⟩,⟨(R u113 Z2713 113),(R Z7648 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z271,(R Z4132 u78 78),Z271,Z271⟩,⟨(R (R Z1223 u23 23) u56 56),Z5805,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2090,Z7225,Z2090,Z2090⟩,⟨(R u60 Z2958 60),(R (R Z7822 u64 64) u128 128),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z406,(R Z4761 u78 78),Z406,Z406⟩,⟨Z1515,(R Z6416 u30 30),Z1515,Z1515⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3226⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4965 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,(R Z6850 u30 30),Z1756,Z1756⟩,⟨(R u113 Z2506 113),(R Z7457 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1095,(R Z5177 u78 78),Z1095,Z1095⟩,⟨Z1991,(R (R Z7026 u64 64) u128 128),Z1991,Z1991⟩,⟨(R u120 Z2764 120),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z309,Z4340,Z309,Z309⟩,⟨(R u26 Z1317 26),Z6034,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2195,(R Z7248 u30 30),Z2195,Z2195⟩,(R u43 Z3011 43)⟩,⟨⟨(R u43 Z525 43),Z4863,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1582,(R Z6574 u30 30),Z1582,Z1582⟩,⟨(R u109 Z2323 109),(R Z7375 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3352⟩,⟨⟨(R Z931 u90 90),(R (R Z5023 u12 12) u76 76),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u107 Z1819 107),Z6907,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2525 49),(R Z7522 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3635⟩⟩,⟨⟨⟨Z179,Z4020,Z179,Z179⟩,⟨Z1130,Z5275,Z1130,Z1130⟩,⟨Z2032,(R Z7112 u88 88),Z2032,Z2032⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7734 u30 30),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z343 87),Z4632,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u91 Z1408 91),(R Z6198 u30 30),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u43 Z2218 43),(R Z7294 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u87 Z1612 87),(R Z6719 u88 88),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2339 45),(R Z7411 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3399⟩,⟨⟨Z989,(R (R Z5050 u12 12) u76 76),Z989,Z989⟩,⟨Z1875,(R Z6934 u88 88),Z1875,Z1875⟩,⟨(R u113 Z2557 113),Z7580,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z994,(R Z5063 u78 78),Z994,Z994⟩,⟨Z1881,Z6939,Z1881,Z1881⟩,⟨(R u113 Z2602 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z190,(R (R (R Z4050 u12 12) u76 76) u78 78),Z190,Z190⟩,⟨Z1141,Z5363,Z1141,Z1141⟩,⟨Z2047,(R Z7139 u30 30),Z2047,Z2047⟩,⟨(R u120 Z2816 120),Z7744,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z354,Z4687,Z354,Z354⟩,⟨Z1413,(R Z6236 u16 16),Z1413,Z1413⟩,⟨(R u43 Z2224 43),(R Z7302 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4921 u12 12) u76 76),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u91 Z1617 91),(R Z6736 u88 88),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 Z2361 109),Z7417,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3773,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,(R Z5094 u78 78),Z1018,Z1018⟩,⟨(R u109 Z1930 109),(R Z6972 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2667 120),(R (R Z7632 u64 64) u128 128),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4100 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1194 87),Z5761,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u120 Z2078 120),Z7194,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z7785 u30 30),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z386,(R (R Z4745 u12 12) u76 76),Z386,Z386⟩,⟨Z1498,Z6296,Z1498,Z1498⟩,⟨(R u107 Z2241 107),(R Z7328 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3201⟩,⟨⟨Z776,(R (R Z4947 u12 12) u76 76),Z776,Z776⟩,⟨(R (R Z1677 u88 88) u128 128),Z6801,(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨Z2476,Z7442,Z2476,Z2476⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1064 u23 23),(R Z5157 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1976,(R Z7004 u30 30),Z1976,Z1976⟩,⟨(R u113 Z2725 113),(R (R Z7655 u30 30) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z285,(R Z4166 u78 78),Z285,Z285⟩,⟨Z1254,Z5841,Z1254,Z1254⟩,⟨(R u120 Z2095 120),(R Z7230 u88 88),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z2978,(R (R Z7851 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨Z455,Z4773,Z455,Z455⟩,⟨Z1549,(R (R Z6458 u30 30) u88 88),Z1549,Z1549⟩,⟨(R u45 Z2310 45),(R (R Z7353 u16 16) u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5006 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1772,(R (R Z6880 u64 64) u128 128),Z1772,Z1772⟩,⟨(R u113 Z2511 113),(R (R Z7473 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1102,(R Z5192 u78 78),Z1102,Z1102⟩,⟨Z1996,(R Z7044 u30 30),Z1996,Z1996⟩,⟨(R u120 Z2773 120),(R (R Z7696 u64 64) u128 128),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z328,Z4572,Z328,Z328⟩,⟨(R (R u26 Z1330 26) u30 30),Z6070,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨Z2202,(R Z7261 u30 30),Z2202,Z2202⟩,(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4881,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1601,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1601,Z1601⟩,⟨(R u109 Z2328 109),(R Z7383 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3373⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R (R Z5031 u12 12) u76 76),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1849,Z6915,Z1849,Z1849⟩,⟨(R u49 Z2530 49),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,(R Z5067 u78 78),Z999,Z999⟩,⟨Z1885,Z6944,Z1885,Z1885⟩,⟨(R u113 Z2616 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z194,(R (R Z4060 u12 12) u76 76),Z194,Z194⟩,⟨(R Z1145 u88 88),Z5376,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2051,(R (R Z7162 u64 64) u128 128),Z2051,Z2051⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (R Z7758 u64 64) u128 128),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z360,Z4703,Z360,Z360⟩,⟨(R u91 Z1444 91),(R Z6256 u16 16),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u107 Z2228 107),(R Z7307 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3147 109)⟩,⟨⟨Z741,(R (R Z4928 u12 12) u76 76),Z741,Z741⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z6766 u16 16),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7423 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3795,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,(R Z5101 u78 78),Z1025,Z1025⟩,⟨Z1953,(R Z6980 u88 88),Z1953,Z1953⟩,⟨Z2681,(R Z7637 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z261,(R (R Z4104 u12 12) u76 76),Z261,Z261⟩,⟨(R (R u87 Z1198 87) u88 88),Z5769,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2082,(R (R Z7201 u64 64) u128 128),Z2082,Z2082⟩,⟨(R u113 Z2928 113),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z394,(R Z4751 u78 78),Z394,Z394⟩,⟨Z1503,(R Z6314 u30 30),Z1503,Z1503⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R Z3205 u128 128)⟩,⟨⟨Z823,(R (R Z4956 u12 12) u76 76),Z823,Z823⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6820 u30 30) u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2484 u128 128),Z7448,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1070 87),(R Z5165 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1983,Z7012,Z1983,Z1983⟩,⟨Z2751,(R Z7663 u88 88),Z2751,Z2751⟩⟩,⟨⟨(R Z294 u78 78),(R Z4184 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1299,Z5862,Z1299,Z1299⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R Z2995 u90 90) u124 124)⟩,⟨⟨(R u26 Z478 26),Z4806,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R (R Z1568 u78 78) u90 90),(R (R (R Z6492 u64 64) u88 88) u128 128),(R (R Z1568 u78 78) u90 90),(R (R Z1568 u78 78) u90 90)⟩,⟨(R u109 Z2314 109),(R (R Z7362 u16 16) u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3263⟩,⟨⟨(R u26 Z900 26),(R (R Z5012 u12 12) u76 76),(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1779,(R Z6892 u30 30),Z1779,Z1779⟩,⟨(R u113 Z2516 113),(R (R Z7485 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3615⟩⟩,⟨⟨⟨Z160,Z3885,Z160,Z160⟩,⟨Z1111,Z5260,Z1111,Z1111⟩,⟨Z2017,(R Z7062 u16 16),Z2017,Z2017⟩,⟨Z2777,Z7708,Z2777,Z2777⟩⟩,⟨⟨(R u87 Z332 87),Z4600,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u91 Z1389 91),(R (R Z6097 u64 64) u128 128),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2206,(R (R Z7271 u64 64) u128 128),Z2206,Z2206⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4904 u12 12) u76 76) u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u91 Z1605 91),Z6694,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u45 Z2332 45),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3382⟩,⟨⟨(R u87 Z968 87),(R (R Z5037 u12 12) u76 76),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1859,(R (R Z6920 u16 16) u88 88),Z1859,Z1859⟩,⟨(R u113 Z2550 113),(R Z7567 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1003,(R Z5078 u78 78),Z1003,Z1003⟩,⟨Z1889,Z6960,Z1889,Z1889⟩,⟨(R u60 Z2636 60),(R Z7603 u30 30),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4078 u12 12) u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1186 87),Z5396,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2058,(R Z7178 u16 16),Z2058,Z2058⟩,⟨(R u87 Z2833 87),(R (R Z7768 u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z369,(R (R (R Z4733 u12 12) u76 76) u78 78),Z369,Z369⟩,⟨(R Z1489 u30 30),(R Z6268 u16 16),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2233 107),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3179 u64 64)⟩,⟨⟨Z751,(R (R Z4932 u12 12) u76 76),Z751,Z751⟩,⟨Z1654,(R Z6774 u16 16),Z1654,Z1654⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7428 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1035,(R Z5146 u78 78),Z1035,Z1035⟩,⟨Z1962,Z6988,Z1962,Z1962⟩,⟨(R u49 Z2694 49),(R (R Z7643 u30 30) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z268,(R (R Z4118 u12 12) u76 76),Z268,Z268⟩,⟨Z1215,Z5781,Z1215,Z1215⟩,⟨(R u120 Z2087 120),(R Z7218 u30 30),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u60 Z2947 60),Z7813,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4758 u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1510,Z6342,Z1510,Z1510⟩,⟨(R u107 Z2269 107),(R (R Z7339 u16 16) u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3209⟩,⟨⟨(R Z827 u78 78),(R (R Z4960 u12 12) u76 76),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1748,(R Z6839 u30 30),Z1748,Z1748⟩,⟨(R u49 Z2491 49),(R (R Z7452 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1082 87),(R Z5171 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1988,Z7020,Z1988,Z1988⟩,⟨(R Z2760 u56 56),(R (R (R Z7677 u64 64) u88 88) u128 128),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4236,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u26 Z1311 26),Z5976,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2175,Z7244,Z2175,Z2175⟩,Z2999⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4858,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1572,Z6556,Z1572,Z1572⟩,⟨(R u109 Z2319 109),(R (R Z7366 u16 16) u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3325⟩,⟨⟨Z922,(R (R Z5016 u12 12) u76 76),Z922,Z922⟩,⟨(R u43 Z1789 43),Z6904,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2520 113),(R (R Z7503 u30 30) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3620⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3992,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1127,Z5269,Z1127,Z1127⟩,⟨Z2022,(R Z7098 u30 30),Z2022,Z2022⟩,⟨Z2785,(R (R Z7729 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u87 Z336 87),Z4616,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u91 Z1395 91),(R Z6170 u16 16),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u43 Z2214 43),Z7288,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4911 u12 12) u76 76) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z6713,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 Z2336 45),Z7401,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3392⟩,⟨⟨(R u91 (R u87 Z979 87) 91),(R (R Z5045 u12 12) u76 76),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1869,(R Z6928 u16 16),Z1869,Z1869⟩,⟨(R u113 Z2554 113),(R Z7576 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1007,(R Z5083 u78 78),Z1007,Z1007⟩,⟨(R u45 Z1904 45),Z6967,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u120 Z2660 120),(R (R Z7617 u64 64) u128 128),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4084 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1190 87),Z5741,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2067,Z7189,Z2067,Z2067⟩,⟨(R u120 Z2878 120),(R Z7778 u30 30),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z380,(R (R Z4740 u12 12) u76 76),Z380,Z380⟩,⟨Z1494,(R Z6286 u16 16),Z1494,Z1494⟩,⟨(R u107 Z2237 107),(R (R Z7323 u16 16) u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z772,(R (R Z4941 u12 12) u76 76),Z772,Z772⟩,⟨(R (R Z1673 u88 88) u128 128),Z6785,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R Z2457 u16 16),Z7434,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1040 u88 88),(R Z5151 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1968,Z6999,Z1968,Z1968⟩,⟨(R u113 Z2714 113),(R Z7650 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z272,(R Z4152 u78 78),Z272,Z272⟩,⟨(R (R Z1224 u23 23) u56 56),Z5806,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u120 Z2091 120),(R (R Z7226 u64 64) u128 128),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u60 (R u26 Z2959 26) 60),(R (R Z7829 u64 64) u128 128),(R u60 (R u26 Z2959 26) 60),(R u60 (R u26 Z2959 26) 60)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4763 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1516,(R (R Z6446 u64 64) u128 128),Z1516,Z1516⟩,⟨(R u45 Z2299 45),(R Z7343 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5002 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1768,(R Z6851 u30 30),Z1768,Z1768⟩,⟨(R u113 Z2507 113),(R Z7459 u30 30),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1096,(R Z5181 u78 78),Z1096,Z1096⟩,⟨Z1992,(R (R Z7030 u64 64) u128 128),Z1992,Z1992⟩,⟨Z2768,(R (R (R Z7687 u64 64) u88 88) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z315,Z4352,Z315,Z315⟩,⟨(R u26 Z1321 26),(R Z6038 u16 16),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2197,Z7253,Z2197,Z2197⟩,(R u107 Z3037 107)⟩,⟨⟨(R u43 Z530 43),Z4867,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1588,(R Z6586 u30 30),Z1588,Z1588⟩,⟨(R u109 Z2324 109),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3353⟩,⟨⟨Z932,(R (R Z5024 u12 12) u76 76),Z932,Z932⟩,⟨(R u107 Z1827 107),(R Z6908 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2526 49),Z7526,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3639⟩⟩,⟨⟨⟨Z180,Z4032,Z180,Z180⟩,⟨Z1131,Z5276,Z1131,Z1131⟩,⟨Z2038,(R (R (R Z7117 u64 64) u88 88) u128 128),Z2038,Z2038⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z7736 u30 30),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z345 87),Z4644,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u91 Z1409 91),Z6218,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u43 Z2219 43),(R (R Z7295 u16 16) u88 88),(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z665 u78 78),(R (R (R Z4915 u12 12) u76 76) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u87 Z1613 87),Z6721,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2356 109),Z7412,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3451⟩,⟨⟨Z990,(R (R Z5056 u12 12) u76 76),Z990,Z990⟩,⟨Z1876,Z6935,Z1876,Z1876⟩,⟨(R u113 Z2558 113),Z7581,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3713,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z995,(R Z5064 u78 78),Z995,Z995⟩,⟨Z1882,Z6940,Z1882,Z1882⟩,⟨(R u113 Z2603 113),Z7589,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z191 u76 76),(R (R (R Z4052 u12 12) u76 76) u78 78),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1142 u88 88),Z5373,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2048,(R Z7141 u30 30),Z2048,Z2048⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (R Z7747 u64 64) u128 128),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z356,Z4688,Z356,Z356⟩,⟨(R u60 (R u26 Z1426 26) 60),(R Z6244 u16 16),(R u60 (R u26 Z1426 26) 60),(R u60 (R u26 Z1426 26) 60)⟩,⟨(R u43 Z2225 43),(R Z7303 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3141 109)⟩,⟨⟨(R Z696 u30 30),(R (R Z4922 u12 12) u76 76),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u87 Z1618 87),(R Z6739 u30 30),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2363 109),Z7419,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1019,(R Z5095 u78 78),Z1019,Z1019⟩,⟨(R u109 Z1931 109),(R (R Z6973 u30 30) u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2670,(R Z7633 u88 88),Z2670,Z2670⟩⟩,⟨⟨Z244,(R (R Z4101 u12 12) u76 76),Z244,Z244⟩,⟨(R (R u87 Z1195 87) u88 88),Z5763,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2079,Z7195,Z2079,Z2079⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R (R Z7786 u30 30) u64 64) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z388,(R (R Z4746 u12 12) u76 76),Z388,Z388⟩,⟨Z1499,(R Z6304 u88 88),Z1499,Z1499⟩,⟨Z2242,(R Z7330 u16 16),Z2242,Z2242⟩,Z3202⟩,⟨⟨Z811,(R (R Z4950 u12 12) u76 76),Z811,Z811⟩,⟨Z1678,(R (R Z6805 u64 64) u128 128),Z1678,Z1678⟩,⟨Z2479,(R (R Z7443 u64 64) u128 128),Z2479,Z2479⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1065 u23 23),(R Z5158 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1979,(R Z7005 u30 30),Z1979,Z1979⟩,⟨(R u113 Z2726 113),(R (R Z7656 u30 30) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z286,(R Z4168 u78 78),Z286,Z286⟩,⟨(R u91 Z1292 91),Z5842,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2097,(R Z7232 u88 88),Z2097,Z2097⟩,Z2989⟩,⟨⟨Z459,Z4774,Z459,Z459⟩,⟨Z1554,(R (R Z6460 u30 30) u88 88),Z1554,Z1554⟩,⟨(R u45 Z2311 45),(R Z7357 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5007 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1774,(R (R Z6883 u64 64) u128 128),Z1774,Z1774⟩,⟨(R u113 Z2512 113),(R (R Z7478 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1105,Z5198,Z1105,Z1105⟩,⟨Z1999,(R Z7055 u16 16),Z1999,Z1999⟩,⟨(R u120 Z2774 120),(R Z7699 u30 30),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u87 Z329 87),Z4584,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u26 Z1333 26) u30 30),Z6072,(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨Z2203,(R Z7263 u30 30),Z2203,Z2203⟩,(R u60 Z3067 60)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4882,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1602,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1602,Z1602⟩,⟨Z2329,(R Z7386 u16 16),Z2329,Z2329⟩,Z3375⟩,⟨⟨(R Z959 u23 23),(R (R Z5034 u12 12) u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1850,(R (R Z6916 u64 64) u128 128),Z1850,Z1850⟩,⟨(R u49 Z2531 49),(R (R Z7556 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1000,(R Z5068 u78 78),Z1000,Z1000⟩,⟨Z1886,(R (R Z6945 u64 64) u128 128),Z1886,Z1886⟩,⟨(R u113 Z2617 113),(R Z7598 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4062 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1146,Z5377,Z1146,Z1146⟩,⟨Z2053,(R Z7175 u16 16),Z2053,Z2053⟩,⟨(R u120 Z2821 120),(R (R Z7762 u64 64) u128 128),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z363,Z4704,Z363,Z363⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R Z6258 u16 16) u30 30),(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R u107 Z2229 107),(R (R Z7308 u16 16) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z746 u16 16),(R (R Z4929 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z6767 u16 16) u88 88),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7424 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1029,(R Z5138 u78 78),Z1029,Z1029⟩,⟨Z1955,(R (R (R Z6981 u64 64) u88 88) u128 128),Z1955,Z1955⟩,⟨(R u49 Z2682 49),(R Z7639 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z262,(R (R Z4114 u12 12) u76 76),Z262,Z262⟩,⟨(R (R u87 Z1199 87) u88 88),Z5772,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u120 Z2083 120),(R Z7215 u88 88),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u113 Z2937 113),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z397,(R Z4752 u78 78),Z397,Z397⟩,⟨Z1506,(R Z6316 u30 30),Z1506,Z1506⟩,⟨(R u43 Z2247 43),(R (R Z7336 u16 16) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R Z4957 u12 12) u76 76),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6824 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2485 u128 128),Z7449,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1071 87),(R Z5166 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1984,Z7014,Z1984,Z1984⟩,⟨Z2754,(R Z7665 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R Z295 u78 78),(R Z4187 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1305 u90 90),Z5868,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7238,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4812,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R Z1569 u78 78),(R (R Z6530 u64 64) u128 128),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u109 Z2315 109),(R (R Z7363 u16 16) u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3317⟩,⟨⟨(R u26 Z901 26),(R (R Z5013 u12 12) u76 76),(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1780,Z6895,Z1780,Z1780⟩,⟨(R u113 Z2517 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3616⟩⟩,⟨⟨⟨Z164,Z3954,Z164,Z164⟩,⟨Z1114,Z5263,Z1114,Z1114⟩,⟨Z2018,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2018,Z2018⟩,⟨Z2778,(R (R Z7722 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z333,Z4604,Z333,Z333⟩,⟨(R u91 Z1390 91),(R (R Z6098 u64 64) u128 128),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u43 Z2210 43),Z7276,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4905 u12 12) u76 76) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1606 87),(R (R Z6700 u64 64) u128 128),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2333 45),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3385⟩,⟨⟨(R u87 Z969 87),(R (R Z5040 u12 12) u76 76),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1861,(R (R Z6923 u16 16) u30 30),Z1861,Z1861⟩,⟨(R u113 Z2551 113),(R Z7568 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,(R Z5079 u78 78),Z1004,Z1004⟩,⟨Z1890,Z6961,Z1890,Z1890⟩,⟨(R u60 Z2642 60),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4079 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1187 87),Z5487,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2060,(R (R Z7179 u16 16) u30 30),Z2060,Z2060⟩,⟨(R u120 Z2867 120),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z372,(R (R Z4734 u12 12) u76 76),Z372,Z372⟩,⟨(R Z1490 u30 30),(R Z6269 u16 16),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2234 107),(R (R Z7320 u16 16) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z752,(R (R Z4935 u12 12) u76 76),Z752,Z752⟩,⟨Z1657,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1657,Z1657⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7429 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1036 u88 88),(R Z5147 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1964,(R (R Z6991 u64 64) u128 128),Z1964,Z1964⟩,⟨(R u113 Z2708 113),(R Z7644 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z269,(R (R Z4119 u12 12) u76 76),Z269,Z269⟩,⟨Z1218,Z5782,Z1218,Z1218⟩,⟨Z2088,Z7219,Z2088,Z2088⟩,⟨(R u60 Z2949 60),(R (R Z7814 u64 64) u128 128),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4759 u78 78),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1513,(R (R Z6346 u64 64) u128 128),Z1513,Z1513⟩,⟨(R u107 Z2270 107),(R (R Z7340 u16 16) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z828 u76 76),(R (R Z4961 u12 12) u76 76),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1754,(R (R Z6847 u64 64) u128 128),Z1754,Z1754⟩,⟨(R u49 Z2495 49),(R Z7455 u30 30),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1083 87),(R Z5173 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1989,(R (R Z7021 u64 64) u128 128),Z1989,Z1989⟩,⟨(R u120 Z2762 120),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z299 u78 78),Z4280,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u26 Z1315 26),(R Z5984 u88 88),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2176,Z7246,Z2176,Z2176⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4859,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1575,(R (R Z6566 u64 64) u128 128),Z1575,Z1575⟩,⟨(R u109 Z2321 109),(R (R Z7368 u16 16) u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3328⟩,⟨⟨Z925,(R (R Z5019 u12 12) u76 76),Z925,Z925⟩,⟨(R u107 Z1815 107),(R Z6905 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),(R Z7507 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3632⟩⟩,⟨⟨⟨Z173,Z4012,Z173,Z173⟩,⟨Z1128,Z5271,Z1128,Z1128⟩,⟨Z2025,(R (R Z7106 u64 64) u128 128),Z2025,Z2025⟩,⟨Z2787,(R (R Z7731 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z340 87),Z4620,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u91 Z1397 91),(R Z6172 u16 16),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u43 Z2216 43),(R (R Z7289 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4912 u12 12) u76 76) u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u91 Z1610 91),(R Z6715 u16 16),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u45 Z2337 45),Z7406,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3393⟩,⟨⟨(R u91 (R u87 Z980 87) 91),(R (R Z5046 u12 12) u76 76),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1870,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1870,Z1870⟩,⟨(R u113 Z2555 113),(R (R (R Z7577 u64 64) u88 88) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1008,(R Z5087 u78 78),Z1008,Z1008⟩,⟨(R u109 Z1918 109),Z6969,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2661 120),(R (R Z7626 u64 64) u128 128),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4088 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1191 87),Z5753,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2072 u56 56),Z7191,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R (R Z7781 u30 30) u64 64) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z381,(R (R Z4741 u12 12) u76 76),Z381,Z381⟩,⟨Z1495,(R Z6288 u16 16),Z1495,Z1495⟩,⟨(R u107 Z2238 107),(R Z7325 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3189⟩,⟨⟨Z773,(R (R Z4942 u12 12) u76 76),Z773,Z773⟩,⟨(R Z1674 u128 128),Z6788,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7435 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3825,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1041 u88 88),(R Z5152 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1969,(R (R Z7000 u64 64) u128 128),Z1969,Z1969⟩,⟨(R u113 Z2718 113),(R (R (R Z7651 u64 64) u88 88) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z273,(R Z4156 u78 78),Z273,Z273⟩,⟨(R (R Z1225 u23 23) u56 56),Z5816,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u120 Z2092 120),(R Z7227 u88 88),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u60 (R u26 Z2961 26) 60),(R (R Z7836 u64 64) u128 128),(R u60 (R u26 Z2961 26) 60),(R u60 (R u26 Z2961 26) 60)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4766 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1517,(R (R Z6448 u64 64) u128 128),Z1517,Z1517⟩,⟨(R u45 Z2300 45),(R (R Z7344 u16 16) u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5003 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1769,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1769,Z1769⟩,⟨(R u113 Z2508 113),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3877,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1098,(R Z5182 u78 78),Z1098,Z1098⟩,⟨Z1993,Z7032,Z1993,Z1993⟩,⟨Z2770,(R Z7688 u30 30),Z2770,Z2770⟩⟩,⟨⟨(R Z321 u23 23),Z4556,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u26 Z1322 26),Z6062,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2198,Z7255,Z2198,Z2198⟩,(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨(R u107 Z551 107),Z4868,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z6594 u30 30),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2325 109),(R Z7377 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3357⟩,⟨⟨(R Z933 u90 90),(R (R Z5027 u12 12) u76 76),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u107 Z1828 107),Z6909,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2527 49),(R (R Z7530 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3641⟩⟩,⟨⟨⟨Z186,Z4044,Z186,Z186⟩,⟨Z1138,Z5279,Z1138,Z1138⟩,⟨Z2043,(R Z7119 u30 30),Z2043,Z2043⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z7739 u30 30),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R u87 Z346 87),Z4648,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u91 Z1410 91),Z6226,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u43 Z2221 43),(R Z7297 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z4916 u12 12) u76 76) u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1614,(R Z6722 u30 30),Z1614,Z1614⟩,⟨(R u109 Z2357 109),Z7413,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3452⟩,⟨⟨Z991,(R Z5057 u78 78),Z991,Z991⟩,⟨Z1877,Z6936,Z1877,Z1877⟩,⟨(R u49 Z2576 49),Z7583,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z996,(R Z5065 u78 78),Z996,Z996⟩,⟨Z1883,Z6942,Z1883,Z1883⟩,⟨(R u113 Z2604 113),Z7593,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z192 u76 76),(R (R Z4054 u12 12) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1143 u88 88),Z5374,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2049,(R Z7143 u30 30),Z2049,Z2049⟩,⟨(R u120 Z2818 120),(R (R Z7753 u64 64) u128 128),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z357,Z4692,Z357,Z357⟩,⟨(R u60 (R u26 Z1428 26) 60),(R (R Z6248 u16 16) u88 88),(R u60 (R u26 Z1428 26) 60),(R u60 (R u26 Z1428 26) 60)⟩,⟨(R u107 Z2226 107),(R Z7304 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4926 u12 12) u76 76),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1625,(R (R Z6763 u64 64) u128 128),Z1625,Z1625⟩,⟨(R Z2381 u78 78),Z7421,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3460⟩⟩,⟨⟨⟨Z35,Z3793,Z35,Z35⟩,⟨Z1023,(R Z5096 u78 78),Z1023,Z1023⟩,⟨Z1939,(R Z6974 u88 88),Z1939,Z1939⟩,⟨(R u120 Z2673 120),(R (R Z7634 u30 30) u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z247,(R (R Z4102 u12 12) u76 76),Z247,Z247⟩,⟨(R (R u87 Z1196 87) u88 88),Z5766,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2080,Z7196,Z2080,Z2080⟩,⟨(R u113 Z2921 113),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z390,(R (R Z4749 u12 12) u76 76),Z390,Z390⟩,⟨Z1500,Z6306,Z1500,Z1500⟩,⟨(R u43 Z2243 43),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3203⟩,⟨⟨Z812,(R (R Z4951 u12 12) u76 76),Z812,Z812⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6807,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2482 u128 128),(R Z7444 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1067,(R Z5160 u78 78),Z1067,Z1067⟩,⟨Z1981,(R Z7007 u30 30),Z1981,Z1981⟩,⟨Z2731,(R (R Z7658 u30 30) u88 88),Z2731,Z2731⟩⟩,⟨⟨Z289,(R Z4170 u78 78),Z289,Z289⟩,⟨(R u91 Z1293 91),Z5852,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7234 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u26 Z465 26),Z4776,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1560,(R Z6486 u88 88),Z1560,Z1560⟩,⟨(R u45 Z2312 45),(R Z7360 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3261 u128 128)⟩,⟨⟨Z883,(R (R Z5010 u12 12) u76 76),Z883,Z883⟩,⟨Z1775,(R Z6885 u16 16),Z1775,Z1775⟩,⟨(R u113 Z2513 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3613⟩⟩,⟨⟨⟨Z139,Z3882,Z139,Z139⟩,⟨Z1107,Z5203,Z1107,Z1107⟩,⟨Z2006,(R (R Z7056 u16 16) u88 88),Z2006,Z2006⟩,⟨(R u120 Z2775 120),(R Z7703 u30 30),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z330,Z4592,Z330,Z330⟩,⟨(R u91 Z1387 91),Z6094,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2204,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2204,Z2204⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z618,Z4892,Z618,Z618⟩,⟨(R u91 (R u87 Z1603 87) 91),Z6616,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u45 Z2330 45),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3378⟩,⟨⟨(R Z960 u27 27),(R (R Z5035 u12 12) u76 76),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1853,(R Z6917 u16 16),Z1853,Z1853⟩,⟨(R u49 Z2532 49),(R (R Z7560 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1001,(R Z5071 u78 78),Z1001,Z1001⟩,⟨Z1887,(R (R Z6958 u64 64) u128 128),Z1887,Z1887⟩,⟨Z2626,(R Z7599 u30 30),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4064 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1147 u88 88),Z5381,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2054,(R (R Z7176 u16 16) u88 88),Z2054,Z2054⟩,⟨(R u120 (R u87 Z2822 87) 120),Z7764,(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z365,Z4708,Z365,Z365⟩,⟨Z1466,(R (R Z6260 u16 16) u30 30),Z1466,Z1466⟩,⟨(R u107 Z2230 107),(R (R Z7311 u16 16) u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z747 u16 16),(R (R Z4930 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z6770 u16 16) u30 30),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7425 u30 30) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1030,(R Z5142 u78 78),Z1030,Z1030⟩,⟨Z1956,Z6982,Z1956,Z1956⟩,⟨(R u49 Z2688 49),(R Z7641 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z263,(R (R Z4116 u12 12) u76 76),Z263,Z263⟩,⟨Z1212,Z5773,Z1212,Z1212⟩,⟨(R u120 Z2085 120),Z7216,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z2942,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R Z400 u88 88),(R Z4753 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1507,Z6318,Z1507,Z1507⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7337 u16 16) u88 88),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R Z3207 u128 128)⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R Z4958 u12 12) u76 76),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1731,(R (R (R Z6828 u64 64) u88 88) u128 128),Z1731,Z1731⟩,⟨(R Z2486 u128 128),Z7450,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1072 87),(R Z5167 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1985,(R (R Z7015 u64 64) u128 128),Z1985,Z1985⟩,⟨(R Z2756 u56 56),(R (R (R Z7666 u64 64) u88 88) u128 128),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z296,(R Z4188 u78 78),Z296,Z296⟩,⟨(R u26 Z1309 26),(R (R Z5950 u64 64) u128 128),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7239 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2997 u90 90)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4849,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1570 u78 78) u90 90),(R (R Z6532 u64 64) u128 128),(R (R Z1570 u78 78) u90 90),(R (R Z1570 u78 78) u90 90)⟩,⟨(R u109 Z2316 109),(R (R Z7364 u16 16) u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3318⟩,⟨⟨Z906,(R (R Z5014 u12 12) u76 76),Z906,Z906⟩,⟨Z1781,(R (R Z6900 u64 64) u128 128),Z1781,Z1781⟩,⟨(R u113 Z2518 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3618⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z3976 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1120 u30 30),Z5267,(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨Z2020,(R Z7073 u30 30),Z2020,Z2020⟩,⟨Z2779,(R (R Z7726 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R u87 Z334 87),Z4613,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u91 Z1391 91),(R (R Z6099 u64 64) u128 128),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u43 Z2212 43),(R (R Z7282 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u45 Z638 45),(R (R (R Z4906 u12 12) u76 76) u78 78),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u87 Z1607 87),(R (R Z6710 u64 64) u128 128),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2334 45),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3388⟩,⟨⟨(R u91 Z970 91),(R (R Z5041 u12 12) u76 76),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1862,(R Z6925 u16 16),Z1862,Z1862⟩,⟨(R u113 Z2552 113),(R (R Z7569 u30 30) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,(R Z5080 u78 78),Z1005,Z1005⟩,⟨(R u45 Z1892 45),(R Z6962 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u60 Z2648 60),Z7610,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4080 u12 12) u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1188 87),Z5493,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2062,(R Z7186 u16 16),Z2062,Z2062⟩,⟨(R u120 Z2869 120),(R Z7776 u30 30),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4735 u12 12) u76 76),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1491 u30 30),(R Z6278 u16 16),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2235 107),(R Z7321 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z753,(R (R Z4936 u12 12) u76 76),Z753,Z753⟩,⟨Z1663,Z6779,Z1663,Z1663⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7432 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1037 u88 88),(R Z5149 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1965,Z6993,Z1965,Z1965⟩,⟨(R u113 Z2712 113),(R Z7647 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z270,(R (R Z4120 u12 12) u76 76),Z270,Z270⟩,⟨(R Z1222 u23 23),Z5802,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u120 Z2089 120),Z7223,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u60 (R u26 Z2950 26) 60),Z7821,(R u60 (R u26 Z2950 26) 60),(R u60 (R u26 Z2950 26) 60)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4760 u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1514,(R (R Z6348 u64 64) u128 128),Z1514,Z1514⟩,⟨(R u107 Z2273 107),(R (R Z7341 u16 16) u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3211⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z4964 u12 12) u76 76),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1755,(R Z6849 u30 30),Z1755,Z1755⟩,⟨(R u49 Z2505 49),(R Z7456 u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1093,(R Z5176 u78 78),Z1093,Z1093⟩,⟨Z1990,Z7025,Z1990,Z1990⟩,⟨(R u120 Z2763 120),(R Z7683 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z300,Z4284,Z300,Z300⟩,⟨(R u26 Z1316 26),Z5992,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2178,(R (R Z7247 u64 64) u128 128),Z2178,Z2178⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z512,Z4860,Z512,Z512⟩,⟨Z1576,(R (R Z6568 u64 64) u128 128),Z1576,Z1576⟩,⟨(R u109 Z2322 109),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3351⟩,⟨⟨(R Z930 u90 90),(R (R Z5020 u12 12) u76 76),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u107 Z1818 107),Z6906,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2523 49),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3633⟩⟩,⟨⟨⟨Z174,Z4016,Z174,Z174⟩,⟨Z1129,Z5272,Z1129,Z1129⟩,⟨Z2026,(R (R Z7109 u30 30) u88 88),Z2026,Z2026⟩,⟨Z2804,(R (R Z7732 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z341,Z4624,Z341,Z341⟩,⟨(R u91 Z1407 91),(R Z6186 u88 88),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u43 Z2217 43),(R (R Z7292 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4913 u12 12) u76 76) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u91 Z1611 91),Z6716,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 Z2338 45),(R (R Z7410 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3397⟩,⟨⟨(R u91 Z982 91),(R (R Z5049 u12 12) u76 76),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1873,Z6933,Z1873,Z1873⟩,⟨(R u113 Z2556 113),Z7578,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3765,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1009,(R Z5091 u78 78),Z1009,Z1009⟩,⟨(R u109 Z1924 109),(R (R Z6970 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2664,Z7628,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4092 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1192 87),Z5754,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2075 u56 56),Z7192,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7782 u30 30),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z383,(R (R Z4742 u12 12) u76 76),Z383,Z383⟩,⟨Z1496,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1496,Z1496⟩,⟨(R u107 Z2239 107),(R Z7326 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3191⟩,⟨⟨Z774,(R (R Z4944 u12 12) u76 76),Z774,Z774⟩,⟨(R (R Z1675 u88 88) u128 128),(R (R Z6792 u64 64) u128 128),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7436,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1042,(R Z5155 u78 78),Z1042,Z1042⟩,⟨Z1972,(R Z7002 u30 30),Z1972,Z1972⟩,⟨(R u113 Z2719 113),(R (R Z7653 u30 30) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z276,(R Z4158 u78 78),Z276,Z276⟩,⟨(R (R Z1226 u23 23) u56 56),Z5827,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2093,(R Z7228 u88 88),Z2093,Z2093⟩,⟨(R u60 (R u26 Z2962 26) 60),(R (R Z7842 u64 64) u128 128),(R u60 (R u26 Z2962 26) 60),(R u60 (R u26 Z2962 26) 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4767 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1518,(R Z6454 u88 88),Z1518,Z1518⟩,⟨(R u45 Z2301 45),(R Z7351 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5004 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1770,(R (R Z6868 u64 64) u128 128),Z1770,Z1770⟩,⟨(R u113 Z2509 113),Z7464,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1099,(R Z5185 u78 78),Z1099,Z1099⟩,⟨Z1994,(R (R Z7033 u64 64) u128 128),Z1994,Z1994⟩,⟨(R u120 Z2771 120),Z7693,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z323 u23 23),Z4560,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u26 Z1323 26),(R Z6066 u30 30),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2200,(R (R Z7256 u64 64) u128 128),Z2200,Z2200⟩,(R u107 Z3042 107)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4874,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u91 Z1599 91),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u109 Z2326 109),(R Z7381 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3359⟩,⟨⟨(R Z934 u90 90),(R (R Z5028 u12 12) u76 76),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1833,Z6910,Z1833,Z1833⟩,⟨(R u49 Z2528 49),(R Z7533 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3654⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4045,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1139,Z5292,Z1139,Z1139⟩,⟨Z2044,Z7135,Z2044,Z2044⟩,⟨(R (R Z2812 u23 23) u56 56),(R (R (R Z7740 u30 30) u64 64) u128 128),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z348,Z4676,Z348,Z348⟩,⟨(R u91 Z1411 91),(R (R Z6230 u64 64) u128 128),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u43 Z2222 43),(R (R Z7298 u16 16) u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4919 u12 12) u76 76) u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R (R Z6730 u64 64) u128 128),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 Z2358 109),(R Z7414 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3454⟩,⟨⟨Z992,(R Z5058 u78 78),Z992,Z992⟩,⟨Z1879,(R Z6937 u30 30),Z1879,Z1879⟩,⟨(R u49 Z2579 49),Z7584,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31989 ok31989)
