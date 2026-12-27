import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s40550 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 8781587028970692018232) (lf 57349)) (node (lf 1269787) (lf 837748699420655632) (lf 1269787) (lf 1269787)) (node (lf 97926681115943859833552900) (lf 864790090944610356) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 7674611221371986198536) (lf 1892581) (lf 1892581))) (node (node (lf 4899151881) (lf 3506553) (lf 4899151881) (lf 4899151881)) (node (lf 3825606693) (lf 954846689523630104) (lf 3825606693) (lf 3825606693)) (node (lf 13758980235) (lf 950340894362599432) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 140748226936846) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892722831) (lf 98966985670684) (lf 13892722831) (lf 13892722831)) (node (lf 11289920815357093109794) (lf 86867861291036) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 53331750395921) (lf 116010423418930) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023667) (lf 828755800662409258) (lf 2023667) (lf 2023667))) (node (node (lf 15944596496389) (lf 1144013272338382900) (lf 15944596496389) (lf 15944596496389)) (node (lf 4362543129) (lf 7379535385880762466334) (lf 4362543129) (lf 4362543129)) (node (lf 5973385241) (lf 140751649767472) (lf 5973385241) (lf 5973385241)) (node (lf 3227913) (lf 1044936279626022948) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204363) (lf 3391821) (lf 1099005866386817104) (lf 1204363)) (node (lf 10551960982613777399822) (lf 810742500590780432) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302198343) (lf 7600923351756606799930) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 9002947931467330224136) (lf 1876069) (lf 1876069))) (node (node (lf 2885787659) (lf 878288798419763216) (lf 2885787659) (lf 2885787659)) (node (lf 129204227498123) (lf 900814493675225112) (lf 129204227498123) (lf 129204227498123)) (node (lf 100344827939109294114897932) (lf 950373879711924232) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735147) (lf 1071944682177413140) (lf 8523735147) (lf 8523735147))) (node (node (lf 26939175837705) (lf 13087014940) (lf 26939175837705) (lf 26939175837705)) (node (lf 7852171315) (lf 954862082686615580) (lf 7852171315) (lf 7852171315)) (node (lf 679955) (lf 950352990869733412) (lf 679955) (lf 679955)) (node (lf 2089211) (lf 97867272798258) (lf 2089211) (lf 2089211))) (node (node (lf 117110136283269) (lf 900825489529700416) (lf 117110136283269) (lf 117110136283269)) (node (lf 102816283967642) (lf 9371864810638310735902) (lf 102816283967642) (lf 102816283967642)) (node (lf 1007691) (lf 116011630624830) (lf 1007691) (lf 1007691)) (node (lf 3326229) (lf 1153022670817132582) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 4630814725) (lf 4630814725)) (node (lf 105563922088080) (lf 7527109330774125920272) (lf 105563922088080) (lf 105563922088080)) (node (lf 12101460469257547055112) (lf 9371900854828492554298) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 15369543845) (lf 1062937482385784844) (lf 15369543845) (lf 15369543845))) (node (node (lf 15944059559941) (lf 1143993478645309456) (lf 15944059559941) (lf 15944059559941)) (node (lf 8707655931444491223180) (lf 7600896311467144855576) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 950367282910494732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449747505) (lf 1044936278552281108) (lf 7449747505) (lf 7449747505))) (node (node (lf 114910844559503) (lf 1144021518340046878) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702322573461) (lf 918844280247222300) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406036) (lf 1004403883113906214) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140754267570412) (lf 114359947362366) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 10671546515) (lf 1144024269602144328) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244511) (lf 954865387127341114) (lf 35738356244511) (lf 35738356244511)) (node (lf 1663131) (lf 17181769951) (lf 1663131) (lf 1663131)) (node (lf 3490079) (lf 6789203556619568693296) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 9597689991) (lf 9597689991)) (node (lf 1026919682631049378) (lf 7600977371862391160848) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128107668906121) (lf 1144019866924875840) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108541542600) (lf 140746884104204) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 918828891648401546) (lf 864774695634100248) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1071953479747289230) (lf 918817893310365720) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8781650092016033906830) (lf 1004399483859370004) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852564565) (lf 1098968479770247204) (lf 7852564565) (lf 7852564565))) (node (node (lf 7674638256168252833928) (lf 139651064365182) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16577355943) (lf 864785697058848798) (lf 16577355943) (lf 16577355943)) (node (lf 1777863) (lf 950373881993625642) (lf 1777863) (lf 1777863)) (node (lf 1153061709118554334) (lf 1071986464424575084) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 101715094462601) (lf 139648916504672) (lf 101715094462601) (lf 101715094462601)) (node (lf 140750441873568) (lf 113261241172046) (lf 140750441873568) (lf 140750441873568)) (node (lf 778271) (lf 765699906710355976) (lf 778271) (lf 778271)) (node (lf 3260715) (lf 1044949474571059248) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 8781713129760258621496) (lf 155655)) (node (lf 10671579283) (lf 927820693310242832) (lf 10671579283) (lf 10671579283)) (node (lf 125908377215173) (lf 7600977391653600460852) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 1153018270757289992) (lf 1876131) (lf 1876131))) (node (node (lf 110511187370119) (lf 3416479) (lf 110511187370119) (lf 110511187370119)) (node (lf 1333096278577676296) (lf 6641539518842936737816) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 44535388921869) (lf 950350789967396872) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 140747018321934) (lf 1941613) (lf 1941613))) (node (node (lf 10671480967) (lf 107214866432028) (lf 10671480967) (lf 10671480967)) (node (lf 12148170899) (lf 105564659515420) (lf 12148170899) (lf 12148170899)) (node (lf 5436416017) (lf 14966587454) (lf 5436416017) (lf 5436416017)) (node (lf 7986913337) (lf 140748898172970) (lf 7986913337) (lf 7986913337))) (node (node (lf 46731190509573) (lf 864793393975787578) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953526425) (lf 837756398552432670) (lf 12953526425) (lf 12953526425)) (node (lf 729161) (lf 127557510250546) (lf 729161) (lf 729161)) (node (lf 3293453) (lf 7674728330355460833316) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3457359) (lf 1153055658985029712) (lf 1597587)) (node (lf 8191075032088930599054) (lf 954857688666898448) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13893181639) (lf 7600959380553625829434) (lf 13893181639) (lf 13893181639)) (node (lf 7852564549) (lf 720654015100207116) (lf 7852564549) (lf 7852564549))) (node (node (lf 9597722763) (lf 837748699420712976) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292645) (lf 1144008873553674264) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 127558315212808) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735119) (lf 6789140490831622602772) (lf 8523735119) (lf 8523735119))) (node (node (lf 10035389073414974177288) (lf 837756396002107422) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3825639445) (lf 900822184887795740) (lf 3825639445) (lf 3825639445)) (node (lf 1728659) (lf 122606552858660) (lf 1728659) (lf 1728659)) (node (lf 17114816755) (lf 1071954578587369522) (lf 17114816755) (lf 17114816755))) (node (node (lf 7822230218758660702340) (lf 918841539252813888) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1126002723126591642) (lf 9371900839435329765406) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827037) (lf 130856044576830) (lf 1827037) (lf 1827037)) (node (lf 3473689) (lf 140753058971686) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 352291) (lf 9371783738148436525072) (lf 352291) (lf 352291)) (node (lf 128106595147973) (lf 7822320312737077985344) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 765688906628022284) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887797105876965343236) (lf 83565232750616) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879669927) (lf 7379562404179991855128) (lf 11879669927) (lf 11879669927)) (node (lf 100949364644900102929465358) (lf 950340894765252622) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657385143260282928) (lf 1153035863748902932) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 97317584773261) (lf 107214867365946) (lf 97317584773261) (lf 97317584773261)) (node (lf 134702322458773) (lf 1144024264971190300) (lf 134702322458773) (lf 134702322458773)) (node (lf 974937) (lf 127558315458598) (lf 974937) (lf 974937)) (node (lf 140753864851676) (lf 936856485370658884) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 1237127) (lf 112163273048140) (lf 1237127) (lf 1237127)) (node (lf 1432213955031851066) (lf 918839888643194944) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 6510321749) (lf 720652915320127496) (lf 6510321749) (lf 6510321749)) (node (lf 3227941) (lf 7674674293757002055728) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (node (lf 1368103) (lf 9371873810140984098832) (lf 1368103) (lf 1368103)) (node (lf 8560262138234951729288) (lf 954873078608461896) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925227) (lf 1044949472155140108) (lf 1925227) (lf 1925227))) (node (node (lf 17043571204107) (lf 900827138058944536) (lf 17043571204107) (lf 17043571204107)) (node (lf 1450033) (lf 9371873814539030609944) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 122605479116820) (lf 5436465229) (lf 5436465229)) (node (lf 16443662517) (lf 801732003874881574) (lf 16443662517) (lf 16443662517))) (node (node (lf 82814444134824463330082835) (lf 878304193998700596) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1107986675349635222) (lf 954857689606422558) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 2023635) (lf 1098994318964588586) (lf 2023635) (lf 2023635)) (node (lf 17249059008) (lf 1044926384021225508) (lf 17249059008) (lf 17249059008))) (node (node (lf 101715094446217) (lf 774702708455309328) (lf 101715094446217) (lf 101715094446217)) (node (lf 614467) (lf 139649520484448) (lf 614467) (lf 614467)) (node (lf 12986944728738600517712) (lf 87970057535496) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195187) (lf 1099005864239333424) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 17181769790) (lf 1138821)) (node (lf 12550627467) (lf 774706006990241808) (lf 12550627467) (lf 12550627467)) (node (lf 117111747289221) (lf 7822347327737772490804) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 1044936277746974728) (lf 1892515) (lf 1892515))) (node (node (lf 110511187435657) (lf 3441023) (lf 110511187435657) (lf 110511187435657)) (node (lf 1342130965958639626) (lf 7526983234382605828120) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 44535388872717) (lf 1004399483054063624) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726061) (lf 738678309751390228) (lf 15906726061) (lf 15906726061))) (node (node (lf 7600770206283894702214) (lf 109964249595932) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550824083) (lf 116559775957020) (lf 12550824083) (lf 12550824083)) (node (lf 114912858284177) (lf 15570985120) (lf 114912858284177) (lf 114912858284177)) (node (lf 206716105588792) (lf 882802294725836848) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 83418980840616371454885892) (lf 918841538850160698) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228341811) (lf 7600923336363444011038) (lf 4228341811) (lf 4228341811)) (node (lf 14564368537) (lf 116010825269304) (lf 14564368537) (lf 14564368537)) (node (lf 3440913) (lf 1153035864822644772) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 1409359877) (lf 1409359877)) (node (lf 999886538786652302) (lf 7084360451406527102992) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 13893165191) (lf 7600977394952135344186) (lf 13893165191) (lf 13893165191)) (node (lf 16443580645) (lf 1044916486805815308) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403045515) (lf 864780748316999696) (lf 10403045515) (lf 10403045515)) (node (lf 130303739125925) (lf 7527082313574408159256) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 140752454746120) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943823) (lf 1153011674492731412) (lf 16040943823) (lf 16040943823))) (node (node (lf 79724190736521) (lf 878307491057238046) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852171301) (lf 102261024309276) (lf 7852171301) (lf 7852171301)) (node (lf 102762089264516544363790356) (lf 127558315442212) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846250171) (lf 882806692772347960) (lf 16846250171) (lf 16846250171))) (node (node (lf 2080579607) (lf 954870336271843392) (lf 2080579607) (lf 2080579607)) (node (lf 3959857181) (lf 900818893063913524) (lf 3959857181) (lf 3959857181)) (node (lf 1810587) (lf 140752455237700) (lf 1810587) (lf 1810587)) (node (lf 3391773) (lf 1044936280028676138) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 1400995) (lf 7822284257551779889168) (lf 1400995) (lf 1400995)) (node (lf 119311039013061) (lf 7822338327135587500096) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 1153018271025725452) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787531) (lf 878288798956634136) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040468647) (lf 864774697781821464) (lf 16040468647) (lf 16040468647)) (node (lf 131405666967695) (lf 950352989393338382) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852679219) (lf 747687708834709540) (lf 7852679219) (lf 7852679219))) (node (node (lf 114909770817673) (lf 113262785298510) (lf 114909770817673) (lf 114909770817673)) (node (lf 1098977826827436180) (lf 1144026463994478620) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 679959) (lf 140751649685542) (lf 679959) (lf 679959)) (node (lf 14093884496544902398014) (lf 1062963872007028816) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10330428896601853558792) (lf 113262784675918) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362543153) (lf 1144019870012129344) (lf 4362543153) (lf 4362543153)) (node (lf 6241820701) (lf 1044912088490803208) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 1153022671488221232) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3277173) (lf 13356032135) (lf 13356032135)) (node (lf 15503515783) (lf 711652306021744664) (lf 15503515783) (lf 15503515783)) (node (lf 5302231115) (lf 927853679867445324) (lf 5302231115) (lf 5302231115)) (node (lf 7449960523) (lf 1099005861823414284) (lf 7449960523) (lf 7449960523))) (node (node (lf 43432789794823) (lf 107212585041944) (lf 43432789794823) (lf 43432789794823)) (node (lf 4362477585) (lf 94568603435036) (lf 4362477585) (lf 4362477585)) (node (lf 44535523123217) (lf 1062965520469164052) (lf 44535523123217) (lf 44535523123217)) (node (lf 16443416757) (lf 936839992696242214) (lf 16443416757) (lf 16443416757))) (node (node (lf 12013723795) (lf 878307492533633076) (lf 12013723795) (lf 12013723795)) (node (lf 4362543157) (lf 7084360459103108497438) (lf 4362543157) (lf 4362543157)) (node (lf 1826967) (lf 1004403883784994864) (lf 1826967) (lf 1826967)) (node (lf 3252619) (lf 7674638258362913259556) (lf 3252619) (lf 3252619))) (node (node (lf 119307817394313) (lf 7526956208386795044880) (lf 119307817394313) (lf 119307817394313)) (node (lf 1613893) (lf 7600896326860307644468) (lf 1613893) (lf 1613893)) (node (lf 1585320401457315920) (lf 1071944681372106760) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391803) (lf 140749434241074) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3490121) (lf 140753059217476) (lf 1138823)) (node (lf 1302559) (lf 7600770206279531741200) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 9371900851529957670964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 7674728314962298044424) (lf 1990851) (lf 1990851))) (node (node (lf 900803497552822404) (lf 113262784528419) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11611234443) (lf 9371657641756916432920) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 116007604043784) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 828750302298963988) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361898509) (lf 113262784528412) (lf 44531361898509) (lf 44531361898509)) (node (lf 1482805) (lf 864790088797028380) (lf 1482805) (lf 1482805)) (node (lf 114912791199888) (lf 17181597856) (lf 114912791199888) (lf 114912791199888)) (node (lf 8523833451) (lf 1071953479075741744) (lf 8523833451) (lf 8523833451))) (node (node (lf 117110136283283) (lf 102265520914490) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638576115755) (lf 7822320294045380313118) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007709) (lf 127558315606072) (lf 1007709) (lf 1007709)) (node (lf 3178773) (lf 1153055656032239652) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 2483134469) (lf 2483134469)) (node (lf 106113677861009) (lf 810727104206766096) (lf 106113677861009) (lf 106113677861009)) (node (lf 40136939708425) (lf 7822347331036307374138) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 801728703997820940) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 954870333050617872) (lf 13624500363) (lf 13624500363)) (node (lf 130304007577741) (lf 9371756720948718764056) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 1004399483322499084) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718415) (lf 6789203541226405904404) (lf 17114718415) (lf 17114718415))) (node (node (lf 97316511015049) (lf 954852741804097566) (lf 97316511015049) (lf 97316511015049)) (node (lf 101716973740181) (lf 927847081589604380) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 140752454975524) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248985325) (lf 1071957877122252856) (lf 17248985325) (lf 17248985325))) (node (node (lf 10268893331) (lf 107215269396544) (lf 10268893331) (lf 10268893331)) (node (lf 1423172670513905692) (lf 98967590010932) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 1728715) (lf 140752455336016) (lf 1728715) (lf 1728715)) (node (lf 3359007) (lf 1153029268155433002) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3342691) (lf 1006706695) (lf 1006706695)) (node (lf 99517413499013) (lf 7600959357463881646096) (lf 99517413499013) (lf 99517413499013)) (node (lf 119310502109321) (lf 927847082797678656) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 7674674273965792755724) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552868493) (lf 837753097467224088) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040419471) (lf 900803494800850968) (lf 16040419471) (lf 16040419471)) (node (lf 8781650092566125297862) (lf 950349691261059092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315699) (lf 936838893184614436) (lf 16846315699) (lf 16846315699))) (node (node (lf 7674566190327676371080) (lf 11544060000) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16577405107) (lf 1144030862041055260) (lf 16577405107) (lf 16577405107)) (node (lf 974871) (lf 950357389318963242) (lf 974871) (lf 974871)) (node (lf 141304358985975) (lf 129757942644844) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 10330573028832560971784) (lf 1144030862041055267) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 141300197695649) (lf 954875282731991116) (lf 141300197695649) (lf 141300197695649)) (node (lf 1810637) (lf 720657313366704136) (lf 1810637) (lf 1810637)) (node (lf 3424553) (lf 140749300023344) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4899020805) (lf 3408249) (lf 4899020805) (lf 4899020805)) (node (lf 2617548809) (lf 864774695634042904) (lf 2617548809) (lf 2617548809)) (node (lf 5302214667) (lf 954876377143345230) (lf 5302214667) (lf 5302214667)) (node (lf 16846266603) (lf 792721504877281294) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731956871) (lf 89620801110044) (lf 9731956871) (lf 9731956871)) (node (lf 106114751766673) (lf 900806791724777500) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395977) (lf 116009618112550) (lf 53331750395977) (lf 53331750395977)) (node (lf 974963) (lf 1098969579281874982) (lf 974963) (lf 974963))) (node (node (lf 15944596496403) (lf 927848737702264884) (lf 15944596496403) (lf 15944596496403)) (node (lf 466997) (lf 7822230222052832739358) (lf 466997) (lf 466997)) (node (lf 9076798002143725928598) (lf 950373882396278832) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3326211) (lf 7674647265562168016932) (lf 3326211) (lf 3326211))) (node (node (lf 7969822190145161576596) (lf 9371630615761105649680) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 55531042086981) (lf 7379562419573154644020) (lf 55531042086981) (lf 55531042086981)) (node (lf 876647) (lf 1153011673687425032) (lf 876647) (lf 876647)) (node (lf 3277119) (lf 1044942878038065208) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 1153035866164822072) (lf 90117)) (node (lf 2080612379) (lf 864770297587531792) (lf 2080612379) (lf 2080612379)) (node (lf 117111747322053) (lf 9371810779537410097204) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 6789194527430081380360) (lf 1925349) (lf 1925349))) (node (node (lf 79791760533807327459983364) (lf 3539321) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288637449) (lf 83569326391320) (lf 3288637449) (lf 3288637449)) (node (lf 13893197963) (lf 116009215262728) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 7674638246268285353998) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480971) (lf 107214463729692) (lf 10671480971) (lf 10671480971)) (node (lf 11289920812058490978322) (lf 1144001175226662940) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 5436448785) (lf 122607493185586) (lf 5436448785) (lf 5436448785)) (node (lf 17114783975) (lf 93469226287146) (lf 17114783975) (lf 17114783975))) (node (node (lf 29139004497941) (lf 1144013269854871604) (lf 29139004497941) (lf 29139004497941)) (node (lf 466969) (lf 7527109338470707314718) (lf 466969) (lf 466969)) (node (lf 6510288969) (lf 140752455073840) (lf 6510288969) (lf 6510288969)) (node (lf 3178765) (lf 9002839860469435924516) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3359055) (lf 140753059315792) (lf 1335435)) (node (lf 10551960982613777367054) (lf 837764098355052560) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 6912811079) (lf 7822284280641524072506) (lf 6912811079) (lf 6912811079)) (node (lf 7852630117) (lf 1153035862943596552) (lf 7852630117) (lf 7852630117))) (node (node (lf 5033271307) (lf 107213927612432) (lf 5033271307) (lf 5033271307)) (node (lf 12550758539) (lf 927836091439497240) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082885) (lf 936823495659749384) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960527) (lf 1098966279941685268) (lf 7449960527) (lf 7449960527))) (node (node (lf 44531361882121) (lf 139648916504604) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412517) (lf 98962489376796) (lf 64324987412517) (lf 64324987412517)) (node (lf 1745107) (lf 1004399484933111844) (lf 1745107) (lf 1745107)) (node (lf 2056435) (lf 936846589766008882) (lf 2056435) (lf 2056435))) (node (node (lf 810731505810817156) (lf 900825483422752832) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 137451504287914) (lf 7822347315643144585246) (lf 137451504287914) (lf 137451504287914)) (node (lf 614427) (lf 122608700391486) (lf 614427) (lf 614427)) (node (lf 3375385) (lf 1044949473899970598) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9463472261) (lf 3539291) (lf 9463472261) (lf 9463472261)) (node (lf 105563922038928) (lf 7600896307069098344464) (lf 105563922038928) (lf 105563922038928)) (node (lf 12101460473106039095304) (lf 1144016568389992506) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9003074085041038983332) (lf 1098966279404814348) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42333143965709) (lf 1144003925214478352) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062946280693907596) (lf 7822257240352062128152) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 61028331806735) (lf 1071972719187050508) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315529777) (lf 9002839851673342902292) (lf 7315529777) (lf 7315529777))) (node (node (lf 88520417976457) (lf 98967589650467) (lf 88520417976457) (lf 88520417976457)) (node (lf 101716973625493) (lf 927851479636181020) (lf 101716973625493) (lf 101716973625493)) (node (lf 9002984002601856041108) (lf 950367284655325222) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140754267570396) (lf 15570567230) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 1237139) (lf 927853686511222860) (lf 1237139) (lf 1237139)) (node (lf 69823350956091) (lf 102266124894266) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056347) (lf 1099008065611399276) (lf 2056347) (lf 2056347)) (node (lf 3522847) (lf 7674647272159237783600) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3375473) (lf 10134560903) (lf 10134560903)) (node (lf 1026915284114751620) (lf 918813495263854608) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8560262142083443769540) (lf 7600977402648716738632) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108541542600) (lf 7674728317161321299980) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 918828891447050372) (lf 864780748853870616) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130853696258190) (lf 9371864807339775852568) (lf 130853696258190) (lf 130853696258190)) (node (lf 1712209) (lf 950357387842568212) (lf 1712209) (lf 1712209)) (node (lf 7852433461) (lf 140748495519780) (lf 7852433461) (lf 7852433461))) (node (node (lf 1543675923) (lf 837768490630152227) (lf 1543675923) (lf 1543675923)) (node (lf 101167016493206) (lf 900814494077878302) (lf 101167016493206) (lf 101167016493206)) (node (lf 2023641) (lf 127557510185002) (lf 2023641) (lf 2023641)) (node (lf 1153061708850118878) (lf 140753327358060) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 88520954912905) (lf 139651063988320) (lf 88520954912905) (lf 88520954912905)) (node (lf 140750441808032) (lf 1144027566593523790) (lf 140750441808032) (lf 140750441808032)) (node (lf 1827023) (lf 792721504474628104) (lf 1827023) (lf 1827023)) (node (lf 3309867) (lf 1153035865627951152) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 1153055657374416952) (lf 155659)) (node (lf 10671579275) (lf 954842291477118992) (lf 10671579275) (lf 10671579275)) (node (lf 117111478853765) (lf 7822338320538517733428) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 7674647250169005228040) (lf 1925351) (lf 1925351))) (node (node (lf 84122371432581) (lf 3359103) (lf 84122371432581) (lf 84122371432581)) (node (lf 1400875) (lf 6862900447727854010392) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1004393985495842824) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742797) (lf 1044949472289357838) (lf 7315742797) (lf 7315742797))) (node (node (lf 113810124955783) (lf 105564055535644) (lf 113810124955783) (lf 113810124955783)) (node (lf 16308936883) (lf 109962706092060) (lf 16308936883) (lf 16308936883)) (node (lf 6510223377) (lf 116011631378500) (lf 6510223377) (lf 6510223377)) (node (lf 206716105818200) (lf 801737501433020464) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 46732801187861) (lf 878307492936286266) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288703129) (lf 9371783745845017919518) (lf 106115288703129) (lf 106115288703129)) (node (lf 5973286937) (lf 1071972721737187378) (lf 5973286937) (lf 5973286937)) (node (lf 3326221) (lf 1044949473765752868) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 1071986469256413292) (lf 7158066364012550996100)) (node (lf 999887088878043286) (lf 94567664451600) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 15503794375) (lf 7822320309438543102010) (lf 15503794375) (lf 15503794375)) (node (lf 7852564517) (lf 6493893502061884063756) (lf 7852564517) (lf 7852564517))) (node (node (lf 10403029131) (lf 837759150552727568) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292621) (lf 6862999526919656341528) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 1062965519663857672) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826438291535) (lf 7674584206371291693076) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10035389090457605750796) (lf 837759151492251678) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 7852204085) (lf 918836583665713180) (lf 7852204085) (lf 7852204085)) (node (lf 1744981) (lf 950367284521107492) (lf 1744981) (lf 1744981)) (node (lf 17114816747) (lf 1098976176351641650) (lf 17114816747) (lf 17114816747))) (node (node (lf 954862087049461892) (lf 927848738507571264) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126002723126591642) (lf 1144001175227203614) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810643) (lf 134154579509310) (lf 1810643) (lf 1810643)) (node (lf 3490073) (lf 7674638261661448142890) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (node (lf 417827) (lf 7379562399781945344016) (lf 417827) (lf 417827)) (node (lf 110514274869385) (lf 900825485033406528) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 1044928581433901068) (lf 16577798375) (lf 16577798375))) (node (node (lf 9887797112474035109892) (lf 89620398440472) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11879669903) (lf 7527136356769936703512) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644900102929432590) (lf 116009215311886) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 202317522141232) (lf 1099005862360285204) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 114909770817677) (lf 105564659515427) (lf 114909770817677) (lf 114909770817677)) (node (lf 828761849185206420) (lf 927853678659469340) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 729111) (lf 1062965521677123622) (lf 729111) (lf 729111)) (node (lf 2089087) (lf 127556503470148) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 1144026463994478627) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 927847087897952320) (lf 1581121) (lf 1581121)) (node (lf 6510321741) (lf 6493884492663606050824) (lf 6510321741) (lf 6510321741)) (node (lf 3260709) (lf 1044936280431329328) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3506545) (lf 11208351879) (lf 11208351879)) (node (lf 1324114368157466630) (lf 954842292282884112) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8560262142083443769480) (lf 9371900862525073948744) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 1153035863212032012) (lf 7449976939) (lf 7449976939))) (node (node (lf 17043571204103) (lf 927848735823216664) (lf 17043571204103) (lf 17043571204103)) (node (lf 4362477585) (lf 954846690329395224) (lf 4362477585) (lf 4362477585)) (node (lf 44535523155985) (lf 950367283447365652) (lf 44535523155985) (lf 44535523155985)) (node (lf 134706483601589) (lf 828753601639153702) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10134659219) (lf 864790088797028387) (lf 10134659219) (lf 10134659219)) (node (lf 135252279607446) (lf 94568603975710) (lf 135252279607446) (lf 135252279607446)) (node (lf 1728663) (lf 140751649718314) (lf 1728663) (lf 1728663)) (node (lf 3162371) (lf 1153012775078117412) (lf 3162371) (lf 3162371))) (node (node (lf 119307280490633) (lf 6641512492847125954576) (lf 119307280490633) (lf 119307280490633)) (node (lf 1614019) (lf 7084387492795500675124) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 936836692550746120) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227955) (lf 140753059053616) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204357) (lf 3375433) (lf 140753326932030) (lf 1204357)) (node (lf 837756402512576650) (lf 6641539514444890226704) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125908377182341) (lf 927840485727911988) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990891) (lf 1153022668803866632) (lf 1990891) (lf 1990891))) (node (node (lf 684626317392527492) (lf 3473791) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10994736881380117200906) (lf 7600770210677578252312) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 59928820162573) (lf 950357387037261832) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 747685509006147604) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1187857) (lf 112161125400604) (lf 1187857) (lf 1187857)) (node (lf 16308986035) (lf 11543511068) (lf 16308986035) (lf 16308986035)) (node (lf 114912724066449) (lf 15571083424) (lf 114912724066449) (lf 114912724066449)) (node (lf 206715971371064) (lf 936845490254381104) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 83418980840616371656237060) (lf 927848738104918074) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4228341803) (lf 7822284265248361283614) (lf 4228341803) (lf 4228341803)) (node (lf 14564270233) (lf 122607895035960) (lf 14564270233) (lf 14564270233)) (node (lf 3457297) (lf 1071984265669754916) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3473749) (lf 2483101701) (lf 2483101701)) (node (lf 88521357598865) (lf 7527082309176361648144) (lf 88521357598865) (lf 88521357598865)) (node (lf 15503777927) (lf 7822338323837052616762) (lf 15503777927) (lf 15503777927)) (node (lf 15638241477) (lf 738678309214519308) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 878307490117713936) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 7600869289869380583448) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629957) (lf 950340894631034892) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773452495) (lf 1153014973027663892) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88520417992845) (lf 900827138461597726) (lf 88520417992845) (lf 88520417992845)) (node (lf 7852171285) (lf 1144016568389681180) (lf 7852171285) (lf 7852171285)) (node (lf 102762974726248130400632852) (lf 1062965521542905892) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249034485) (lf 936849888300892216) (lf 17249034485) (lf 17249034485))) (node (node (lf 1677910023) (lf 105559559241763) (lf 1677910023) (lf 1677910023)) (node (lf 4362510365) (lf 918833291573428276) (lf 4362510365) (lf 4362510365)) (node (lf 1827019) (lf 127557510496336) (lf 1827019) (lf 1827019)) (node (lf 3440925) (lf 127554757836842) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (node (lf 1466531) (lf 864770299735310352) (lf 1466531) (lf 1466531)) (node (lf 128107132035269) (lf 918839883542921280) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 1044932979480477708) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835723) (lf 810731499300347928) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040468623) (lf 9371810764144247308312) (lf 16040468623) (lf 16040468623)) (node (lf 131405532717255) (lf 950360685974847502) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896691) (lf 792723705108496420) (lf 16577896691) (lf 16577896691))) (node (node (lf 114910844559497) (lf 116559776604244) (lf 114910844559497) (lf 114910844559497)) (node (lf 1098979476296204436) (lf 954876376337989660) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 778263) (lf 140752454991910) (lf 778263) (lf 778263)) (node (lf 14093884496544365527102) (lf 1071971071261786192) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10330573011789929414664) (lf 1144027568137027662) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1441187619047669808) (lf 954873083708735560) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241755165) (lf 720654014831771656) (lf 6241755165) (lf 6241755165)) (node (lf 3211559) (lf 882802288551772208) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7305658333200028598407) (lf 3309941) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503515783) (lf 94568200765464) (lf 15503515783) (lf 15503515783)) (node (lf 7181279307) (lf 954875277631717452) (lf 7181279307) (lf 7181279307)) (node (lf 7449960491) (lf 140753058758668) (lf 7449960491) (lf 7449960491))) (node (node (lf 9961593089371192508422) (lf 1143997876691820568) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12953460909) (lf 810734797835190300) (lf 12953460909) (lf 12953460909)) (node (lf 6510223439) (lf 1071972719723921428) (lf 6510223439) (lf 6510223439)) (node (lf 134705544077493) (lf 127554490204198) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12013756563) (lf 900818892459933748) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542169) (lf 7379508364282998194206) (lf 35737953542169) (lf 35737953542169)) (node (lf 2023623) (lf 116010288398384) (lf 2023623) (lf 2023623)) (node (lf 3285391) (lf 1044931881579446308) (lf 3285391) (lf 3285391))) (node (node (lf 119309428072601) (lf 7600743184681767469072) (lf 119309428072601) (lf 119309428072601)) (node (lf 46734412161093) (lf 7822257255745224917044) (lf 46734412161093) (lf 46734412161093)) (node (lf 876645) (lf 140748226887688) (lf 876645) (lf 876645)) (node (lf 3178813) (lf 1044949474705276978) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1204359) (lf 3539273) (lf 1153052359644790852) (lf 1204359)) (node (lf 34636696838159) (lf 7822131135164449013776) (lf 34636696838159) (lf 34636696838159)) (node (lf 8412670170696942895236) (lf 1144013269855109172) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 1044949471886704648) (lf 1990819) (lf 1990819))) (node (node (lf 900803498022609030) (lf 878285499884830736) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15772000427) (lf 810742501127651352) (lf 15772000427) (lf 15772000427)) (node (lf 100344237589254090412032012) (lf 122604673810440) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906480301) (lf 87970862841876) (lf 15906480301) (lf 15906480301))) (node (node (lf 26939175854089) (lf 116559171977244) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825639475) (lf 900818886352863260) (lf 3825639475) (lf 3825639475)) (node (lf 114912791167120) (lf 17181696160) (lf 114912791167120) (lf 114912791167120)) (node (lf 8523833403) (lf 1098975076840013872) (lf 8523833403) (lf 8523833403))) (node (node (lf 99516071190661) (lf 107214866743354) (lf 99516071190661) (lf 99516071190661)) (node (lf 94905178124557991190806554) (lf 9371846796239801221150) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 761883) (lf 1062965522885083192) (lf 761883) (lf 761883)) (node (lf 3227925) (lf 1044931881713664038) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (node (lf 864779649745617040) (lf 9371756716550672252944) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 44535120437257) (lf 927843784262795322) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 882793497290637324) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 79171279937552) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 7084387477402337886232) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 950360685840629772) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144045712696983758) (lf 7674647256766074994708) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114908697059465) (lf 954870333990141982) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702591025331) (lf 954868679756480540) (lf 134702591025331) (lf 134702591025331)) (node (lf 134704470204565) (lf 950352991003951142) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248985309) (lf 1098979474886524984) (lf 17248985309) (lf 17248985309))) (node (node (lf 10671562903) (lf 1144021520621748288) (lf 10671562903) (lf 10671562903)) (node (lf 173727132631068) (lf 1144013272942362676) (lf 173727132631068) (lf 173727132631068)) (node (lf 2056403) (lf 130857453862995) (lf 2056403) (lf 2056403)) (node (lf 3408159) (lf 1044949474168406058) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543577607) (lf 3178861) (lf 1543577607) (lf 1543577607)) (node (lf 125906229502117) (lf 7822320286348798918672) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595131529) (lf 9371873836529263165504) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 1044936278015410188) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835717) (lf 837759151089598488) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040386703) (lf 9371846792941266337816) (lf 16040386703) (lf 16040386703)) (node (lf 8191291231262545068174) (lf 950350790772703252) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224480056519836713138) (lf 127554355986468) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7674638247921714299016) (lf 11543511107) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12416508055) (lf 139646433230876) (lf 12416508055) (lf 12416508055)) (node (lf 103367511432038938879508502) (lf 950360687853895722) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141304358985967) (lf 130857454272622) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 84122774184073) (lf 1144030864524427348) (lf 84122774184073) (lf 84122774184073)) (node (lf 141300197630113) (lf 112161729544268) (lf 141300197630113) (lf 141300197630113)) (node (lf 794719) (lf 7674512142180183867400) (lf 794719) (lf 794719)) (node (lf 3162411) (lf 7674728336952530599984) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1677860873) (lf 3424633) (lf 1677860873) (lf 1677860873)) (node (lf 3825606695) (lf 900803493189877784) (lf 3825606695) (lf 3825606695)) (node (lf 99740291179273090748661770) (lf 9371900865823608832078) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 801728704132038670) (lf 15906726091) (lf 15906726091))) (node (node (lf 113809185431687) (lf 107212987154460) (lf 113809185431687) (lf 113809185431687)) (node (lf 105564995944592) (lf 918821190502694940) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436448841) (lf 116009886548010) (lf 5436448841) (lf 5436448841)) (node (lf 1040503) (lf 140748629737510) (lf 1040503) (lf 1040503))) (node (node (lf 29139004465171) (lf 954870335466537012) (lf 29139004465171) (lf 29139004465171)) (node (lf 3825639449) (lf 810734800788160542) (lf 3825639449) (lf 3825639449)) (node (lf 6510288981) (lf 127558315540528) (lf 6510288981) (lf 6510288981)) (node (lf 3350935) (lf 9002812838871671652388) (lf 3350935) (lf 3350935))) (node (node (lf 7969822186296669536392) (lf 711647907975233552) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 46734412128261) (lf 7527136372163099492404) (lf 46734412128261) (lf 46734412128261)) (node (lf 942183) (lf 7674593206973476683784) (lf 942183) (lf 942183)) (node (lf 3326271) (lf 8707746009480191049784) (lf 3326271) (lf 3326271)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 1071984267011932216) (lf 155653)) (node (lf 3959660571) (lf 900799095143366672) (lf 3959660571) (lf 3959660571)) (node (lf 125907840344261) (lf 900818887963639860) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 7674638242969750470664) (lf 1990885) (lf 1990885))) (node (node (lf 84122371432583) (lf 3187075) (lf 84122371432583) (lf 84122371432583)) (node (lf 3825508361) (lf 1143997876691763224) (lf 3825508361) (lf 3825508361)) (node (lf 8634004080183119200394) (lf 950349690455752712) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 1044931880103051278) (lf 15772246187) (lf 15772246187))) (node (node (lf 113810124955787) (lf 102258473984028) (lf 113810124955787) (lf 113810124955787)) (node (lf 92487031319405306755432466) (lf 98967589650460) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6510223433) (lf 116010826072120) (lf 6510223433) (lf 6510223433)) (node (lf 2089207) (lf 936842191719497770) (lf 2089207) (lf 2089207))) (node (node (lf 46731190542357) (lf 1144021519816441908) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526453) (lf 7600896314765679738910) (lf 12953526453) (lf 12953526453)) (node (lf 794713) (lf 950360688390766642) (lf 794713) (lf 794713)) (node (lf 3244301) (lf 1153022670682914852) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3408207) (lf 1153051260938453072) (lf 1597579)) (node (lf 88521357615255) (lf 864785696119324688) (lf 88521357615255) (lf 88521357615255)) (node (lf 4899528711) (lf 864793389479493690) (lf 4899528711) (lf 4899528711)) (node (lf 7315693637) (lf 1071984263790706696) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885804043) (lf 810737552788455440) (lf 2885804043) (lf 2885804043)) (node (lf 15772115115) (lf 954857689203769368) (lf 15772115115) (lf 15772115115)) (node (lf 114912724082829) (lf 1004417075240370184) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 140748226986004) (lf 8523735143) (lf 8523735143))) (node (node (lf 44533509398541) (lf 139651063988252) (lf 44533509398541) (lf 44533509398541)) (node (lf 64324987412501) (lf 1144013269854748700) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728707) (lf 1004403882979688484) (lf 1728707) (lf 1728707)) (node (lf 2056427) (lf 127555295510578) (lf 2056427) (lf 2056427))) (node (node (lf 954846693886673028) (lf 900827140743299136) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 137451504287898) (lf 927828391100006430) (lf 137451504287898) (lf 137451504287898)) (node (lf 1007643) (lf 15570985022) (lf 1007643) (lf 1007643)) (node (lf 3408153) (lf 1153035864956862502) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 303139) (lf 7822257235954015617040) (lf 303139) (lf 303139)) (node (lf 12101460473106039078920) (lf 7527172407557188288576) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1892455) (lf 140748226920460) (lf 1892455) (lf 1892455))) (node (node (lf 9887580933094851559428) (lf 1143993478645571600) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1062944631225090188) (lf 837753100017549336) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929465414) (lf 1098994316951322636) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 202317522370640) (lf 140747420975124) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 97316510998665) (lf 98967589773364) (lf 97316510998665) (lf 97316510998665)) (node (lf 134702591025317) (lf 954873077803057180) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002017000365523092) (lf 950373881725190182) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140754267504860) (lf 134151156957246) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10671546503) (lf 954875282128011340) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956063) (lf 1144016571477246010) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956932425629850) (lf 140753462091886) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178789) (lf 1044932981896396848) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3441009) (lf 11208302727) (lf 11208302727)) (node (lf 1026919682161262724) (lf 9371864802941729341456) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7969930299079227113608) (lf 918844281589432392) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638249672) (lf 1044942875085275148) (lf 15638249672) (lf 15638249672))) (node (node (lf 918828891648401540) (lf 864774695835664408) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 130853696225422) (lf 7822347312344609701912) (lf 130853696225422) (lf 130853696225422)) (node (lf 44535523156041) (lf 950360686377500692) (lf 44535523156041) (lf 44535523156041)) (node (lf 13724904574675183108148) (lf 765703206855852070) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1812111379) (lf 837768497676632116) (lf 1812111379) (lf 1812111379)) (node (lf 135252279705766) (lf 918828892587393054) (lf 135252279705766) (lf 135252279705766)) (node (lf 1777815) (lf 1062965521945559082) (lf 1777815) (lf 1777815)) (node (lf 1148555360443678942) (lf 1099009161700474990) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 101715631349909) (lf 684626310076760080) (lf 101715631349909) (lf 101715631349909)) (node (lf 1597507) (lf 116559776055380) (lf 1597507) (lf 1597507)) (node (lf 2089183) (lf 801728703729385480) (lf 2089183) (lf 2089183)) (node (lf 3326251) (lf 1062977067220303920) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 127557308121150) (lf 77978150488493595035746308)) (node (lf 12550660251) (lf 79171279880208) (lf 12550660251) (lf 12550660251)) (node (lf 125907571875973) (lf 918833286473154612) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990887) (lf 1153019370268934152) (lf 1990887) (lf 1990887))) (node (node (lf 110510650499205) (lf 3383707) (lf 110510650499205) (lf 110510650499205)) (node (lf 1342104577679573002) (lf 7084261376612771282968) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 59928551710733) (lf 950352988990685192) (lf 59928551710733) (lf 59928551710733)) (node (lf 1639370194860933196) (lf 140753058775054) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 13892706439) (lf 107215269134364) (lf 13892706439) (lf 13892706439)) (node (lf 102816485367955) (lf 112161729380380) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912858317001) (lf 116012436684880) (lf 114912858317001) (lf 114912858317001)) (node (lf 206716105818168) (lf 828759099197292592) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 83417800140907063963435012) (lf 900822190994817082) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105565532881048) (lf 7379562407478526738462) (lf 105565532881048) (lf 105565532881048)) (node (lf 729113) (lf 140751649783858) (lf 729113) (lf 729113)) (node (lf 3244303) (lf 8707800041680603316260) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3539279) (lf 140753327947884) (lf 1089541)) (node (lf 999887088878043278) (lf 1144008873016803344) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 13490512007) (lf 900822186498523194) (lf 13490512007) (lf 13490512007)) (node (lf 6778560549) (lf 7674485122781442850828) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476770955) (lf 837748700024881168) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577771) (lf 7084360455804573614104) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 1098994316682887176) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773485263) (lf 1044925283435839508) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10035389090457605750792) (lf 878304192522305566) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 31339638464533) (lf 927843783054671900) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 950373881590972452) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114816699) (lf 140749435043890) (lf 17114816699) (lf 17114816699))) (node (node (lf 954862087250813060) (lf 954868679756480547) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362559541) (lf 837768498280611892) (lf 4362559541) (lf 4362559541)) (node (lf 1810635) (lf 134155384815678) (lf 1810635) (lf 1810635)) (node (lf 3522841) (lf 1044931881982099498) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074117765) (lf 3473761) (lf 11074117765) (lf 11074117765)) (node (lf 1351843) (lf 7527136352371890192400) (lf 1351843) (lf 1351843)) (node (lf 128107132035271) (lf 9371846814931498893376) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 7674638245168773726220) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887797112474236461060) (lf 83567380234264) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16040468651) (lf 7600923333064909127704) (lf 16040468651) (lf 16040468651)) (node (lf 100949364644899552838074382) (lf 122606285078542) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 202317387923504) (lf 140753058824212) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 114910844559501) (lf 105564660326464) (lf 114910844559501) (lf 114910844559501)) (node (lf 1098979476296319140) (lf 954875276826345500) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 680007) (lf 1071972720931880998) (lf 680007) (lf 680007)) (node (lf 69827243728959) (lf 140750643003460) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 31337759301641) (lf 1144026468625399884) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592313) (lf 954868685662224448) (lf 4362592313) (lf 4362592313)) (node (lf 6510321693) (lf 6567671468958578475016) (lf 6510321693) (lf 6510321693)) (node (lf 3309861) (lf 8707691961886615994416) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3178869) (lf 13355835527) (lf 13355835527)) (node (lf 1368199) (lf 9371900831738748370960) (lf 1368199) (lf 1368199)) (node (lf 8560262142083443753096) (lf 1144024264971386952) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742763) (lf 1062977064804384780) (lf 7315742763) (lf 7315742763))) (node (node (lf 43432789811215) (lf 954852741401444376) (lf 43432789811215) (lf 43432789811215)) (node (lf 532529) (lf 9371900836136794882072) (lf 532529) (lf 532529)) (node (lf 53331750412361) (lf 950373880517230612) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443547861) (lf 91270203031590) (lf 16443547861) (lf 16443547861))) (node (node (lf 10403094675) (lf 864790095440904244) (lf 10403094675) (lf 10403094675)) (node (lf 135251876954262) (lf 1144008873956327454) (lf 135251876954262) (lf 135251876954262)) (node (lf 1827015) (lf 950357389721616432) (lf 1827015) (lf 1827015)) (node (lf 3187075) (lf 1153014974101405732) (lf 3187075) (lf 3187075))) (node (node (lf 119309428007061) (lf 6862873421732043227152) (lf 119309428007061) (lf 119309428007061)) (node (lf 1630403) (lf 7379535397975390371892) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 127554087354376) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3277107) (lf 1044936280565547058) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335429) (lf 3424585) (lf 140753461166142) (lf 1335429)) (node (lf 1946329101) (lf 6862900443329807499280) (lf 1946329101) (lf 1946329101)) (node (lf 8412670172896167502018) (lf 9371873829932193398836) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 936823494652968968) (lf 1925315) (lf 1925315))) (node (node (lf 7379382255801213173892) (lf 3506559) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736881380117200906) (lf 7822131139562495524888) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51132458639373) (lf 950360685572194312) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676941) (lf 792721505279934484) (lf 15906676941) (lf 15906676941))) (node (node (lf 9346855575561) (lf 112163272884252) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308920467) (lf 139649520484380) (lf 16308920467) (lf 16308920467)) (node (lf 114912791199944) (lf 129756533358700) (lf 114912791199944) (lf 114912791199944)) (node (lf 2056315) (lf 127555161292848) (lf 2056315) (lf 2056315))) (node (node (lf 99516071190675) (lf 954865386523361338) (lf 99516071190675) (lf 99516071190675)) (node (lf 8254906427) (lf 864777996316704798) (lf 8254906427) (lf 8254906427)) (node (lf 119311240331416) (lf 950367285863284792) (lf 119311240331416) (lf 119311240331416)) (node (lf 3522833) (lf 1099005863434027044) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630585349) (lf 3539285) (lf 4630585349) (lf 4630585349)) (node (lf 106113677910169) (lf 7600869285471334072336) (lf 106113677910169) (lf 106113677910169)) (node (lf 8486430125394151096454) (lf 918836585008037946) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241445) (lf 747685508469276684) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 927848735286345744) (lf 13624270987) (lf 13624270987)) (node (lf 97318390243469) (lf 7822230218754297856024) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 950350790235832332) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 6789194534027151147028) (lf 17114718439) (lf 17114718439))) (node (node (lf 114908697059469) (lf 918821190502735902) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987297813) (lf 900825483422728220) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771141) (lf 1071972720797663268) (lf 134704738771141) (lf 134704738771141)) (node (lf 17249034477) (lf 127555698163768) (lf 17249034477) (lf 17249034477))) (node (node (lf 2080563219) (lf 105564055797824) (lf 2080563219) (lf 2080563219)) (node (lf 1423172670513905692) (lf 927840490828185652) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 2056415) (lf 1071972723750453328) (lf 2056415) (lf 2056415)) (node (lf 3473693) (lf 140748897370154) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3228003) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 9371810759746200797200) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 9371864829330008408128) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 1153019370537369612) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743109) (lf 810731500307120152) (lf 95117487743109) (lf 95117487743109)) (node (lf 11476983951) (lf 7600959361861928157208) (lf 11476983951) (lf 11476983951)) (node (lf 131405532717199) (lf 1071972719321268238) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 801730904363253796) (lf 16846332147) (lf 16846332147))) (node (node (lf 114910844690577) (lf 116561320181844) (lf 114910844690577) (lf 114910844690577)) (node (lf 12416606375) (lf 113256140750876) (lf 12416606375) (lf 12416606375)) (node (lf 974919) (lf 950356289807319082) (lf 974919) (lf 974919)) (node (lf 14093884494345342271550) (lf 1098992669026058320) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10330573028832560988180) (lf 116559172075604) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115288670369) (lf 109962706288712) (lf 106115288670369) (lf 106115288670369)) (node (lf 14832804045) (lf 6493893499862860808200) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 127555160490032) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 3288653861) (lf 810731499300290584) (lf 3288653861) (lf 3288653861)) (node (lf 5167996939) (lf 9371900864724097204300) (lf 5167996939) (lf 5167996939)) (node (lf 7181262891) (lf 1153052355886694412) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731956875) (lf 1143997876692082712) (lf 9731956875) (lf 9731956875)) (node (lf 11879686289) (lf 837756396002066460) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412305) (lf 1098994317488193556) (lf 53331750412305) (lf 53331750412305)) (node (lf 1103514964915290292) (lf 1062940782262845478) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7748434236364146507923) (lf 900827139937992756) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 7527082316872943042590) (lf 4362543157) (lf 4362543157)) (node (lf 1630359) (lf 122607358165040) (lf 1630359) (lf 1630359)) (node (lf 3293443) (lf 1153018272636338212) (lf 3293443) (lf 3293443))) (node (node (lf 6789122479188201341064) (lf 7822104113566684741648) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 55531042054213) (lf 837768493180338228) (lf 55531042054213) (lf 55531042054213)) (node (lf 942181) (lf 7674584199774221926408) (lf 942181) (lf 942181)) (node (lf 3244349) (lf 1153055656971763762) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 1062977069367787600) (lf 1335431)) (node (lf 10551960965571011592206) (lf 711647912404434960) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670172895966150788) (lf 7379562422871689527354) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1597603) (lf 8707800026287440527368) (lf 1597603) (lf 1597603))) (node (node (lf 900803498022609028) (lf 107212047613968) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 102815948431499) (lf 837764098891923480) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344827885064449117683724) (lf 950367282642059272) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1067481769849749676) (lf 936836693356052500) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 44531361898505) (lf 116561319460892) (lf 44531361898505) (lf 44531361898505)) (node (lf 3557187621) (lf 918833285130780700) (lf 3557187621) (lf 3557187621)) (node (lf 114912656949392) (lf 950350791846445092) (lf 114912656949392) (lf 114912656949392)) (node (lf 8255332411) (lf 140749300826160) (lf 8255332411) (lf 8255332411))) (node (node (lf 117108257235077) (lf 1144021520219095098) (lf 117108257235077) (lf 117108257235077)) (node (lf 102816351084699) (lf 7822338308443889827870) (lf 102816351084699) (lf 102816351084699)) (node (lf 680011) (lf 1071972722139840568) (lf 680011) (lf 680011)) (node (lf 3277077) (lf 1153018272770555942) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (node (lf 88521290481808) (lf 7084387473004291375120) (lf 88521290481808) (lf 88521290481808)) (node (lf 12101460473106039095364) (lf 9371873833230728282170) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16443547845) (lf 936836692819181580) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 79171280199696) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 7379535382582227583000) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898132620) (lf 116007872479244) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976913) (lf 1153019371074240532) (lf 7449976913) (lf 7449976913))) (node (node (lf 97317584773263) (lf 89620801650718) (lf 97317584773263) (lf 97317584773263)) (node (lf 99517816152213) (lf 105559559241756) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 1004399485067329574) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248919773) (lf 140749837697080) (lf 17248919773) (lf 17248919773))) (node (node (lf 10268893319) (lf 927851487487967304) (lf 10268893319) (lf 10268893319)) (node (lf 173726729928732) (lf 864793394579767354) (lf 173726729928732) (lf 173726729928732)) (node (lf 1728667) (lf 134155989573748) (lf 1728667) (lf 1728667)) (node (lf 3440927) (lf 1153035865225297962) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 2617319431) (lf 2617319431)) (node (lf 125906229436549) (lf 900799096754339856) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107668971721) (lf 954868680561950784) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108541542600) (lf 8707691942095406694412) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 774698310208405636) (lf 837753098071392280) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 96768433111182) (lf 7600977376260437671960) (lf 96768433111182) (lf 96768433111182)) (node (lf 8781650092566125297806) (lf 950352989795991572) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007157) (lf 1062939682751217700) (lf 2007157) (lf 2007157))) (node (node (lf 7674638256168252850316) (lf 13087637600) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16577405095) (lf 810742501530304542) (lf 16577405095) (lf 16577405095)) (node (lf 1777875) (lf 116009885745194) (lf 1777875) (lf 1777875)) (node (lf 141304358953199) (lf 134155989155956) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 101715094462613) (lf 1144030862041055299) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115221553312) (lf 1144026467081896012) (lf 106115221553312) (lf 106115221553312)) (node (lf 778319) (lf 738678308946083848) (lf 778319) (lf 778319)) (node (lf 3195179) (lf 1044942877501194288) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288653833) (lf 918817891967795224) (lf 3288653833) (lf 3288653833)) (node (lf 13893214411) (lf 1144030862041153620) (lf 13893214411) (lf 13893214411)) (node (lf 15906726059) (lf 936836692953399310) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671497359) (lf 11544059932) (lf 10671497359) (lf 10671497359)) (node (lf 1466419) (lf 927828389891653660) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 116010289201200) (lf 44535388905489) (lf 44535388905489)) (node (lf 974951) (lf 792727003643379754) (lf 974951) (lf 974951))) (node (node (lf 46731190509587) (lf 107214464090164) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362543129) (lf 9371756724247253647390) (lf 4362543129) (lf 4362543129)) (node (lf 5973385289) (lf 1062972119417978928) (lf 5973385289) (lf 5973385289)) (node (lf 3514795) (lf 1153019372147982372) (lf 3514795) (lf 3514795))) (node (node (lf 7969822190145161576584) (lf 94567663894544) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 97926681079912863791333380) (lf 7600923348458071916596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942187) (lf 1044926382142177288) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 1044949475107930168) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 140753059119160) (lf 90119)) (node (lf 3959676955) (lf 918813493921284112) (lf 3959676955) (lf 3959676955)) (node (lf 112713432342661) (lf 9371846808334429126708) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 1044931879700398088) (lf 1876163) (lf 1876163))) (node (node (lf 110510650499207) (lf 3219847) (lf 110510650499207) (lf 110510650499207)) (node (lf 3825606665) (lf 774706007527112728) (lf 3825606665) (lf 3825606665)) (node (lf 1679437) (lf 1004392885984198664) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 1153019370671587342) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706443) (lf 102265520603164) (lf 13892706443) (lf 13892706443)) (node (lf 12550840499) (lf 102266124582940) (lf 12550840499) (lf 12550840499)) (node (lf 53331750363153) (lf 14161281086) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023655) (lf 127554758639658) (lf 2023655) (lf 2023655))) (node (node (lf 46732801155093) (lf 864793387331960867) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 7822257243650597011486) (lf 12416622745) (lf 12416622745)) (node (lf 6510288921) (lf 116010422616114) (lf 6510288921) (lf 6510288921)) (node (lf 3260685) (lf 140748494716964) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3440975) (lf 1153052360450097232) (lf 1335443)) (node (lf 88521357615247) (lf 918828891647868944) (lf 88521357615247) (lf 88521357615247)) (node (lf 6912860231) (lf 9371810782835944980538) (lf 6912860231) (lf 6912860231)) (node (lf 7315693605) (lf 140753058725896) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033287691) (lf 878300893047848976) (lf 5033287691) (lf 5033287691)) (node (lf 8633913990596238000266) (lf 94568201322520) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886871749) (lf 127557509906440) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927759) (lf 6567779561946705330196) (lf 7449927759) (lf 7449927759))) (node (node (lf 44533509398537) (lf 878300893987373086) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825639461) (lf 864793387331960860) (lf 3825639461) (lf 3825639461)) (node (lf 1990867) (lf 116009483092004) (lf 1990867) (lf 1990867)) (node (lf 2056379) (lf 1062947379332612146) (lf 2056379) (lf 2056379))) (node (node (lf 954862087250813074) (lf 918839888039215168) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 137451504222362) (lf 954849988864278558) (lf 137451504222362) (lf 137451504222362)) (node (lf 104576584825608356753915930) (lf 15571083326) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3424537) (lf 1071984265803972646) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 319523) (lf 837748701971038224) (lf 319523) (lf 319523)) (node (lf 114912455614661) (lf 7600959383852160712768) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 1044926382410612748) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000833945388945089052676) (lf 1144021517400522768) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 9371783742546483036184) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100948774286038799349235726) (lf 140752454778892) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 202317522370608) (lf 1153029266679037972) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 114908697043081) (lf 107214464712756) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702591025301) (lf 109957605818396) (lf 134702591025301) (lf 134702591025301)) (node (lf 729159) (lf 127557510152230) (lf 729159) (lf 729159)) (node (lf 137455329968348) (lf 17181179966) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1302679) (lf 954875284275494988) (lf 1302679) (lf 1302679)) (node (lf 69823216705567) (lf 900825490133680192) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810525) (lf 5239505895649074839560) (lf 1810525) (lf 1810525)) (node (lf 3195173) (lf 828759092620623920) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 927820694518611984) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8560226109437932765320) (lf 927851480844189768) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638233288) (lf 1153029266142167052) (lf 15638233288) (lf 15638233288))) (node (node (lf 1171471) (lf 878307490654584856) (lf 1171471) (lf 1171471)) (node (lf 130853293572238) (lf 927825092565123096) (lf 130853293572238) (lf 130853293572238)) (node (lf 53331750412365) (lf 116008409350164) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662549) (lf 792724804620124198) (lf 16443662549) (lf 16443662549))) (node (node (lf 3422724115) (lf 837768491234181172) (lf 3422724115) (lf 3422724115)) (node (lf 135252279705750) (lf 927836091842150430) (lf 135252279705750) (lf 135252279705750)) (node (lf 1728711) (lf 1071972721200316458) (lf 1728711) (lf 1728711)) (node (lf 17249067201) (lf 140753461575790) (lf 17249067201) (lf 17249067201))) (node (node (lf 119307817394325) (lf 5829855753602429288464) (lf 119307817394325) (lf 119307817394325)) (node (lf 565315) (lf 1144030865128407124) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 828750301493657608) (lf 1826975) (lf 1826975)) (node (lf 3162419) (lf 1071984266475061296) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 140751447654462) (lf 1106053)) (node (lf 12550627475) (lf 1143993478645252112) (lf 12550627475) (lf 12550627475)) (node (lf 125908377247941) (lf 9371864822732938641460) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 7674674271766769500168) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370117) (lf 3408255) (lf 110511187370117) (lf 110511187370117)) (node (lf 1342130966965346338) (lf 7379409281792660979736) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 59928820162629) (lf 950356287525617672) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726093) (lf 1153052356020912142) (lf 15906726093) (lf 15906726093))) (node (node (lf 13892837519) (lf 109962102112284) (lf 13892837519) (lf 13892837519)) (node (lf 133603213615283) (lf 113261241024540) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858316945) (lf 122609506451536) (lf 114912858316945) (lf 114912858316945)) (node (lf 1693418338862694456) (lf 96767761170480) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 83418980840614172431630340) (lf 900827140340645946) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1531963) (lf 7527136360068471586846) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 140752455090226) (lf 14564368585) (lf 14564368585)) (node (lf 3375377) (lf 9002947946860493013028) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3375445) (lf 140753462165614) (lf 872488965)) (node (lf 999887088878010510) (lf 6862999522521609830416) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 15503843527) (lf 9371846811632964010042) (lf 15503843527) (lf 15503843527)) (node (lf 15906709733) (lf 1044913188270882828) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624254603) (lf 878304191582781456) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 7379508360984463310872) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301325) (lf 140751649439752) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718443) (lf 9002749779680795328532) (lf 17114718443) (lf 17114718443))) (node (node (lf 10035389090457605734408) (lf 864780749256523806) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3557072917) (lf 954865381221548060) (lf 3557072917) (lf 3557072917)) (node (lf 102762974726248130400632900) (lf 127557510135844) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846315707) (lf 101165807681592) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237015) (lf 954868685058244672) (lf 1237015) (lf 1237015)) (node (lf 4362559517) (lf 864790096044884020) (lf 4362559517) (lf 4362559517)) (node (lf 2056413) (lf 127557510398020) (lf 2056413) (lf 2056413)) (node (lf 3375389) (lf 1153019372550635562) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (node (lf 1368227) (lf 7600923328666862616592) (lf 1368227) (lf 1368227)) (node (lf 128106595147913) (lf 7600977398250670227520) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 1044931879968833548) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743115) (lf 107212584484888) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879637135) (lf 7822284261949826400280) (lf 11879637135) (lf 11879637135)) (node (lf 131405666967751) (lf 950350790370050062) (lf 131405666967751) (lf 131405666967751)) (node (lf 8255348851) (lf 1153055654958497812) (lf 8255348851) (lf 8255348851))) (node (node (lf 97317584773257) (lf 107215270019136) (lf 97317584773257) (lf 97317584773257)) (node (lf 1098979476296319124) (lf 112156629106716) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 974931) (lf 1098994318696153126) (lf 974931) (lf 974931)) (node (lf 14093884496544902529118) (lf 127557308776528) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 31337759285257) (lf 954876383787122766) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592305) (lf 105564659777600) (lf 4362592305) (lf 4362592305)) (node (lf 6241820749) (lf 7674476113383164837896) (lf 6241820749) (lf 6241820749)) (node (lf 3326245) (lf 8781478938181588418608) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3228021) (lf 11208417415) (lf 11208417415)) (node (lf 1892519) (lf 1143993478645809168) (lf 1892519) (lf 1892519)) (node (lf 1663051) (lf 7822347340931912024140) (lf 1663051) (lf 1663051)) (node (lf 8255299691) (lf 1071984264059142156) (lf 8255299691) (lf 8255299691))) (node (node (lf 43432789794827) (lf 954870333587488792) (lf 43432789794827) (lf 43432789794827)) (node (lf 401425) (lf 1143997876692320280) (lf 401425) (lf 401425)) (node (lf 5436465225) (lf 127557510004756) (lf 5436465225) (lf 5436465225)) (node (lf 16443547829) (lf 882796797167697958) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013707411) (lf 864790088998453300) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 6862999530218191224862) (lf 1515577) (lf 1515577)) (node (lf 2023647) (lf 950360688256548912) (lf 2023647) (lf 2023647)) (node (lf 3227907) (lf 792723698531827748) (lf 3227907) (lf 3227907))) (node (node (lf 101715631349897) (lf 7084234350616960499728) (lf 101715631349897) (lf 101715631349897)) (node (lf 1663171) (lf 7527109350565335220276) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348688) (lf 1062937482117349384) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3309875) (lf 9002839868166017318962) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 8707800059272789360708) (lf 1597573)) (node (lf 10478164980977407000588) (lf 7084261372214724771856) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7822338331541218279556) (lf 954862083492184116) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 140746615668744) (lf 1925283) (lf 1925283))) (node (node (lf 900799099506311300) (lf 3539327) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12550774955) (lf 711652310450946072) (lf 12550774955) (lf 12550774955)) (node (lf 59928551661581) (lf 1004403881100640264) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676909) (lf 801728704534691860) (lf 15906676909) (lf 15906676909))) (node (node (lf 26939175854093) (lf 113260637044764) (lf 26939175854093) (lf 26939175854093)) (node (lf 8929061900174174208146) (lf 837768490630152220) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 941365585509941392) (lf 130856044986478) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523833459) (lf 1062946279820984368) (lf 8523833459) (lf 8523833459))) (node (node (lf 117108257235091) (lf 954870335869190202) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959840811) (lf 9371810767442782191646) (lf 3959840811) (lf 3959840811)) (node (lf 761931) (lf 127557510299704) (lf 761931) (lf 761931)) (node (lf 3358995) (lf 140753058955300) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1409392645) (lf 1409392645)) (node (lf 106113677910161) (lf 7822230214356251344912) (lf 106113677910161) (lf 106113677910161)) (node (lf 1646665) (lf 9371864826031473524794) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 792721504743063564) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476885643) (lf 954852740864573456) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577765) (lf 810731502253277208) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132676) (lf 950352989259120652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911055) (lf 1044931880505704468) (lf 16040911055) (lf 16040911055))) (node (node (lf 88520417992841) (lf 927848736225869854) (lf 88520417992841) (lf 88520417992841)) (node (lf 101716973740197) (lf 918839882200645660) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771093) (lf 140751649669156) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846332141) (lf 1062950677867495480) (lf 16846332141) (lf 16846332141))) (node (node (lf 2080563207) (lf 105559559266368) (lf 2080563207) (lf 2080563207)) (node (lf 173727132631092) (lf 954862088592457780) (lf 173727132631092) (lf 173727132631092)) (node (lf 1826971) (lf 140751650029648) (lf 1826971) (lf 1826971)) (node (lf 3522845) (lf 1044942877098541098) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7231862348606289805445) (lf 3309923) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348927598900822020) (lf 7527172381168909221904) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128107668906181) (lf 7822347334334842257472) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 7231952416195958210572) (lf 16577781927) (lf 16577781927))) (node (node (lf 112709673787525) (lf 878300893584719896) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040419495) (lf 7822320290746845429784) (lf 16040419495) (lf 16040419495)) (node (lf 131405532684431) (lf 116009215361044) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662515) (lf 828752502127525924) (lf 16443662515) (lf 16443662515))) (node (node (lf 6493974569610265067656) (lf 11543511075) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416606359) (lf 116554675683356) (lf 12416606359) (lf 12416606359)) (node (lf 581655) (lf 1004399485335765034) (lf 581655) (lf 581655)) (node (lf 115457101795695841518534718) (lf 140751448309840) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10330573028832560988168) (lf 116561319559252) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 141300197695665) (lf 1144024268058640456) (lf 141300197695665) (lf 141300197695665)) (node (lf 1810645) (lf 7674485120582419595272) (lf 1810645) (lf 1810645)) (node (lf 3260711) (lf 1062946276330946608) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4899020807) (lf 3375481) (lf 4899020807) (lf 4899020807)) (node (lf 3825524773) (lf 837753097467166744) (lf 3825524773) (lf 3825524773)) (node (lf 7181295691) (lf 1144026463994642508) (lf 7181295691) (lf 7181295691)) (node (lf 16040960235) (lf 765699907113009166) (lf 16040960235) (lf 16040960235))) (node (node (lf 113809185431691) (lf 1144021517937393688) (lf 113809185431691) (lf 113809185431691)) (node (lf 12953460881) (lf 864777994168942620) (lf 12953460881) (lf 12953460881)) (node (lf 5436465169) (lf 140752454844436) (lf 5436465169) (lf 5436465169)) (node (lf 2023543) (lf 1071947981517602854) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 918841538447507508) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 7600869293167915466782) (lf 3825639449) (lf 3825639449)) (node (lf 2023575) (lf 950367285326413872) (lf 2023575) (lf 2023575)) (node (lf 3318163) (lf 6789203550022498926628) (lf 3318163) (lf 3318163))) (node (node (lf 7969714099905612644488) (lf 684626314640162832) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 46734143692805) (lf 9371783757939645825076) (lf 46734143692805) (lf 46734143692805)) (node (lf 827427) (lf 1044925282630533128) (lf 827427) (lf 827427)) (node (lf 3277117) (lf 7674728341350577111096) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1597575) (lf 3244363) (lf 1071984268622544976) (lf 1597575)) (node (lf 10551960982613777399830) (lf 9371657637358869921808) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630279) (lf 7527136375461634375738) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 8781587002582412951560) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739467) (lf 734173610343907344) (lf 1006739467) (lf 1006739467)) (node (lf 129205167038635) (lf 864785696656195608) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344827939109294114947084) (lf 936823494854443016) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 127554087452692) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398543) (lf 10939531292) (lf 44533509398543) (lf 44533509398543)) (node (lf 3557187605) (lf 927840484519739420) (lf 3557187605) (lf 3557187605)) (node (lf 696403) (lf 1004393987374891044) (lf 696403) (lf 696403)) (node (lf 8255266875) (lf 828760198708920370) (lf 8255266875) (lf 8255266875))) (node (node (lf 117110136316053) (lf 900825483422728227) (lf 117110136316053) (lf 117110136316053)) (node (lf 138001260109995) (lf 918821191845249054) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007699) (lf 140752455139384) (lf 1007699) (lf 1007699)) (node (lf 3293461) (lf 1044936279760240678) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630683653) (lf 3440987) (lf 4630683653) (lf 4630683653)) (node (lf 105563922088088) (lf 7379535378184181071888) (lf 105563922088088) (lf 105563922088088)) (node (lf 12101424440460528091144) (lf 954865382027067450) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16443547813) (lf 127554087387148) (lf 16443547813) (lf 16443547813))) (node (node (lf 15944059559947) (lf 107212048171024) (lf 15944059559947) (lf 15944059559947)) (node (lf 1062946280693907620) (lf 7527109335172172431384) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854107422429315212) (lf 122604942245900) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976881) (lf 7674674278363839266836) (lf 7449976881) (lf 7449976881))) (node (node (lf 114909770817679) (lf 107212987695134) (lf 114909770817679) (lf 114909770817679)) (node (lf 134702322573477) (lf 1144019866924613660) (lf 134702322573477) (lf 134702322573477)) (node (lf 8117540287063797563540) (lf 950357389050527782) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1153058959936815324) (lf 107762877497406) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 1253527) (lf 109964249792584) (lf 1253527) (lf 1253527)) (node (lf 173727132581916) (lf 918836590108311610) (lf 173727132581916) (lf 173727132581916)) (node (lf 2056395) (lf 17181769939) (lf 2056395) (lf 2056395)) (node (lf 3473695) (lf 1153051258388316202) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617368583) (lf 3309933) (lf 2617368583) (lf 2617368583)) (node (lf 810742502000967812) (lf 9371846788543219826704) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128107132035209) (lf 9371900858127027437632) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638249700) (lf 127552744570892) (lf 15638249700) (lf 15638249700))) (node (node (lf 918813498284261508) (lf 878304192119652376) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130853696258214) (lf 7822338305145354944536) (lf 130853696258214) (lf 130853696258214)) (node (lf 8781650092566125265038) (lf 950356288330924052) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679253) (lf 1071946882005975076) (lf 7852679253) (lf 7852679253))) (node (node (lf 7674638256168252850312) (lf 139649520484387) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12013854871) (lf 837764099294576670) (lf 12013854871) (lf 12013854871)) (node (lf 1827033) (lf 950367284923760682) (lf 1827033) (lf 1827033)) (node (lf 1153061709118619870) (lf 17181769888) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 101715631349911) (lf 1144030866671910996) (lf 101715631349911) (lf 101715631349911)) (node (lf 140750441873584) (lf 954876382243618894) (lf 140750441873584) (lf 140750441873584)) (node (lf 1040479) (lf 747685508200841224) (lf 1040479) (lf 1040479)) (node (lf 3244331) (lf 1153029268558086192) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4899086345) (lf 3473785) (lf 4899086345) (lf 4899086345)) (node (lf 3825524745) (lf 927825091356753944) (lf 3825524745) (lf 3825524745)) (node (lf 15772262603) (lf 950336496316022792) (lf 15772262603) (lf 15772262603)) (node (lf 16846282987) (lf 127554087403534) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124972175) (lf 13087637532) (lf 113810124972175) (lf 113810124972175)) (node (lf 11289668610479358230546) (lf 954849988058529820) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 6510223437) (lf 122607358967856) (lf 6510223437) (lf 6510223437)) (node (lf 17114783987) (lf 801734202898137130) (lf 17114783987) (lf 17114783987))) (node (node (lf 46732801122323) (lf 1144013269854748707) (lf 46732801122323) (lf 46732801122323)) (node (lf 532537) (lf 7084387480700872769566) (lf 532537) (lf 532537)) (node (lf 729173) (lf 1098994319367241776) (lf 729173) (lf 729173)) (node (lf 3547567) (lf 7674674287159932289060) (lf 3547567) (lf 3547567))) (node (node (lf 7969822190145161560200) (lf 810727101253779472) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 97926681115941660810297348) (lf 7822284277342989189172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 1153012773199069192) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375425) (lf 8707800052675719594040) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p40550 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18fc1268293071e0e5c705833f212e004c13242938576373c700824904be0c0c702829306920d146ed8e0f07a24322149ce010c7e093413282bb1b9e01446ed8215005a0284124825f0606381484390c90fb60bac3b687830189097e12683192106097c1c78a270526099400990bf1c42434484b82b11c160e5c70050bf86320934149826500a242fa149d08304be18ec1498e010726385285fc3331bb5420e1248e0106320934149863b05620982149d0d1144e434c710425f8632093412f863b04ca01446ed8333217d097e18c90d71c320f9c1268e1d21a23884311825f144e434c700909b04ca00b402680511b9e376c0508497210642e414950d7849a01543208264a1ab188c24b868c944f0c64126909b04c1097e8688e211c3a0c641818e05049a19ac3368e1f1c02434c848825f1c3201346e784bb05b2125c51350d38632093419083331c16376c028816f04ca181414b8316a1a30c0c31f90cfa076386c861c6490cbd1f563b887d490b319ec33687e50ef717fc3bd8858a15b07946f544d787da01b426b8653086919ee336828e8cf319e433d85c4a14b187c01582730c3e00ac38381c906d54256010829d062d421e842828f1b9e19b415d8e1ca10b02841464303a10a425470790ad1bb60ca470a8303210e430c85250878492421a861c393210d4296842824d2186013485250cb8fce221443650c3a15a376c8428303212a383c6e783cd059243247005087859238021dcc16705fd0c0e70a83031c4218fc842824d07720e3c1c88e0b067e421a1dcd0851bf638548618e01212a383c1e68247215a376c8658dcf042a0b341658e1f1bae191c02f826b0fa21db43f983b8a19b1dcc3f650cba10a0c0c710863f2183093486050c3a10a42547078e15079a37ec1818e210c7e091c8568ddb049a0e4c86190c9842a02841da828d218f42e43f950c5849a098a861cdcf2183013413150bf9c4242de39c8e22a16b42e43c150a387d6015432084188f3f0fac02a864108350c0e6fd83031c351dde3bb879e860742b48429091049a18d4131804d0606373c6ed8215216a3862181d0852122386431a83031c1609341308263009a373c0088629216e380405090a3090e42f634e90bb8c16197a85cc8850fb542de33e8307054d42d670e84bb092e2c32181c247215a376c84281670da20c0c3f3876d1012424470c83e70c5200fc29690b387fe10dc3328e1aa16318ec13150af8fa6221c3f450ad80a24214854c24d214b426c131509d849a097a260c1491bd512ee26085ad0975421612682b7056a0aa470e8dcf1c0242748428e190c8209948428e190c820adc70e82b51b9e0aa4700909d014219b418c90a51bb6429c705833f1c42188c6ed8037042a02843368ca121521a3406590ab90be1e264228788a1530fac2438419083a163c2eb8540a14f00dc10a83eb014209241cb816705261f6c3b687830f32032c0c884870a561072852c3190cda092419e83491c1638841cb86d105261f7c3b887eb0601421615a8dcf0552380405082b71c3a19b41248625092e42148518e0b072e0a4c3ed876d10b61a32851c03b07ce0cf419f8ddb1c42085429680cb080242863c2909f90ea202a842c2b51b9e00ec15b8e1d092e18941f382a91c024274050866d0492093413286050c7e3884346885b10ba1db43b887db10160a4c200838f072e14b470590851bb54276050866d04920934009802d00aa09640288e191bb60f9c3128497042a032c3c187850eda1dc43ed880b052610041c783970a5a382c71090978dae0c5a84ac24d2122386484b802d009a01446e78ddb2136098418c8337068a382c710824b02ce1b442968215032242543cc509b8c6a386a84cc2150195425e8488e19049a097c131831906860cdc1a286211bb6382c71081670a5a092c36886e510da42563b687e7060a424e1c88e14a123093402a864104c5423e42e908d90ea1f22845c627007a095a844c68501720a9a843c6d7062e004c133508582de0c5a841c7831012032c0c5840090ab1dc442a85fe944f373c1748dd702b6045c51350818f1e41fe44687b8a0fb18cc32e507b8c721cfa83cc6d7067e1bd283bcdf5065e376a52cca590a1213ec83b4a59a0f241dc2748a58a0f3140c27b8c62a0ef29842778a569d5b0cc41998eaca0eb1bec38883d310f621f4400481790fe199e43488168ccb199c3008664a0e709d46fb50538bc6414a65fc457089215e265eccbd197e15e2838c67f0d751cc6398872f0c3d41be824823108db082c015446788da1584233506d87d614ec31e841c8cff1a0433f85c4a0d7164c0fd50698b2607f2833c84920cb2224418506398b20ecc6095061841602ea82fc5cd042e17ac82ec7b11112212282dc471093520ae24184e08efb1df441545538ab2154c3a850598bc610a423e850d09b5415e3939055852e0e9a829c42909bd41463938746a09f1794382872d0eca413616c83a6a0971ee444687a287471784103871b044207fe3a887c110a222520fac1ff0aca07d21d0c3a30b860e82824c1c1041208c2823c6310cb91a3e34786950c3d411658983af1785410e34886970c3d4106106822aa07f176c2bd85c90bd940f61158209034540ee70f8e1d0d7e381281cc5db0a16161c2f850378b0e17a281ac0ab015e1712819c24907260a3a818c04b01bd) (ReplayFast.packedGroup 6 0x38040b18df5048a13043e288850fa20b3486944c182c637d46ed803d20ee09146508ca5098114de0b18df51bb600f483b82451942329485688850f8a130612b862b1c3621b471041ed86aa37ec70a906d02c637d4122853903da0ab415c8e011b9e42b4442877083db329465087490982386418381ed1c35130629c83551bf638543a48313060e058c6fa824507e218b402084c11c0214dc3e28885215b1f443ed90be8a6f058c6fa824504ae0cc470d8e210c5e14da823c1631bea091482344c18e920c1c83682cb05f6130487381588a730d546fd8e150e920c441ac8357060e41b40b18df5048a387431390e30f8a1f2444288750fa21f6c42e90ad217e373c700839f0a72386424b82cd1c3e19ac346453987d6435429d85390e8d43962fc826aa1ab014c86a86331c35438e0b18df50e920c4418390e3007242b46e750e382c637d4313874906260c1c1228ca1194a095c1988e1b1c4218c40f685378dea197c33285370c9a1192856c04b215a068a436c63110d9411e51390470519203e422880ea17b18bc85e50dd885611aa823c0a51c3e0b4c6eb474986b20d5c823906d04a6328465287491c421b5c84b816f21ba386c711886d871a1bd42eb886c8e9338541ac8357208e41b40b18df5194a0cc48718e1b0e922c5c58c8393078638045928721059a1d923a4c1631bea0cc48728beb175e0e4c70082ab1b9e08543a48ddaa1cf07941c650e582c637d419886dd194232941d78deb0cca0e3465f859303ca38642a18ddb0a5a2fca871ce2320d943860b790df8096068a711c3d71c4521b62c8886d0a7d43763188e1aa1ab3284652841b197e386a869c2cb1c3e375c32390cf80be09aa85fc393051e0a342fc800704d542ce336868ca08f058c6fa82450676388431583190672376c01e82570f9a211440790471c35426e325861ea08f058c6fa833b1c4218ac19c8ddb007a3284652835706b2199421b8cbf208d424e216802aa10f1834302865ea0db058c6fa8e0504ea0d546fd50479c3240ce1f3852d07fd328e31790828fcf02943f34a278ce640ca405c09f022e03123f3c24505191dc605081631bea3854122877107260a323b8c7c502c637d401c8e15048a328465287df0ee21fac3f38dfb1016095c2fa86210c5a09dc70d8e191c1e199432f844908ae192c1c9857906ae0c04705480b8fce37ec1458163017a202c16241ed8c660e341ab835903da21b665f85790c9a198a405c80b1c4218dc18c81631bea328465282771c1e386c32f8665063a1834326864b1c161bd41ab88438b1e15e2405c163066237d23f3c7c50516058c6fa8039017a093c70d864f0fce382c405886d108638645138e1d193f18bc32f4a2787ce058c6fa803910b62024336849721aa0ff47108437208d210e0b18843058921be65f86609087193c12781631bea210c1988e2090db058c6fa86270c5618b470e8e211c32210e36b83eb2085202e32781631bea091440547e79c36193c3e281631bea00e412287e71017095c310865e8fcf058c18e8df48f5b014c836477f82c637d418e83551c151dae10886cf841e00aa2fbc24907260f3c86444b38d62187a253c6731c3d12563b5800c883b083c1d243bf848e0c02181c3e70c5214b420042938b1e150212fc4b3094e17120b1c2931c4217dc20e802d009a01540288dcf1c32058c6ed4165910a1f9a0b1c21504be0c0c7028ca3193e058c1df83cf1c29058e296862907ce1fd43b8879b101621bc0c8819307fe1004372816302ca162c24a848b0d9e169c421877383ae1db63bf87ac883b0a4c71085f71c1e093420e86d10ed910762fb8e0f049a10743b6ce0b066e1dca20ed09b04be424c6ed8167049621b43b687e7060a0e5c70082931c42421c70e8623049a098c1578dcf042a00dc3bb852b0a5a38641f5841d0bb221ce3a385bf09791dde37281910eee21ca436c2931c42421c70e86232126376c12f886d0dca14b470c8641144d421e8498ddb0bee383c1498e2104be093431d826304ca0ac419b8e011c1609241cb86d102ce0c1484387eb10ea1f7a854c3b7219e1f9a849c5f71c1e09341a18773a13609923a4d0ad07191d063a085af0e9117de1498e2104be0c0c70283d1217e373c84987730be617d42fb86291c32424486b82b11c02028414887db0fbe1db43b887f30fd642a46ed833d1c160e5c18050a99b9e097c10a83be8ee7424c31d90bf1b9e0c0c70283d10526388412f824d21a642cc854826505620cf47008ddb0492028410a8037077e1fcc3fa87f70eda1dc43b987db10de1e1c14880cb0bfa121c372852b0a5a386486dc3eb083942ce85f8dcf060638141e882931c42097c016805500a238646ed83e7042a14b41df87f50ee2202c85950d3a12618ec1b78293049a382c86990a904c201441a750d38496424c1818e0507a2097c15890d31c0143662ec84bc90e30f9c20086e5101a218443850d3872e421c868d0c7076d433e44287f2a17f013485482bb2127426c51350838c9e197a513c303219d0a4e149863f0606289c15890ce944f18fc12f83031c0a0934130826306920d1419f804d1bb6383c7058dcf042a0f4484983b584960ed43f9876d0fce0ee2149c63f04be0c0c702824d1c020924149826104c60d241a2833f009a376c7078e0b1b9e0f441cb90c8852718fc18190cf1c02)) (q (ReplayFast.packedGroup 6 0x21444408710a35308342e685850df6177c39385ed109e214444083a5060e2ebc8d3c3790e2146962ec87468fb70e1c3ed504f841a413c8cc51a3878e07fe2ef81fea2f716348bd51a1a2c61c3a8cfc6ef03360d3a8cec6dd0e851bae8cd834f0dd61bcc30f519b8342066401551998bce071c1068230a32f01f422151958aea15cc1b351938bae1d1a8c8c0c3042d463e23e85c4a31b170425f518b832e00aa8c4c6890e8d461e1a9835506a146168bf8240a3071c3c19981d48fdb161481f86e30fd9460618383a5041e08441068241047e45fe0df838706c60d9c2b1916104da07ec0cd802aa2fb1ee4445821f0b4a1d428bdc1d507321c3a8bcc30722ef0e841b2c2c906c70d8c2bb8364a2eb44cc38541ff83fe087a8a7c705229d45ce0df91718b2207e28a7c5e50ece453a8b7c5af0b620e923f3c21f0fce0f4a8b6c5e50e0a1c843b2516b860e1f6a8b4c591220542b62d885a92159459e3828764a2cb02448345163a0ca21e28b0c08b010a00aa8afc37522bb1b8c38747f191121fc28adc6af22b1381628f85c9207e1b8c7024837911a20dc2ad51598dfe1c0c30f506da0da0f4a8abc5910a81455643e884b0bd9454e18e8ed6900b201c4025151912620a64348828a29f1c843af514d80fa075a8a5c6f12293175c3a15147830a07528a2c5850b9a17b2826d04d2211450e0cf8540a2831624388513b8e6244ea89fc307069d17a62c185050bd144f607f9058a2770e941d383131c3144e63278660a26f141c03e8000a26b40d401551338aaa110a898c3f31e9144be31a8260a25b179c8968061045d44b62f390af0fa20824015512b8b06141c2f5512982024162893c5cd1c15449607e8242a1cb1ffc401888d10a21ee442790e5043d448e2d885c30e8d448670581b110a6087c3e1c8070f85447e2e18742a23b0cc47be511b8b9a161c70581d52233212c88bc87d0f4d32964468ca4a22b1c9c3a151138ffe200c44688510f72213c10f859b0bd91f763ee888aa223179c82047d38bce1f4a85bd0b70f71443e2c385db040e43bc10f510d8e561ca430f510b8a4e1ca436d51098bca1cb43b2510781fe136a881c5232205441620f8578a20717542a051018a46150287fc4030a7943f6287847d097143ee79783d11e1d43e623784bea1ef05dc0ea50f58a4614f2879c851109d43c643787a4a1df412c0ea409d8362380204dc09b001e0272876c5e50ebd43ae3178660a1d31d94873c69f0d9543962a585eca1c71abc35a861ea1ab0b5c1d050d3860e0e82867c0e7209e132c1008557043942fe18383a4a0ef177c83b50b7911a211a652c5df194942be2f390ad838e08aa83bc5ed108e2234652c7b9111632926ebc5810a3e375a836c84f10a2200a823c847207722344454e23860e0d9a710c115042d38562f38e149c3f211c81f4e1d84de3866152861e9c2b071c8204e0f84de0db2705c5870bd9381683385329c0317841e08207043d37ee2e88df58a3e15ec2998ddba0ce40fa6ebc53303aa373e41888890f49329610f85590ea132860df81f8910f03b409647c190a21f02437c8890f611fee03a812c8fdb1c3c3f4c84f10a222023f3c7b90fbb22343ff47db837e1f5e38283668fa706ec82047d1841608aa3e3c5d5080614fa3bfc3810b1a075a32cc6590cae15e22fcc72d09831c143af44a78536187a1ccc881064721443d541ed879220443fe87fa800b05943e24001800238140b18df5000a375c13a8dfb05b607b2002c0011c0a058c6fa84c10732383c19188750efe0012191c3230002058c6fa87df0fce380416b81ed9c36328c81d4005864607b470581631bea09143e487eb1c36193c29b8004873300047028163050237d2002ce210c561b4400243239c2a07b41c88e0a800f18cc43740019c2a07b4705839103da382c0008e210da2058c6fa862b064609141cc8e01000e37ec16784a71bae029414a87df10ea1f243f58005800a0c12003c3991c0207b470580011c421b440b18df50646091418087ed10c21f5c3f085f91bae0b4c70f86730c8e001a2fcc0a500be439414a439983da382c0008e210da2058c6fa8323048a0b2c16482cd1bae37ec70f805f0c8e0c04857826a8003058c6fa83990002189c85b8e1c873338540f68e0b02c637d412285f9094e37ec3e38e1f059a0b4c7008dd70732017c13587d3110e1f7482347c783da382c70a839102c637d412284a71bf617e40f68e0b0ce638041658dd700be09ac3e988870fd217f418e8300894f0b2416884a71c01000600086451c3614de318865e800338540f68e0b0002221c3e387e9072207b470581631bea0c7412282ff000b001412b40018fa6386c31881631bea091432f864f1bf609ac00081ed1c16058c6fa831d1c2a0e4412282570f8a22143e887db051e14dc7008dfb0596433c6eb400784d6001c14a44c184ea37ea0f6c1631bea07b470784c105023812436c67d015a0acc15340e5816e1712070c0e1002203923fcc7f910c21f8229bc2c9208e3802260c1ed1c1e130429b8e008e93094c3a444c183da383c0b18df5098207b470781631bea0c9c12282cf1bae385405283cd0726434414647f78ce614e23b8c8610fed1d260b78341212d14e605282908a6f058c6fa82c9098309dc6fd41eda0da388c1aa8dfb1c2a1d24189835906ae0c1c83681ed0a6e) (q (ReplayFast.packedGroup 6 0x8ba8eec6e31bad476e2e881851bad46d603f812e8fcf17843f347b98bc20f4c3ff8801111a21f43dc887b043e45f62ac8710a0eb17841e282ed20ea152c2a4917d111a1ffc8da51d990c61b2a8ebc2ed236b0dfc1e951b3a37e04b43c8c81510fa1e4283ac3c505da0dfc83a51b1810246a62108442a1631d1c1a6834f00a242c28c8c5d32321467643d918990fa21928c2c5d123ad460617683d2a2ff09341a6516b87e610f2422c051034915062ec85d717920fcc5e64263869a098c1a7405b8e4e016c2a0895912ba21142f287050eca1ad4176916b238e0c1c8c085b107420b3478a865f0c5e46d28b5c5412366016a422d1a900b615041bf895d12b208645f483c507662ee48ab8aa7060e471c10782111089455e1e286fb06fe17840d8858d236245f2422c387230a3cba3bac00d108a1dd28a1c5cd040644862f091209c830c1c8e3820f042245fa42cc6f1228515068d4805b0406178410c8727071e16148a28847109e223442887b9110215043b485e50e0a1d94720823f10b20c1c8b783a10d6a0b5c166836d035e087c1bf87130dba1d1c1e78c9f1e294526317861e90b30dfc1c686b510b13cc60d881d490b31c4479a86fd0df2197c310862f0c6618d479b8f311dae0f9c12288591e020b5c1668eeb1c8709d47864e418e4e1c142f2876523721a7c2f09145109e21444358881108e22343dc837f0b0a080c3888559043e0f3c1d986cb0d7213cc5da4d198a46175c8ab454180b646a42f09145109e214444082190e4e150411f8d190bca45aa68cc5e1228a213c428888106fe16143938e431c82452468c4e438b62175c8e38d198bc24514427885111022124444883106fe16142e691c51a3115068d485e1228a213c428888106fe16143938f3d0a820e348e385b11c861d0a8b5c37f0b0a1c4437b875e8a8317848a2884f10a222041bf85850a8245268a48e438dba1c4a2a0c37f1e7a346c2f09145109e21444408849111220c42c285cd0a821c42720c1bf0e4e0e1c18387430dba1c3c719c6f706cd34665dd91d717cd1b3e03d81d68a831bdc37d875f17ce0e1c8eb8bba80b746a410c8bcf00b608fc68c876922d617342c285e10bda21244448831109e214444086cf0bca1c9c38887130dee1b743b28e33178e15045e691d723722eba2a0c5930a4643fc2a091d90a7a2f240f28447089213fc7fe4e338d3e17342f085ed109e214443587270a0a46243624d198b0a17348d485e10bda2124427888910a220c444086cf1a321bec5e885f98bca17e268cc7270f634674385473d8e4e467202dcbcf0b0a17348d485e10e4e016c512873d0f6217b4427884b10a221f4440886b0f4e346454f876905f61794177850b19fa3c543668f130cca1134344845d23b21c2c4a5c6dd0e8d1f2628f81770a651ec651282fb05de3c7239eca250b0a46a44a582030bc20e3c2ec85d7179203845e680c30a02417c0c583b70fea21d43e48e450e761cf47218e410a5a422c71d90911c65016e5e785850b9a46a42f0805b0bda211c424884f10962234444885110fa1ee43d8883111021e9c8ee8d19153e478404887690bca476c04885930406178438987110dba156410e80e7037e41a40fb838702ee2ebc10b91d7017a2f340ac85230a7a111c8ec51e1a3522f3c2c285cd0bc2016c2f6884b10fa1e9c68c8a9f23ba20544278851110221244448831178e1da4332850523be45ae1b7837922d62eba8efcd110e261c4479a86dd0aaa10f41f88387175e475c5e685910a79098e0288262a3bb46a42c285cd0bc217b4424888910621b3e2d885d7179a475c8e38bae80b716142e691a90bc21c9c02d85ed1ebe213c425866510a221f444087a70d9e2a7c68cc1b1070646ba367cf5f1a32346c2c2859301221b3c22691d90e22476e1b781bf20d1476637b91d5837e15e2367c0910b2634644a6894f1eae13cc27f8bcb179210a423e905908ca171407b80fb080e1b3a7a6c1bf03ed016e08985850b9a46a410185e1071e17642eb8bc9179a475427f85ed1ebe3d5c42388490cca114c22f888d111210dc7a68df30f7220c401a91d7076e1fd443a87810106016402d821ca3ab16141c191d4a3af147c0c586e30a6547562eb8bcd0a3e17645e485cd040617840d88185235e1e943d3888910fa1ec4418884b042e14c42489036a3a715d40fb51d18886199c3d451cf8a123f828e6c7110d5246ee8dd887ea39719947af4795900e1e528e4c88d1045471e39390be83b301ec03f8aa083a307642a581d0a38b1bec38851c38a3e15fc0c586e30ba214ca87fc52321fd470606184eb02551f1e29187c6a37f162403f842109e2110a8dec04f01b946ee365886790d2219a8d4c727235217948278b6116d6176c2e691bb150e0df42c387050eca1a7c705884f05da2144440886b0e261b2c36386dd09fe1a248d28b64a3770ecc5ae91b9860e1f6a836c5db20d946de204853ca36b1bbc3a351af83aa075c0bb8183030a02045d78bcd178e0a4e29185d70de20a4a8d6c1c7208308342f39041224a08c28a3c581228d450e29185d7228546a639391a917a22db410683a5060e0ecc5dd51a98bbe1bec8d4837f235e1bec2ef8727041a0e9418391ad23670ecc5dc51b1911a21dc38851ad86fe46b28d7cb6b235b16148d59144a0db41b48a251a9979e46a45b051ab909e) (ReplayFast.packedGroup 6 0x13f62be84fc90a30bb47f548418b9237d21d1c3c7074520fe2ed912a907b176c8a24539848e14e241dc27d20e5008e01190948773092c1dc48398492421233dc2490cf50916122908a8443178411045f18bb617c2180c24b06010c16125830485ff092c17f426b848e09aa148c24905210a36124828c851f0924147429584920a521fec3e707f90ffe1f383fe88030f9c2004257848a095a263c5dd098d14ce28f85328a5f147c29745ef8bb617ba3a8c5df0ea108762f0821c8447178411147538bbe1d4a3a7c5df0e9d1d5e2ef8756899b177426644cb8bba132a262c5dd098913262ee84c8903f214440f481990a220623b7c8750edd1e6e43a879a8f0321d43c0479390d21e4a2adc87d0ab51f6643e87d8904321f443d479791121e5a40ec88910412046446881c82d322340b447fd8ffa20423cec8610f3911ee442847a892b221424a45ff90ae17fa2d3c83f0b4d207e42085a6903b20ec2d34797907a169a2adc8390ab511ee40e847a8ef3207c23d41698f2e05a2006c77900191dbe3b7800ca41b1bec8d1c71b040e468a2f4c5db0bd1087e2f0821e8bd7176c2f550ff8b1e175487f520b837608aa3aac5df0ea946de2eb91b68fa3179c3e84303807e0c0a3fbc2490fed41e631f9078a12f094c84b482b8bc620aa133c24d04cd09961268264882b0fac20a441b87d6106a36dc5270db505d6294817484c3093413045458a46151229fc5230a7d150e2918542890b0fbc242441787d6105a20cc3eb0831136e2f184da886b0fb421a42a784a20a9a26ec5e309b913662f184d889bf178c26f44e18bc613823b2c5e50ec91d862f28760862f094c18b422f8bce08ba114c5e7045108b62f3822c8ec717943b1510b8dfe442a436c25110d942261289088a093179c82451ef837207da27ec4fd23dd48260248092a40f071c118c5e704614816185861ea40710ac2bc52018852144423551ff803606a281bc5870bb6075c88c9036a3fb11f425e51fb8ee6214a887c1b1221d47e6137865aa3ef054404d51f58e7212ea8dbc5230dda46da8f4c72123d147760c391dca3e7178c2148578a3bf107c2828442a35f07e40fe819722c146262968d7ea30b0bbc3654815a31220528aac6350cc1382e03a82ef025d1d7e2f2872d0ebd213e2ed8e0b0f4f213c425885110fa22043d3894ea24f176c893512f860e45ba4a7c58d070602044a7511f88ce1194318864d0cbd17b62ed85eca1f316341c1808121d3075c858c3990e2141de1c38bd1860e0d2a5e7c387033e45ca5e5c58f17a92d862f081b1043d1b1e27691a88a7b141436544c1849a44ba02dc4c1075e016c2608b6117860dfc1d785db0e4217942c2914505da213c428888110d61c4438986f70dba14f43634bc98fba0f4a5b0c4c1075e2d825e3c54b0f712d865b0805b17852d86260837f16c12ef639287230c3d1b1e36586c709fe1a248d28bbe96c3130402d85db0b0a4514427885111020ebc8e28bc4953f21f440a4807a23207423dbc8070f6d1eae42887ab03a128962d8911e929f45f40eb494d8e2221dc445c88d0bbe222c3a847eb90ea1faa42cc5cd0e3608141e38831a0ee208e2a5854903fd15060618e3c898313045e78a9f0bb60e0c2c69127109e212c428887d11021e9c3888559235d13065e7915516c2016c5de82050b9a459c5e885e5037e1c142608241144a0bec28582ef1e263c5467e8665089a164c2bc44c180b62ef4102915516c217348b38bd10b0a17842f6884f10a2220438281bf10d6211c44688230e4217944a6894f09822f2c2798db30d961b1434487650d6a1abc2a08bc70b2602444188859098a11bc2388bc90a2612dc0009091080a0a0c32f8f8a90b3107c2aa85790e22149c14382810c3e329c31a8c84906316ac2ec85791792107c23884c48a83016c5de820522aa2d842e6916717a213045e584f30b0a17842f6884f10a221ac39088811b661b143448705109621f440a8849111220c4423888d104610dc21091f30cca110c26283f10a8211bc238885917922ebc0a584b69b671c145e6c5e50a792ebe36284c50d1243e242cc7050bca43a48ef453d8d3e1d92260c05b177a08148aa8b610b9a459c5e88705037e17942608593012210a4288846b0af2119431985b90cbe1acc26c44c180b62ef4102915516c217348b38bd10b0a13042f085ed109e21444408705109621f440a886b1092222441887210bca25345e386650a0a47cc1f8854123ea14f45e683f3230a2f245d7850f08fa0e1c6d985c5096e12e40558739042605cc858453d8e0a06fc2f285230b2214fc29e857910b207940cb9097232947d62a091df1e9e0de42878baf17920fcc8f58bcca3e7179421e84450aaa1c44874c28721d113068aa805b09822f3a8d9c07f236513065b08bbd040a17348b38bd10bca1c8426051678b0a1c6c1e39076a2ab2f3c8aa8bd10e42179c2ed85cd0b0a478c512850b05de17b4427885110d61b2c34f9166a20f179c2148511220d08ae2f3822aa3e31a243a251ef80fe47b61f98444a3d7164442c51e98bce13028f3c0bd093d45568aa874b0ed1479606b802a8a63147c29851558df606ec2f38bcf0b0a455438891e3144a0bec28582ef1b023fac7f18665089a164c22f85791c121c1c142865f0c6a3dd28aac5cd0bbe455443d51e3837608cc8f0c5e701fa)))) (q (q (ReplayFast.packedGroup 6 0xdec388495392a6255455281b11c3a2edc99ec18306f6222270ec38515430c1c422836307421ba43bcc6ef1c390766584914f238a174428f92ff0ef22a9c55485db207e1bec4238849109640ec8328821153e470c54d933d153a081442c871b150e20443a7823708de1a7c35489e91546142c08784e1083e10a455081d908854cf61c2914f15521bec42293158dba1c2a3bccb09229e471497f9315046e4cf45158be907061bec0c285d123421b8c3bc8bb926522f0a3bcc6fb12b6255c0c286df0dc24cc438d82050bbe174428f87a30f4a40ec408886f0e9e1de410b533da66e471299dc7fd00194c568e28b09229e4c5499b8b6b17d206c437d926d17720e0c0d881850ba2451c6eb87a30dba41fc94e884517854cde1c19336a673122c4085337a07e485c425531586de0e1499b8b6b17d22ee40d89314a66f061481f8889109206c483291c316b94cd603d812ca66702cc0154779818602fc35486a18d4a1a8442a8778a66301ec0e8532f86de1c42996c62f0e814cae23e810f09c14ca61c29199060e0d8c16a83a0a64f20241fe532587062222367c3830d9d4c8e1f785c4a6431fa481f531180fe04b2981c8530f2a04b2931c5c90bd547165898a7316124c448a792ff16222c2c2e485050bd64714423884b10422a7c88b926326054c7e23e84bea63b15dc11852638a16498a98dc26d00554c5e32486310c3d388e2b285631c454c469888b12a62b1bec93653119612453c98892ff14e62c4458a85c9207e211c424884b207641944109303022608f40e393150a66061c5829317263308348e35315838e4c5498bcb070df61c6c3a7869f0d522c3c0878429247a08c2981d07f162a29cc981929d160e4c2c98acb110dba21143718b04908b0c1c8e3834f069a05b442253138df61c3a988d2ff229e2c4c8e2cb11207e212c410836f238a2c52987c637261b19dc30f503780f60e0c81b5177860e45dc1ef530b87061c4a984c6b90ec94aae07692ab09914c1e0768128a60b03b410e529d840e4a72981c9fd046e2bc2980c2831fa14bfe97f8aa50b0e2f9297fc5810af62a9a3e7c2570ffa1f3a97ec6b30d5a187a97ac6390831167e2c486fb0bbe11c421086a9098a209c41492f51126167c3a752fb8406087a97cc4350af14bde8b1870aa5eb208454f855b0e22110c0d792eb86de4baa979c71523e14ac6958821ca383470435f849ea5e314b422252ef890212fa82ed05d0bd94bb6410870ea5d701d40fe52e9837e07f2973c7210e8d4b9621484d8a5c70de438952e18baa440c29f86dd07e2483a96fc821153e483a96ec47110214b6e2bb81f8a5b3170425e52d78c7a106a96ac42122554b4e2e4857b09f20fcc9205245a48a14ca968c41b0c7212f2967c2310207040c084802aa59b4a4c3a3447588ea11cc90e52cb80fe45d2964c157097e0ba4963c6890d994b1685b85eaa587132c08d86caa5830c4c36d52bf8ac215d40fd52bd81ce046c87384e0a5771ae427052b988fa138295bc64121b54ad62bb81fca56720a442652b18aae131a957c4e722554ab635484cb0992155c955c5a304394aa62148518a54f0fc436e90f4a54b15cc270526380fa498a951c5bf0e8d4a8607683a2a3434684299529f8d3e1d3a94ec3c716c14a6e0278418a53313148a8874ea52f41942995215a42a14ca3ebc1c70fad4a562c586dd0a8a0fc422252938b7e12fa948c7050ec94a3e39090eca51b1bec940528b90521efa944cbbd0b891f2636e87c8a50f161c0c39242a50b0dec0ea92838ab21c3a940c6a90e9d46f625b80a9237949fe2e9886f103a085c2d1849aa4fb470c37191a0a4f749dc93cc68f0e8d49de380830b0db549d62d0874ea4e716943a8527185460e9a937c70521d949b61bd86e3030e45ea935c6fb0e9d0e7e1cf85c4a4d3083411852678042068a932c02b246b070c91a52638b0e111422185570aaa074c296870aa4c31c6c92fc6fb0ea1135633f84d50909497621484daa4b71c843b45259890212e292bc421098d49560248416a4a711fc2e2506f839241ba8fad0ff080647d2928c10102bd493e0d8820304394936833852ea49717342f68203108e41fc10e5249a08e17b2923c531248b419442485eca48717243719224a48314c483288490bd5207e40f88948efb1314362877d10d548fe0e0802aa47b1704270523b8b0e17c291cc0bb005548de3788544a46b0c240ba52338c7a1062918c0bd01ce0562917c47d09b148b634f80e70842132a915c471098d48a62d184c6a44f039c10e52258bd6419c2995223838205d28e8d1d103ad48862a290a306a5487e3448740a43b1dd42ff521b861200aa90cc6330831485e88b88210b1a45f48a352159b9e074a907d20f0e15451641091450e260fc4909c6dd0a8946ce0eb9117236548463f485f0a41f155421e51b3909617c28d7d07f22cf211c2f85145953e208421e85550e2144b62388db3098944ae23884c4a2370c1c1b15113a3921312872d0a70191432607e9198a14f1dbc3c24b0980b62c2284ac42908c5422e02280490a7d42160e480670af141ce07b802aa0df070c0154baf8bba2eba82fc31f214d40f62c891ae9beb13c48d9488d838e44b2444c5db223522162ed911290fb176c87248718c5221c243dc249219121d62f3906e90d3176c82f48618bce40f242bc20722cd) (q (ReplayFast.packedGroup 6 0xa5c1d4944b067e51926a0cd412849512ea25944ea8db183c138802aa8d3019403082e0a89f0a5ca0f82bf1946347aa25c5b70b6a0a5c1d4833b28c934f62db85b520aa179c69e944f070e08fca254d3d9a7a51a2a35c299263551a62b7857128c251941a2833b0dde1ba41b6824f04de187c821946785360afaa32c5b50bca16a4a31c7690e8551862da856f0ae216a41b58367049e09bc18590430e8e0cfc37784a7057d51162db85b30ae2179c2af823f048235040fd819b00560a6407a80cf017535062db85b30286511269ec5e50bce262c4dd83c7126133360768ccc9a3f347c6b88d2304ee34f268fd4611a3e0a046a0546184f609d4692545f8cda0a42874c1b121d151760ca9234a85f15bc2b8942e9b3332a41438d989917322c69e8c9104f2348a645cc8b04ea09f46434c8b99160a0c68f545b8bce08fa85fc5b70b6a42faa2cc045012d515e65882851a71512601b8215289135266bd8d4904ea34c2a2ad0d11071514e2d4855f067a0cfc8805451886e1452a27c3cf079a35c29b3d367018951366cf83d11b05512e67f83cf1a1151263c480c4a88f0ac43a3427384e60da2a22c13722c20a6405d54438bce0bd41205441814a0a42a1fc5e50ed150f63398290a877044c06f543980ca00aaa1bc6490bc6179433b86baa86b0e1c0fe54338d26187aa18c06b06d550be1c2836aa85b080c2e68216a85707ec11f54298df60e8aa13c5850be1498e2bd9262a84b179c120542386921d1aa10c3450e8d507e6cc8d7b050234c2a0ec34d0a760d2a063c03b07fa4284063541b88aa428a75cd41b1d720cbc7bb541b863e0c747545419821e4662a0bc2f704720f729dac04302624ed2631c4ff18c5505627484ef18c9318e279850518c54a262ec9288a827116c319804908354c1e2759306a82305b4058802aa81f160c2f8540d959243fc56550b78a8e155c2f590b7043d502e0e38237045d4b7e2c492dea81313cc35494090e9e15242aa85eb25661312a04c893112a20a487984c50a8e17aaa03c591011606740fb43bf8da20efaa02c0490c66116c20c54038cfa18ec158869ca8030abc02680e2a7ff3c8c18f8e9ca7fb4ff47c08f6904fe37da9fed3fd04ee0a146fe53fd9c2209e47cf46c98b0a1b242f853fb90ce2132364c6c910994fe62eb85d921b54fde21b865ca7eb07a40d153f39fc23e8c13a8f8aa7e33e6c7b982791c0d4fbe31c863d0e814fb631f83450de94fae21b83fca7d3176434a8744a7cf37b477982791db54f96008802103494f8e2c284ff26a94f865118b0701862efa9efc1e301254f7631d90c4a7b70e5c7da53d9937e13bc4e852258af648929ebc79510a54f5611a822aa7a7030c09753d18b9a4f229e7c63f04c14f3688e865ea7974b1410e4eb5830a3ad283dc5d70dda41ec87a5353a6a61c429e4c585235617b29e3c63b04c14f1602581aa93e3142c27f89f0a78716142f653c18992165c2f553bf82ee1f1a9dec6ed0e814eee2e585eaa773172c27f85eaa76f042c082802aa76b02a406f53b38dba43fa9d8c0ad01bd4cee99d83fea75f01442a253ad80a2015429f53ab81de1252908c5850a0a484438846c990ce1b229d4c58d03a94e9e2d084c4a73f43d49cf9100a74b410c3a253a3841a08f29d0d10121ea05bc9cfc05303454e762d785b1074d071682481c5046221d42e0843109b507162ba81c509b6120c015539b89be13742ba93998b8208c23e3c58f0f8d4e5e025804f0a7d11b69c3822f045a07142365395a2b21d8a8adc0f521db03e40154761a1da456c3b053938b0e17b28f0c23723c14e4678583971df94e3e2df84b6a71b0834116538b8aca15d42345389886203ec26d46138c261bd29b5d389063e4daa9c4ce97065e3b528c1c5ed1096208488b9182a70f08240e0822aa48b172492252238412488a9c2c1b126814e0e14b82c2a70317649bfc69b0e8913462688518a6fb010c06f537b89ce4de623884c8a6ef1b748bd527d8afe49f29bac29707414dce2df8760a47f071491f537183063a929b7c57f23414db624285c4a6d70c747485369854e0b643958764a6cf42343c253658c1a1bd28ffc00f23fd099e028863f04cd4d862c29360a1df06c48778b60a6c716642f653618afe1634575535f88ba11342bc535d8c9a192c2bc535b8b9214ca9a7c7410e464cb631f86f4a23b18c49964ff59fea0c8488e4ff59fea3e629a6d34d269d4d663719358a67f4cfc2f5534d86424d329acc5c923414d3e9a78f2aa6af1b8c2e791a0a6ab1c3c9a9c7e90bd54d462c68821222e1c442ac81d4a69f0c74770534d86623b529a5cd39063a363a7fac31d1fe94d2614b82bca68f38a46e981211cf14d1628585eea687161443453418306222299fc88b108d4bfe42b8a9ca0cf419c8e141ad87064cc20d3c1ad0026069a97bd2770c3d487e28080c310d148560c28888a38b043c82c5177a566132a710c36f07bd2f4e38d83c70ea22244410870a906b4bdc299482f870a45da3dbc1b1040616040c285d1242a14cc417883520fe1edc710821c92a71b7490f41d9a38a2c2497f81d9154a2f942e685ed108e212c81d8a9f229e2f9c37d89531782216438d8b690e9e08dc0e3869f0d5228a45ef850b021e08c42e084e1083e10a48cb8bd292a7453c5f386fb0b9a17b44258821154a254c5b49329176e) (ReplayFast.packedGroup 6 0x1282a96d03b24bd53ee3b394faa4431bc4910552b8ac615941b4521988a64862a80c7112a022202a94c2ef14d940260b783a49f9b3f3480486c11ffd549e1aa82dcaa4b0e0c54d55238c760992a90c6b92211547e2b1856506cd45ee0d8917aaa3b03b4263551b80c2024a860c63f056a4302a8cc2ef1471545e1c18379156d5456136836aaa2706c498255118c6e18e42a2550f85e60f72a86c07502bd1eae3d58880aa17139c9dd5509853a0e9aa83c29729b9541631f8264aa07039c0ab550186463cc2a7fc7bd222e1b3aa7ec43109c153ee3908744a9f30a5c17154f78df6525aa7ac5e30852210aa79c6fb21f153c6086802aa9df170426d54ed8b0a172c371924ca9d70cbc77154e984b20b1aa73c3c724c151ae172946b05c553962c285ed1096208488b9284a55311a49548466a9c7087407384e081ef10a407b54e180ca025a926c4f907e649342f554dfa9164fc2a6ec3a106aa0b7aa6dc6b90eca16fca6cc4dd09c210a428e54d78b8a19fc35c8484a3bb0dec8ee5221a202163c91046138c06184aa6ac24d069544c627c9130a9a71b8c29954d18b964e4a4a5c6891295533e84581f6955f0dd41c08aaea92f06c48d151dda92e15648ee4bc7840e0f045e394cca99341fc81d94c8a99b081c1e087e6a3bb173c8ee54cb8df60f141e987e70ffe169444554c9878a531e92f85a516c12f261e18bc9290d412e1e081b11afa412c3bf54c5a0fe40ec11085a524bd530e2c683810e2143a62c690e8a9833cbc1c98f0097c72db45f180ed145952fe1f685250af152f62f285230bae1c8481a54bb819e035401551ef8b22065c8f754b985a21d92a5bc0f904da52aaa5ac2c906d552ce18694b1837205d296dc56325b552be0de8072a95b094c1278368a3a715848e954ab885a01caa54c091294f51d4a3754a58c66436a8aec57f22b9299e28184ff09d2299aa51c51f0b9e1e5aa50c91b123a00aa889c6a9239a1b2c2a3911310c5473637d91cca86b06fca1a470d8e1a152438951bb8dc615fc17691bb25c5527e083882aa93b06f404481f6a937040492ec51124b9526637d871b0d524a62a4bc58d030e4d5aa4ac42108e2147c2e783f3087a204c8e48811098a1c545e65493838e08baa48c1010d72137a9b4c0b326d11b3e2c686cea6171634985548f8b061c42921c585248552362c18712a8db093ca36541589e650529efc6312185489602293de8a43172491241698a4205a223dc3e908f550be31e942ea917192464f53d583764f52a00c0ad28015226023909c9c470e1471152418af61724920548183765202133c34904cd46de2c791b6a90f1c6c1e1925ea90b1c9c8a5510b861e442aa41c5e90a0a213443386cca90308d488848438a46210aa3fc4ed0842131226ac5c5016a1352a3ec067089610d2a3dc20d0bce1c9c2ec85c4a8f31c6ca0450fba1f60f341e78f0ca8e70fac1f6860f0c0e163ca39547785ee0f72a3ac60f0c0e197aa39c65f08c551c6289944ea03b3ff47f0827b1f453e9e80e8fe10d7e407a7c9c5c30e8938967128fa704f23e4a9f1c5cb27c54fc69f8883b90763da41418dfca8df0fac1f6859308d1519617983dea8c30f1c3a8c75128b7156410f54578e4e1d12a29c5e50a4a0fb48eac70523a9513e1f583ed0122164c232544d838e0daaa25c9a907e626c207bc0f70906136aa22c297057e0cfc1d0544381862d92a17c53b083550ae1c283dc9b3f011c6cf541f8bce08f2890c5990b4a4482658cd3919620a0c6c153dd8c66197a9b3d43f0e85455e2e493c884c7098c2b78b089b5b1a1c30f4005800a0c126bdc0650125325e64b8d7a9b4f16dc2da83a49b4750fc3a24d9fa18a18ec3a34d99809a4f726c9c149048135c631a90c09a37050c1204ce98ce60a3a65cc6d10609098e1318d1b079633a2131cd1b19720f2c2b7944d284a053c6b88d93049a0d2419e82630c6a37026c9d4571b3d35f61038b609aeb18d46984d718ae2179c2af942a9a63011c8624d258c161a72691caf122ae2c5268dcd1b19730f2ca1f4ca9842a14b45884c9b8b6e16d482a456f8ade326c68d456f8ade0bcca1f4c9b8ade0bcca214c9799520a0c6984c87853200aa2b7cc9b070a326c2d9856f0ae216a465c941f1a3e093c3278c8700ca0d9c1ee8309193e0afc16382990086050c015809707d6117c648c4b701bd321e64b8c871a460a146484c87850e0a046434c979ae234941418c969aaf117c04b4d418fea1fac1804d3d8dd2187a670c45b0cc932e664d825b285e09b42b7857106ce0cf419f8ce106320f2c65c826f07ba51842f185e50bce009430a865f0d7636641718137022133862da85a9288d32e62da85a91aea338465c94471aad32e61c9887b19720aec6be90d10cf5326e69e8c9b1a1134a69b382569937326c674c38728b5326ea2d8c9b287e513264dc56d0ae2179c2af8c9b125e24c467481fb284a0654a22826d01f201ca674c5e7126224bc2db81e3246a350264dcd3d2896369ca27856f0ae2519412983091b260dac140828704da34a464d9453067e0cf4a229413136236b4674852d1b4551962b785e50ae2157c1b4824f04da51940fd8195288a24344c589bb10b226e2a32c5710ade0da4136824f0b6e17942d4855f03c648d4a22898b137626e442b83eb0b9214fc4d8544f9a7a35d2a25c5b70b6a))) (q (ReplayFast.packedGroup 6 0x9441d05401931a439ca6483810b0a5004b0e87692992588442588210e4e0c1c8b79623ab061d0ab10c83d207e2d62b0ec1b10de20a4c87f81771e62222488b8b5110965342a00c5850e4e5004a68883d207e17c427184f32c3a587eae38b52ac3b1c9c37891b728e643fc885891316964bf49485401870216140d8884b222e075c03a8f3102ee211c83f8727060e1c148e3929126ea0e84100821121aa0b3416c85650aea54340ab851301c65004027960b27be11a2b0dd3ef21b5439e1c081b121ce586c1d6904b075e3804a668075160a41fc17495d3108e534458e561ba1ce53241c081b12c362fdc9a08b32ac37439c390838103621614b0e9341120e242494886b9165a13cc2f8928710962cbc88b91b70bae163c79890e302ee586ab0ec72103622c5c4b28969111248540bb8bf3252246dc2eb858f21c6586e3739100ac330e3479e5613ab8e30e2887c6e72bb5439e1c081b121ce0f0482583af1c025334887807520fe0ba40bb88470526534481f8b4d2ba62c42873d4c9070206c42c296131096445c79881770526439c59992151881584ea68883d207e2cac59792518de243fa873c38103621614423884b109a472488b88671e62075c0bb807505260e040d8961905ea494487395d31656485461955d38a26574a873c721070213fcb099143079e439ab0cc293070206c458392151781585e27986caa1cf1c848739290a3271bc48c956138b962cb4948869f2c1b4abc2aa93c8a5ef175c9104aaf8d5e1ad437891b725ed2636b06898d15b22abc60283b3168d2abe1c081b12c1e30b43938b47155e1da463694850df631a4b08d0b1228d2abeb088c2c931b2634557838d2a6530a61e087650d7230a24c6c98d2c2629ecb0ac30726ea016ab09cabd075e29ea4c6c1b1070253244c687272c264854b088b48ac272634a6496130ed2521463556138e4e584618392910742199417682cd1e2926361c081b1131a40fc90a884720fe3804594498da99206c44c68e01075e2c2c83f8b451692211c37885d70e4253443a3869b16812636a648381036230ac594898f131a30bc37885d711121c840bb854524ee4a4435c90e31852103c31985151e9d583e1d78b46aa1b06c4a86560d8b0a163456c560b860e0d42b04c6671099581e40b9140ac0b05dc05e942cabff02442c994352bfe3002ad5c70d0e161becad55603890257aab00c70522120db416b83aaabff470cafed1632b5d4f769ee8464abf74dd458455f985460b9aafbc6390c6e43d2afad2af167157ce02581a4905b20b43e1821cabe308540e955ef909e29e2614c50509e630a2af6d0d7097d57ae28984030971489e1009226abd34d8c92f54b3841e52ca89cc63522714b4696884b8a4e349c401555e78a0e04baa86c21d03ae039ca8655e588fa143c25e55e382ee4d42650c387194157863168256a1ab0c1c88490d506d9577e81a8484abbb4e5c06f40578816422c9cb93ad00ad4b5627292d4abb7438c94855cd860e471c1d082510ed553262c283c50df606c4a64912103ff211cae681feabb3435c25d55d78806163c849808708c9575687f84030122144c88f55d381b20582ae8c6651e85573e1c68f32ab9b166c2f653558b0a4d52ae5c6e30e1957265a6818714f94a0e2a59282899f179438281bf2212133c2bc55c78d724a42ae2c1b10439570ea0382f50122541478e8df305063b8aae0c4d70af156fe2c488210e2615548a055bd86623b6a419c4fb106556ee3328f5cab730a5c9ce55b786fe4f22adac37f05d60f4aad9c6fb279156c61e28f46a457139c91555af86f21c32ad6c7052a4156ae1bc8c02ab530de45fc511385da444aad3c3f32b4556963c9812a9067173c1f98832ab4715fc2e7852eab4306f4a9752038e0e480aacfcc7d23d6306aacec5e30852566e29387010af1566684581faab2f1c148844bc785da0dfc5e348338b1220ca69ec6ef1a7956562c4916aab2702f415e55918df60f1c38d954b24be2244410832b0e15562e27d916aa3cf0afc15e868923cd4bb637d9487234622442a592eca41f428cac58418906714bc41990650cce21e4907558f8d0a121282dc4eb20b556361ab8578a1270fb4849558b8c720afaab9c68909394a9e5de95728e27208454f8713254e10f2400c80107a555161c0858d0df60f14aa2454d8a9a1e5aac4c7050ec5561e5f5920d180556161768bc6ab071b7498555818e8e49dc821557f860e4dd2abec6ef0dd2438aabdc1c92a5d55e63769100aaef1bb434b8746a98f41fc81d94c6aaeb203c1ff55738e8a1d0c3739042aae34834630556f85ea0b1aab6c471239220442a6912aaad755ac61283c5188555ae1e083c718c155a662e83c1187d559e0269504aacb0cbc7c155638b721382ab0c5bd0af1557e303860f0cb955769ae865caab70e241ee55598cca3d3aaabc6090c22197aaaac1bf06d5554e1b583630e020c5aaa8c07f13e9553e3328f4aa56f015495b554d87e62b0aaa5c6fb0e360f1c4a650bb8c0642eaaa4c3432a8f014413255458e1e21dc83f903b24e62d82aa1c07b21d1550622f86648d4b1a9442a52518a224942a9fc24904960e6aa9ec2ef1f9554ee0b78316aa7353dc55b55378e0e1c0482155358df62532a99c6651e6954c62268664a0031afc800552f885a210a250c24d04a20af224ec49d0b2e) (q (ReplayFast.packedGroup 6 0x2c8c37d83c5252e2d5c2bf86e322ba468443b85992a594a5e2eb8057012252a448f94010ed6415c5894f1d832a52ca491c917099e30a449191b90cfe17942c980910e4e06fc382929103ee25cc0d5804b00a23d1c0ab816105b60bb49f88cfd26bd248e48789171852133c2c980910e4e06fca1a87050cfe07dc591910916ae25cc34f81ab2376012c27181612ade0562487c4cf1852245c48789230ed20bb478e8f4785ea016a491d3490b2602440df81f702ee248c7a390e7878a439a7a3c5852c422c945ac88490b921b8c94b4923837e52a4048940728021da47a383c512461dac82b8b14a693164c0489434921f245c267890f1851301617a829705b9015e2c9819d00ad243e2c980910e4e06fca1a870503ee442433f89730356012c028890f18da016a487c585121e301481f85f109e6574a602cc0518db0bd49a44c05909620843408b1092e705b40b79600921f1a7c590903f0d72213458f88672c3d19fe0df870509ae44242c994530bca1c9c29191b70bae210ca97940708561dac33f96010626187a267cc29122e133c5a3890f18da0f141d98c05070e589a487d1b907663012269c6fb2b6d133e48b84cf010a022c614890f12e6245c269838706fe4bb2ac2c76b238d4bb63b48f3c92e70ecc4ba89730ed6415c5d8490f9222243c3b592ecaad340ec87995e8a5db415c58544d3922e133c042808b185246e497681bf0e0a135c88485e50e4e148c2eb859128a615e43b58653086a134c2e2555986ea1bec3f644cf899e540e3b491caa643158c1b344cf9852245c8dc84cf25db4bb41d9866505da3c5417a8bb0a5db2d1499092eca767125c36252ed968a2c6c340c6e32b5d133e0df870509ae16448f7940701c6514c26781f689af094c127836c899f1c1488485230bca15e432984d70bae1c9c26781590a1e10d4038836d06261a3c3a386ed285e187c34084be899f1c1488485230bca15e432985d70e4e52f4015807106da0c4c34787470dda438a071c7052212148c0df85e50b2215e426b9453280e175c39384cf02b2057ca5e80e305720aac3a383a12ab21b9c376825325fa318a267c5910a46133c28a44c782ae058407384e3098d30a648b8c2925da4ecc2c98091286a55a29d9c59301222cc4a1a83b317e94bb648b8c292b0a540c2c98091037e50d48b2836f075e580c2e485cb075a2c945908b1d27664bb2b01c857075a2c92a81c5852a060dd41d98b330df60f144a6d5b30b322532ac2d603122e06fc8b2836f2b09580eb018916ac1f13fcb0c56038b0a164c04881bf03ee05dca8183b32c0638145975603920e164ca298705037e1c842f280910a46175c8f79407108654bc8f9841f005652f4b0796031655583e59685cb0bda211c8e48db3255d540e0488593037e07dc0bb916506de50d458b82030b9a20f4423884920fe21bc5d6942d017a4f242ac821d05ea540aab7c2d325214e2e1b781bf22c9460634f90d5a1aa2132614cc2923020ebc1d68b1aa3032fb41d98b28a0db4fec3654c2986fe245c6148769070e3cf2614c37f23d630a49c5906d040e0ebc5a285c910fa4602836cb2905da41b29c5d60f185930a639083c1185a30ac81f92910e0a213434f8c2921ab219cb0c4e01831248724c6c6c11e65245e48b898d1c022adc1d98a829e5f1b9c9604e01931a0e047978917131a0e041c683cf1e1a0bd402d8b12931b245c700898d21aa439e3b48f46a1ab0f14183937517d126364c689171c021c9c183870525224dd41d090d505b20b340e4938b12ba5732700c917131a38048739569875a0ebc59150e797ea0ecc5984e019c022b141d78a829c0306c41c08e0105da53343f38203166138060d883c12ad6266c4cc8b310e424a4455782032ad217448a391db030a1e9436e886f24ee085c8719045017a096c34b956e922f589470090e7131a245cb1483c5150a58ae1d98ab89e5f0e347975629871a589e1bf8f2e922f1c9cb138585107a40fc2f685f11502172c48b5627909a219c393838d21f60bd4948869f0d7258642798aa2ac4b3804873898d2c4a1da47a383c52afe2aa2b12d627109a219c39383070e0a4a441d090d50d3e1ae416682d903924e2cae6961f11d54e2e046815700960134027960b27be4e2a700d0e7131a3804b1283af075a29d2b12caab076629da700d627108e212c41096251c0215641bf85850e215896b13837f2c49589e2c2883d207e17b454085cb0de243fc53e562590a62014b1283c12301589642688670e424a4434f86b91582587e279961985da1b2a557c721155e4a42700d03b20fe380456383c524be169410f55c98e0a4a441b582d121f552462149490a96f021ca00c1c9296d439e4c690e7280257241c087692c3158367a383cf1e3957262c287272b92534441e903f0be2245c279961eaba71ae45a9491789c651cc2799291236e1ae435786b51696245cae7c61f0dce43faae4c3810b0a1c9c0d8884b109a208488b88671e6205dcb1295c92682450c90a9291079e1a7c35c9617182157262c283811096208488b8f3102ee58940d881d700ea211c8e487272b92061c948869f0d722c7c27995d3163a144cae755d38b92211c8e4960cab931c9c590929116221a7c35c82f52ba62d4cae485cb2c19589639391b70bae163c880853f0dba1b9c1f5870f0dee1d94871961d84a6) (ReplayFast.packedGroup 6 0x474635a87648f531c842c681b10e0a58e41c190f9010215540eb87a90cce110c27787650d723162438c4cf121e47440d88871034e0e0c1c69491030a3a62aa6c1b12c6d524662e933d17fd48c60c285d10362080c423884920fe21bc10e9231042d21c618c84cf121e47442fa95710a261c840d887050eca524436e86e910e20e0c8ed5491899e243c8e887210e0a1d9418c85f52ae2144c0d8927710e25534a48963718b155360c287210e0a1d942c682032a9a13cc43492411e9e02f41f8948b0975553639087050eca17644dc89b52a9921c60d8848718ba26c44d785cd224e0e0c42588892792208487186b903021be4386840518ae21c42798f48aae31c842c681b10bb2312c4d289a118921734893933d030a21245fc90650a661c1436e91f5aa9a1d928e8c90f0bea133cab8851321fe1bc48e891f52af7036458455718362312c99e8bf90de226844d287210bb24a44aa6c6b524f553ce37d8d418b1a0e0cb084aaf8b1a0dec0c1954d1e6117d626785f515962abc267890f15a22b4c42c8abb0b0a174c2f6884b1042212483294f3159e470c556830715a61bec56885850ed23cb438583b70da23502a79d4f318522b22a79c5d715a22b4c42c8abb0df616142e985ed109620842c79447071a58a4556870f0dba0c849d08f1ea88f1da4a424aaf921e133c2fa8ad10b0a2b2c2e985ed109241945578acf23862ab4a2383072bf5511e2fa84cf15a22b2c5578acf099e161448785d30bda1c14390884b153e511c56484f907e610f421093091599511e2678585121e174c2f6884720fe2aec38287210bca080c27f9447043e06bc6838f4126be3d0aa23c4ff0b0a17b442387050bc21d9434f86b92c622b329a0c3b115592abe26785f50e0a2abc3908ad10f731ee43b24aaf8e42238c47391b7155e4a441c696290d6a197c79a52218d1247763b48744922f175c0bb92208beb245c61485f4936753cc630469daae230922fac917121e133c4d9838f0e4e1da48e88319060e3cb48b783a10e861d1437794030cfa3b8c34e82b3076e39143fa8039211a1fac12b85f5060147461c696291e7926de36e9312936716340d883832c7a57bcac389b302ee06141499616936706c410188892ad643ba48bc1b1121e133c48b96390b1a474248bd635071e16340d8890f0406133c2f08917268226cc4db8c5318ba0e0c2e991dd030a476c90b91470dbe1b843d988650f4a1db410b906511060edc29887110fea122c24884970dfa2154a51866f0d894d060d883832682449c42588210e4248544448bff02ee4c2c36e8b09238e0c1cb0585b1288e0e8248bc7210362245c6258383236e55ec1c68f350cbe1c0c3248764aaf70e0c4dc85e50b1a0a4c0d081771e621db444187110dee55ecae64917a24e212c4109325267a175c3909583134a26845fc86650de2245c88590512522544497e5635921e133cb1a858d036258e48e8cc5321f20e0c04084fb0aaa4742b1cc5cd109d58d6267890f2c7a1c842c681b104061784b1c96352c7e314c6128c5d0706174c0c29217228e1ecc3d2821720ca0e5429896418916528ab1fc383224e211c8e485cd0362485462893c90aaa4a4434f86b9255e315ab1ec1b106f64d04b1dc3b1184958e6b1c89b9136a312c5578c00ac731c1439081b1224e212c41087650f72560c992c1772649560e2c785d72b0644023dcc6650f7158de1c19214ac6b06c41018b6122861ef462e91170706451a0f6c1ed080158ce88085450b1e428ab18c3952ad958be9a8884aac2f317c9068c22abdf31349068c1cab7717240c386e329c92f3637b8bccaa1b141427f8c44a5db18e486d490f899e243c1c6962925da133c4879629071a543459b85d9167a3cd433285131e6613cc59c8429245e11f4359948b096e101432f550d8e4229e4b178b3c921f133c53c858d2c4e2cf44878769167e1becaa593c9164e1724a428b3a921f133c59e8a790b1a589c390962f166e243c59d85c9207e57bc423884b109a2cd483f911710ce144c39087052b762c9c94891c7060e08041d082cd2a1956ee28981b1040e0874a8680e705d21d9482c869f2c2e2ce2487cb37063214ac37890ff166a243cadd562f8b9653449e488470aaa57d68e492910d3e1ae4afa562d8dba45eab14c38306f22ab2b13c38314f158960b7962180a206aab01c3b3156d58061d983af17e950be029942eabd310cc03955e5a9760b0aab7c5050b1255baacac43d02ee14b4597956f8bae4512ab4c5050be155361cc9140aa5f21dcab48880a4671d1c3449482a1cf14fc91991009e8f13e4aca47b98d72245a267c4cf0b120dfc87382030f72133c7a390e6a2fb211c425907f104245f410f50e7899e439c21b86652a5e0f147a1552f85da3c5417a8b14929b1bec4a6538b87820f145994f47886e19947a350e7a716133c21b866521cd3d1e1e78f46a967176406c869b2bc95006028909ca7171c8426784370cca1c143b2869f05da4e2c78a82f516254e2e28290d5281d4a5e41095ca8f730bb43dc50e785da3d1e7a38f14985310dca814923aa9a2afa48bc51518c63d3a487c5890a0a503c4258821153e1c442aa86f9087a110c01a8870899f245c61484cf121e248c87351a1876625f2873d3492342439c1d98c1a9df737cc77182791df54686048859326923d340bb938b16b6))))) (q (q (q (ReplayFast.packedGroup 6 0x133c62586651e9e13cc9848c4681c7133c3898c5301c60a8438984cf07ea300462e86e310651df62b581bd2269167e33283791e690a86267871318a607b407184cf0e261df4150859e8beb0ec4613459f886e19942c481bf0b22175c29189b9136a31843b4837909f6167caa58dc118b2309439387430e8a2c24373953720860b0621785788543175c0f681bf0b22038c2c49407099e1c4c3be91eb0a461794390870528a626d42bc8379083e13ecadf88270bea31645848431085e0b0443f8667088610f403a83f123de43d401586e70dda120c821861f25fa0a8434342c18b222c244da84370a4656bc36e90f52202435c20c81970c7200aca5d84830b8a02dc17a82c08efb47ac60047138e26038c1fa81ed099e1df44388c51166e3116833903e90e3133c0f683f501c61c4c3be858509f2172ca7685eb109620844388c5f13671bec8d348718b0a172c27c85eb108e4724a7687210e0a1d9434f92d50d72315a3bec58517f62ffc27c85cb25a60fcc2f581771096208454f843d10e21112389c4cf03da038c61485d70b2206fc29185850bca1c142bc841f0e262cdc2e685ed1096141433f47138b0a13e42e585eb109619fe54f85910e264bac22140e387ea07b426780e30cfe314c6258c6118022cf404885930df61df462e857f03164d5c1b792e88f730bd47e8477d83da133c33f8c4b0bae46dc29180e318c21bec2c9809118a606fc4d985470ed21ee462c84e90d5211c43be92f3253126ce0f684cf0cfe312c0df916506de46dc2eb852301c6318437d859301220fd46008c530ed21c44ac8887f184a219c39387b918b213a435486c516121a24ae1873e8f73178c900869da6ba197a33fc0e307ea19fc4d981ed0b2602442c283f5099e06fc8b281f706de05dc34e8c5517f6314437d93588d3b07b40df916506de26cc048858507ea133c2e587b90bda1a744249065238656cc62f49b383da133c0df916506de26cc62a8b37155f1bec9e849b383da06fc8b2836f236e0fd42eb805704ca161426785cb0ed217b4771884b10421a74198870c8d3b56cc601467f899e313437d84cf188a172cad493c881c7133c0718c4b03da133c59e83f5180219fc62e86e32bfd19fe26781ed0cfe58ea2fac4e92259038e26781ed01c6024434e40e387ea133c0718c45099e07b42c98bfb1e9a05dc4b985f518a125ce2c28e048beb19fc59b83b1183d038e1fa85cb0e4207b426781bf01c617d42c991651e9a0dbc4d989730356012c0288c6d16111ee61fa87b8936707b41fa85931e9a05dc2e58585099e178427f85eb108e212443790650f72080ca1689b30a3e490c2988beb091620441ca917c93672ffc1d88c228f7313fc0f685931e9a05dc26787b924862c623dcc4cf167517d62c28bf91892543437185eb098f1fa4ad740e383da131c33f80e2898f07b40df859107ea3d340bb85e50e0a148c2bc841f0b96161439084cf0bea47cc3dc85ed108e21248e4886f285a02f458484c7121f2ff41d88c20898f11c417a84c68f73172c2c284ff0bd657d442343f58f7230a41fa47b987ea07b426787b9121d26862b192b4921f314c8f58c5d07e610dc1c389a103ea022c48749a198a647ac62e83f3086e066c487c4172a9d21c603a8555265e07d23dcc3f50e421c1421b87b887eb07b49a483f48dfb0dbc9e443f58dfa0fd40f684cf189631344d289a110b23074438808b010a5612438c38710b2307418381bf264250d237ec21f0df91ec63b592708f5306e40ca81f68dfb133c34ec7210beb1c143dc8c4a88ef1aa459c43f5899e2cd410fd34903db1a74267847715761c9c1fa8aad0bea121c487820315a216142e685ed108e2124425884d20fe41944108a9f10ce470c56786fd0a0a469c2ac8555043e10f422180350df62b4c948869f0d8a18940f646fd890e503437cc6dd2b5d11de487869d099e4d041fac4cf0d3a0fd456986fb121e1ea456785d10afe17d42ec8ad10bda21644258abb10421c9c3b487b087eb243c267869d0f522b3c2bf85d115a217b442588210e4217d42ec887115920fd42ac870b0dba0fde3a3869b16110fd656885050afe17442f6884720fe1c14426886710962a7c424886f2392147c47088e50406178410e87650d3e1ae43628acd0d12108407780f128fe20dc21e846f08ee1bf437c83f107ea0fdc25f921d017a05f4a1648718d3a133c2fa890f0f522b3c2bf85d115a217b4423907f0e0a472439082030a2621c44d9822101ce416456684f31e8126ce2ab821b0eca1a7c35c8acd09e6132a438c5f50a261a7426788e711c6243c3d48acf0afe174456885ed108e41fc38287210bb2080c10e80e70eca416435a8acd09e63d3c9ef927a8f531a742fa890f099e2b443d48ad3288e216455d47a98e421bc438288e311ce17648fa469d8f5206c4267869d136621c434ec69d0f52243c0d884cf155e3174a798c60955f243c8939325155d524636e9462a64b1c9c4879127109620843d485f50bb21da4b115231830a14ca557c84b222e1a743d4890f0b1a06c42fa84cf2c2e57bc0c2851303a601d4918469d8f52243c2fa84cf0d3a4c94b1c8c0118c21bec557532583624c946258c0118c243fc1bd81830df658b2992d33d17f24c943e3469d8f5206c42fa84cf0de243fca2395ef0d3a21c6b1c890e8f53133c48787a910e1) (q (ReplayFast.packedGroup 6 0x1f049c9859b16c148a68e4907f01da088c11085572451463e2c2918ea683461452853258e0a135caed53238b0a54ba890c6dd2b5507fe89081b10b0a1beca6381fe9adf1c84948957d0d6a56024a5c37f1add1aae07786ab24391266ad1894b093103de28880f69c2f045470b459f8b0a167a984c0e726f54bce1c090e4a5d749ec374861f0dde49ea968c52526454b260d8838129994ad61bf870ca563142c2f852ad8a0a142c52552ab897e12ec23e851aa533149c37a5271862252c2921c26d223548ce12994d4a45f023c83551f5811241aa26ec1010a1e11f426e51b38d361d1a8c7c5c929a545f625d84bd0a764a8a8bac79d101914be2e4852ea2e7178c8c75163a39241fc2d285a125614516208853ea26b141c03e91b2a25b03b4956511f813619949f851058f8e1d2487f50ed8f8e43fc0bb9376a1cb1614ab485051096578c8a25067820e53c2259c2dd05c609bc2594e7f9cfe419a839c6890d89419e27a92aa9d0b03b4742505d87064f227e8c07d22e93a169558e7f8aae132a70dc2ef00fe381a614c2ef1d0926b612d82c6934701fc221467f88fa1434972459f86f63cc2267c4f50b9617ac423907f2392087e23881eb81da4ac20bdc7bf20fe20a442393c0826b101425b40e38b0a0e0ca804077899e07b4071821f086e04d403b807503d630041bc817b03d254ca0bdc379167a05ec62e83f78dc6470c8b1870c82f726d44dc85d90b22440c29f86dd0dce1bb41f8817b083e108462c850f245e4bf461441eb87ee167c03b8075026a087c2c4843701c6133c33285050cfe386c2e68c450bd207ac423884b109a143c8e48a9f10ce417233fcbff207e07ac425850f153e46a45fe43f780ee051c1fb459f83da01dc09a821f01c61764267867f03d2268c10f84370b3d268e21b8665037e148c2c48b190a0a17342f58c291a26212c3828fd08cff07b4071821f00ee164403a85890bb245cc881853f06de1b741f8870d10fe199c282844482f716243868817088101de267813500ee300433f8c5d0dc605ecad7467f83da16447a6819d099e01dc07189b5137247bcabd867f18b2143c23e8159271241ca33fc4cf01c607b409a8077137226d4600821f0b2247bc7a6819d037e55ec1bc85890bb21084277867f10ca456c0ab82e9239a1b2c63087138d3e45b20bdc87920ca470c59e4077899e087c21b8665026a162407185d903da121c0df83f709c6143c38982030b9a17ac6148d131bda3444423884b109a1c1483f91c910422a7c4338fd100ee01e48338e7f02f605dc41980bd20ba31144d1417b8b1207d474f836f0e1a1c442aa843d07ce14b418189ad17fe315c404817b2755419e0738141043a3c542ac82870e213f462c48591220a19fa389c0e307ee143c2718135043e17640f684cf0e262c6470dcb3b1c0b1b8c26392629347055c1748bfd17fe17249318849109a419443385310d960fc434f86a92592300c2df92908e2706fc2c881fd06de2ce4adf8827109617a42cb89a328fd0fde10f84370cca07aa150ce1b1f1609e47d141eb8a0a3d3a09ac1ed026a0e1c0df91eb043e10dc07185d9099e199461487210e0a52b4abd81eb02a63c5479a827b1de62c243b282d70d360b0a0f5c08b25a20fbc2e084810e2645840f59234826b07b41c381bf043e038c2679435134207d42b094ad032a066c15083f7026a087c0f680e3099e26e40df89a1295a456c0ab94b507ea00ac24080bb0b8630a4299d4b906d504d64dc813487ef26e41c381f5033606540df89a1295a47ac21b85d907ee0564968848121d90fde4dc838703ea066c0ca81bf134252b4a1a85611c090a8615081ed070e07d40cd819502ee26840df80e323d6087c2c484370bb2133c2e688330bda02f44238849109621348e49065153e219c7e884e30a1e417429986dd0bb20fdc614505d8b12176462b8421087a0fc45d7869f0d5245b462f4fd1a95a056496883ef090250c40154e0581a200ac07c83f49067173482e942c854307b41c381f5033606540bb81bf134252b4a1a856101c647ac10f85890bb2133c59e8b3b0b9214142f48847109221348e4906510ce14c429983f10dba0a842878b39084220cc5d789a38d3e1aa48b68b3e9067243409ac0d1026a00ac1fac26d295d0a8659e8505086e19948118ffd1c361da414387212465087e10f83f5054207b426788331802317437195ff167920ce0f683f50122164c0df81f702ee45941b7821f01c6144c15084cf0b0a20cc10185cd0bda211c424907f10de50b405e815901ce08744cfc559279120ce58c89731675087e10f83f5899e0a846248c4b10660fd241dc4f3188d20ce26782a1189207b40718c4b0bb20e1c59a883302ee05f40c481f50cca022c4cf8ca10ac220ea4cfc9a3133e121c089850f0276051c6238e7f1c7e21c604f80f121c920ee7a784f3188e11f4968813109b520ce625903f109241942e485850a661b74a8185d907ef1c841fb4713a86a32840458085032a00ac24080d125a10fd65fc8c4516690a860f6859101c65754a8181ed0b2206fc8f5852301c6176426785e50e421c142bc82a109c6144c2878c4b17f256a43328585166a17342f58f3510962134410886725c61d9436e83210d3e194c87a8f250d96435ca3e835510750a860f6859101c60a8404890ff0806447a150c7050e42) (ReplayFast.packedGroup 6 0x15d4118565789f2498ab2ac2bd1611201e40385ecaca31b8c1bd936e854f0c1c88d965107410396844867d01ca0a9ab29c3b116bd593e08a81d2a39b13dc8e6564b8156037ab17c66d0142032c85a8290abbf149c18b545980ca5162ab2c2ef1499550e71b81151bc5428685080caa3ab17948ea5509abbe1712694c6271a51535e127825105c11df60dc877c8eb717943ad94d6a4e71bec8ae519f8706550a80bc64b197f32fc3324bd38df62f4a7c6c0410f9e0ff2754cea9066655927bbc3311eed3e261908f7a94d702240478a5180561daca844a4589ee514a51bc5d90d3641420efc1f303be15e2514ca291f1a18947c44a298c5a189c80b4a1ba39240ec8958a0b8aaa1d3a4fac6fb0fd10d961eb83648da7592c5288a450da6286c9ce8297145122de1bd9127030658ba369c6fb116e28dc5058a1b14d6161488a86dd0da627d41bd870f2c9e2202369d64b14a2282c50d9115116e1c9c3a286370dea1b5c3698389037e0d9a536c2cb07b9282eb258a51116e28dc3b38a6b14da1bec50588b98b0a17342f6884b1042469a45bd64b14a2286c45c88b7070a0c1c88d83a124e606fc1b387070e02471c152826d0c3e467c3b5565185920f72939ca1b2c9629441c288451436592c5288385223609bc50d8307074222e445b86e90dde386250dca6b2c96294450d8a45a29e29b250dd64b14a249cc1c28a45117222dcb288a0b10b24f5450d565194161bec4fa95ab8b9a41729eac1c7046a4f54ad583dcac9f43ccb2755ab845e56ac167856306d5593e8938a0aa4e749cc522564d841a415ab25ca0b075e0ecc5228a372afe28a2939ca0b076228da924d51d108d21f62c29249290d154e3ff855310fa40ec2a49272a0d306f404490689047208cb24d40d108d4c7698e8764ac8f1dd43f15645a116439aaf2c0d301b600aaabac3092bc955460e385f2a24b139c9dd9151108d17ce115912504610a3e1d78b08800b0a341478003001617cc2fe800504ad5446a888545220212d42c7929a9b5b149429385b90b7636b2a20d4411d320cac751544186520ccc79d4a5ba882020403d8a5aa883554456b535f8cda51021abc6650c620d5c19d86d70cbe4d742c786f4866b189c01e9575066934269af86649a0f34246838578ac870e441cb8f02aaeb1f342969574866b0cd4122563f8032004404b563d856235d2b1dc1191c6d58de00c8011012558d631382570f8a42e4336853888bb1174332563180220a64862562d838e4a44b11c5c3046145362c5914ca4b308241145175821e3e761219492843f472483f8203043d100604885930baa100c3e3851300ae11940cb909301a249620c7c18f22ea10020c6c16703193df613c82831f393af675e8eb1063e3df275ec32f063a3af2b0bc389282d58461d88c42abff211cafdc6a92a3913360df84ccabeb17242e585cd1699133611c84cca6a716149a955ef8b9a50b443788490bdd4f2e10185850b9a4f2aaeac5852495573696495c3a7ae04aa9e8d3d11db51fa62c285e90fd21c2aad5c1fd03f201840229410ab53011cad1c63504c9561e2948523035556167f586c12045560e0dd8235045d533e2c8819d299d56060dd91e0aa8f0d24aa3557b83de024a826c54b0aae110a7f7c20d0e5a41327c1c58b0aae07342214191842a06427bdcf831ef60c9c7f74f8386360c747c155719a1a343c2e2554fa84e54ce8239486aa5f1564401551da39240ec3ab55038b1a0e0438743e1870a0f82a80cfe320060a047c854f3806e085406254f1868a5412a71c09f0191501e10a8b0ca7a33c541408f34a5bb196497c41eba39241fc0f550958a1a4252964c5cb0a0217ba8e0c86310d6472487985ef0be2165c2a384c4a2a317742e592dc9d8705b40d1482d879601da3abc4cb0992155493a44cd87124592111c4f528a6211c9e894068443088c11085570ab2168c2d284cd22a21d5a3ddc47109d603b42e980c30406087441687bb0f7e20743c991c09d533b0c1988ea8a2cf0614877504b83624cf25b0c3c1040e16148258b61259241fc0939166a9ab0de43f654d3a25e4142446c235037e0e24834808f111953362e685eca98b05dc0e79294a96b0f14a62549d835e15d4a715461821a4d22886d10d2bb5208e103871b104617c262dd461078e0f0462d546198420f1461e545b8d52309aa29d1c920fe3a12988c2eb262105ee3df817b1052151c26554078bde17c42cb9406a4530f148d7c4f5111748a4423888a9afb46bc6be535b8af64d6a938c20f24e114be2bd852ea5831c0496052e18b265272867c5dd219d460e2c39182a597162497052c389ee4b0a95ec11d25794a962c492caa50b16349424763a54a1d8aa23c47f0d0d50c6096844301ce4a7e20f8555253e1382a06c207207641fc38d9460a5170f143548754911703b427a888b0be2166c2cb854704424a2ca8e54078a9620b29e8c59b0bdd20b6076882d099139fe07684f50bde211c3b2907f23921a7c73f4ca5878a32929b1c507281d222e27a85ef2452211a442c6b709c1200e44587fe8eab41fc81d87530eaa1694a2d4553878a1ffc4018885207643cc9b18552a7830b0ca9182bca23344640e953ab852e0bd41614e8387de0fac25f4e2d9c5a048474153778d7213729acc2a301754d5e82c82d30cfd4d2623e94fc9077141441d47c1a1e6))) (q (ReplayFast.packedGroup 6 0xf961f2894ea2cb08cc0dd9164a2d71a7c8c2503793a643d27bdc3ad12053dde9dc92b325a93c8686a926281bb17641f5801707de009428d80dc994b13cc931884b153e160c210916a93a71bc40d149cf81da231a4d5c52507da16448ea499f8b22175c29f494f929e22cc4e989b901be253c45984f5139e26ac4738383133e40da4d5c94f1166037c4dc858509ea273c2f5884b153e46fc4d2852507da164c8ea494f9372037c4a784f3139e26ec37d871b0b0a17ac423903b2501253e2c280df07da179427989ab139e17ac42581c70e0a59ec4868233129e239c4d28383242e210c4d8494f81be13cc2c285f11096208488b894f23c6239a4d5c4f30bca16141c7852507da24c403b823f0be252a442589a5153e108421e91d50b22512c39089aa93a7037c27b89bb0e361aa4935889521e6509c4dc40dd897212dc34d80dc93a313dc2c484212585273e2e6890c9387470436549ab8bb25a4a4c9c57b249925e606f86150c1e1aa435d8519204d2546b218f20926f081ca8949199ef63ddc1958f7a91d7231c44589e2916b4b1497d4899876225f23c6c3c30e2f1c6c354875287cb0ebc49040f38e4e26f206fc0df0f1a26ac1f289192aa2083407943e593a224dc06f88eb0362246406f88eb0f1a26ac1c083eb242a4cf444489cf12f205dc2eb923681bf27443c689ab1232037c079c3af1325037e3c689ab123220f44249065108e41fc44c83e50e4e22d44de8937040606fc4e1897923d60c1c8dc8387139e38cc4e983c5296a32943df92fb0e2e1c640db81b523c24d6c07986dd01be28dc4a851e18f1a26ac41e8307109620842c28177069e1b741bf870e93871e341d989aa937b179c10692d0916b246441e884920ca175c4e791c3116a25e23c6c78d12f226f42eb89d1123231144e749bd8f1a25e48a789d30df60fac4de88eb13a2161448c8c45299a273c4258591104243d436e83790e1d26f68a789d30f1a072c4e889790df60fac00b80291232068c0c185cd2ca2539490989ce8f1b1e3445ad57f12a11e36b68897913260fac4e885852daa23ac48c82050b9a453c4e98857278624dc42481c710de41948f088b512a21e344e7905b246202f406186dd259a270a3c6c50b2786212c88b8a9f0b0a0fac2eb86f121ea163c4de878d13e95b564e896d112f20e144c9914f13a6246442c8937046a0f741798950ada35b444c956d3846e59eab68c3b112315b3e2f381c7297d037e10c8113002e009406f89c30186274428085191c7a090473583db05de3932b66c5bb0b6a15e22d4c5a90b564d72363c5830d8d5b2e1c188f6ad9301ec56355c3ab8617aa7c9c5b11f251fe62eb90f487930f243fc8294ad8f18dc30f56c58e0a1da2763c5cd279215644444e679d8e085473356c38d3e5362961d2c323515b0605e82c2ad7f045c6e45171833e45c292fc71b24be411c9e156bd8d523d9ab5dc4f326a545ce2ec9172ad731aa450d524989e61aa492448019002075ab5bd0852116024a9d3c42109de1aa49d3926aad6b0f2c02d473f8dba1cfa44bc07d0a12450443f88810cce0c8c44b565183061744b2856b384ee3f2ab58c0c3176549de3749276ad5f0eb458356ad859e0daab55c5d1030a4dbab54c5c1096d5a9e82c94d8ad4b1c041898366ad4744cc8d3549983364b6a70fc7bf1c3d14ce3828532a60f06ec119911089d713ac983454d8d52153493552739126219c8c2475786ea49ca2a6d4990a9a223a110c6a90eae03b411056a1841a44442bb8fef04590a9e1c282a6ad3f0e1418383a106ca0f72b4ec1b10f750dce1b981871e61591eb238290a2a7454c78f569b8c1a1c1c18b8366a1e343c48a35699843a211c2a585eaad2f144c25e569585063b428b3c2030b02459ab49c0250052084c968518f830e463ab48d3c7279e1d02430c58f21ea44042058860ad1f4f3c9d7909ca1ef0c8c87b50ef840643bab46c4530cc15a2e2569218ad130d742bc40838396020a819c59121e900fe01f9032a53710dc256929a9973059c65c568783d20e32b42c04925e95a0e21b8094ad0314b401f877782ce1b441928776986f30dc5a852dd817a0b1a61bc3b3181e0ebc5ee957f186d453613692dc912f41348a647c3820621d23dfc3c50ea91d5e3e188970f7e20a407686a90ead59fe2c7809aa75f01549d7567da15e170c948567b81fa524ab3cc24324d20902b3bd23f0af14cfe382836aa493492493145978b0a1bec2d08597267d49de3919276a4eb49d4a3f56758bb21a6ca2b5673830a14c20f6c23f03d959c61e29142aa5b54b4423566f846e575a0d9c0590366074ab36c2f92cd708dc1ee439f873a0e7a9cdc5d124614dce34f939a8ec74dcc3b153078186087c3c79306a52b0ba41ee505b8ba2061410b4dfb8ba6030c82d478d80fa074694a817703a23e0c0e946ab8bae1712079c57b0b9a37ec41985310076027c31486ab0ede1e340795269837649a2b34c07520d5599e12d861eacbb0a5cb2e5665ab8617baaf5c6871a79579e03e95e6a99706c41c094caabaf03f49c64801a22e2002200d6630b8216c428987c72bd610040b68ec301a2575c8cd56638b8216c4289840701ae12e2710ce211e614b362ec869b2599598631a869caa8f18fcaa3565f84a6093c1b1565d841a1cb41d3565b86fe1bec9a95659821e1d942df85c309c2) (q (ReplayFast.packedGroup 6 0x8fc48485cd107a211c279928b133a47542c9852507da183c303866306fe596c4ce900703e64752413c21f01ba08641208926843f073480f898f01be13bc2c4955f043e05dc06e899b2046146c48494cd104e212c11c8155222e388446f501f839a242406e8203043e05dc0e680df13361614a668847109641fc88b901f11be06c4710930505ee22ba80fc21f203e1334493501f83c6529a10fc1cd01ba086406f899b0b0a13cc48494cd108e41fc8e4901f043e44fc8ed9471115e0f94896869f2b1226728edc7c7132e242446f823d030a144c764513fa03e07344cd89090b9a037c279898f2abe408c28d8239109e237a10fc585121253344259117108e40ec8e484f31322087c457823905ee453c89f899d131e1bec7b3513f91be242491b9281132d407e0e6861501be183c8a7899d0d765af2493c0dd0432073406f8025003e044445780ed1d01209eaaf8f5e81bb037449388272c9a2572413c0dd039a266a264c82711224e9a06ec927039a037c2c280dd099252040dd8235203e263c48485cd229e2674a54822f115e039c27a95ff0bd5407e26494810b0a073406f9581115e24242e685ed1096245654f91be899313240e68915131e237cb1c8908937b43d41a4853e92ab0cf419f85448993132448ac3cb12aa3854b2681d88e1f060ca7244c98b0a073446f84c90e1e24544cb4977830a4912387c5850b1e2424893884b10425b3c37b83830e1d245680f9244899348dc0e68997207e037c279884d10ce211c81d91c9039a453c4ce86dd01be132448a85c30e8e1a2435486c4922b07348a7899d0bce037c1f785250b8a1c5494644c9838e07348a7899d01be16c42ec82311322039c23886a9099103764938585039a037c1f589151316037446f838112ee26f42f6884b227e1b748ed89970b1e578c2a151db922a07344c588df0b0a0e044de85ed1096485c48451818b62170ca31513f8b0a07341c089bd0bda212c41085e707da540c94186f7038e210c4cb91db121126f62e6890892ef237c4c784ed0f4e503a06ec927122a07344c5837f122a073406f8909107a212c54f8821037616142f387110dee1554a5f85910b26265c4c784ed087a0fcc4c891e301b9245648a89558bae03ca48ac9150b0a037c4bb895513be2734a85884920ca24948e19319130925564bb80df0df6005c0148025003e26f44aa94a12632240c1ba87ec92ab083489f905712a944fe41e884920ca470c106931920ae251a4dec585135224344d8950b109241948e1931912e125de1f7852528f5245639689bd07de1494a3d85d7227e24544e3883d109241948e1931912ed44fe8cc80df0b0a542c42391c909ce1cb40738db326f1249e49380df127e13cc0e6892d0bf2250435486fb0b0a23ec2e685eb1096213441088670e16254c362492791f6460446880df127e13cc2c285cd0bd6212c4249065039a24b44939237109e24ca493c029002e234449d81a523864e6c90b913f124d46068c080df127e13cc2c285cd0bd62134433924d12821da437d86a926a61b2c1b79294a49b0734496914f126246e4926518181be24fc27981cd125a4f6496a893f0b9a08e43b49597047224c42c291810bd54f669ec893f0b9a08fc8a795b312814f669ec838311a14f660e6892d25aa08e4498876906ea46e449352d581be24fc27985850b9a17ac4268867114209048a789410d524612968c4f704414b16a7c895ca587139c2e585490aaa17ac959912aa50306147104f778b063dda93ad6792719407e0c289089ecf1aa493a4ea1a03e1aa49458f671d424a0447788e703165a7c46b5281830a060c4d8969f12f5407e47b89df228606c480f921513760dbca3b524d8766249a89fc36f0dba44fa8d4d1430362407e1e69214975f036434d93aa87cb173410184f501da05eca299698839b0f9406f81cd175e13cc80f8847284d407e81d89bf229e24925d7c0df07ca07342c285cd09e617ac423903b137e2ebc8d4924d203e06148a796cb1d8d49360e683e50b9a037c2c284f30bd6211c81d89bf175e46a491b914f109e27028d4d14f11ed407e8a789de9c170e0c7634baf87ca453c5d780df039a17342c284f30bd6211c81d89bf10962a7c4638e0b237e2702705c0df039a17342c284f30bd6211c81d89bf175e231c4b088530f2a183c3038d130a32176434d8e83017a197c705946e9a27164c1f583ed28ea118a5d7d4a907ca453c1c783e5175e14542ec955f0472185430786bb05ee56047af8f5b1a263c54b4986bf0e6a3d625d7c3e50472037c0e684f3289e557c7a749bf8e364a3244cd67d05b608ba0e6c1cd12420f948a789bf13ae47ac44c49bf9242174428f81cd040a185406f85dd07d6183c35d89e30e361aa4946888f11261e5c414886708e227242ec91a92abe4f644df901f0842146c5d780d912b946a6a3888bf09ee46120e6c921040a18541f280df07d6183c478858d249a453c35d89e30e361bec354928d111e22444379065039a48dc4eb939b0dba257496680bd20b5073654f88210b1a037c2ee955f27b226fc6dd91a90e2210840e6855aa49b248410289c908e213a42e9854d229e278a2a6c5dd0e36153291bc58f206f175c1f58017005240dc29f494f8ed25af21f2c0df129e0f941d784f30b0a17c4aa7884d124a48c643392138e424a448f0c69f2c31) (ReplayFast.packedGroup 6 0x149c292862f2619130e2618a5919f5130e13b8d3b1aba0f342de85bb074e15ac167823119a2159c2dc82d109c2359c2b494b9206e130c5c886a9172d130e62d83c719f6130c0768d6102aa295281bd45b1841407e0a18cfaa037078c67d5015a02a33ea52cc3db1ad5145e28b8a591ac14056291852903c606927c4cce7039e326272ec25b069930de61b8c549cb30dbc0fd4c6598ca140c27f8a5c98cb295c2858c648fbb0f4c3ee87529caf396472e848f1cad24667c489189d5f18c437a4ea99d520ca4193832b1d5d4016380909a9fa305bc0d24553878a154a694c0391a51064601b81909bfb13ec6fe48238782208a4a6c58512993e7e2c5913492ef15ec4bb4f9b8c525a027b4c5812ce53d960a7957a9973189c85949938b96264a192c32519713d6e2c0939a93930cbc122403f8c5200fa397c72f13913cbe02394f09b330aec6cc45cf8172563a24cc5cf09313b0627294949d4317649754e8f8bb249ea740c5891fa139dea6b946a9ceb0dec8c14e21acbe4292707c5d722f937f62bf91ec9b7713dc89648358afe20d2666c5dd2ad927c62c19568939f161c79849c98e023cba4bcc7071c1d25d61bf9628929f13cc4e148b58b9a22d2493c5012b9923ae821953711d309bc1b5488b95720614592485d8e5e4b0242dc66d104f203c0c7c85f0d19031e314852d018e002c0c7400390b6217485c908d28be000c12b47638baa45123acc7590ec63e6c1438dfc8ec73e7c3acc7590ec609f470847639f961d6613d827f1c0d1b263ac86c91f0209ec7b947599ed23e7c1408f9a8d9309d4b5946bb9c2609e47c246a393e227dc2818ae08cc73d4424b8f488c2b3d6c78a86bf1eb113260e3955288f303fc9c643c98d72596210fc6b9021e1d8cb2c8759263907ce35c81bb021e596411881df8ae648f20e6c3792a7903062e880c10312085a06fd57f218903760ef81cd229e07cc06e80df00ee087c4dc88b304461a7cacb421f83be07348a780dd03e601dc06f821f05e213dcacb869f28a6476210fc1df01be22fc44e858509e61324a6641cd83e6037410c80df0c2a0094307801f0d7607341e5876900ee044474096bd139d073630a860f0d7607cc06f81cd129e26ea0e6c1df0e4e07342d8821f20aa258210fc5d90bae16c406e80df03be07cc30a860f0d76087c35496bd0e763d941e4858509e653347a988470a2a146400b8029238e52a40d58ea08793275c8e386e312f9073606f80dd03be07cc30a860f0d76087c0e683c912ba543c179950687931bec35484f323820f2417486ca879317341ee836f26a5073606f80dd03be07cc30a860f0d76087c39389e309e6073417b83dd06de222c07393cb0ab206c490888f7295227020e6c9e30b0a037c06e81df0c2a183c35d821f299a211c8e4907f09e6080c10c81cd07de1494012801f022223ac46380ed044633340f58e810d46171423c83c91cee23a41ce8364843f2484492858509e61aa42f88223108e2274a8e82f701ce53e447f41f383be03740f9821f0cc61b2410c8921047e46e48d046c98c2a183c35d8663043e07cc06e80df0d921aa44f146c993c60f143b490148cc7087c0f989b8843f07cc0ef80dd0432037c2c2823f043e1da427985f110924194331890d237226ac4b891c31361132642688670991198e0f9821f0b0a037c3b484f30be2213443381df09934784acb421f843e07cc0ef85f901be13cc06e82190482183c30389bb0992055432f90228993183c303865f10a1087e0f980dd0432090411f858501be13cc2f88847239240ec94593a7295226920f9c1df01ba086406f8615004a183c00f914f0d7607cc3318585124e087c08884f30be2211c83f91c9104e0ba40ef872701be1aa44bc86c90bb247c210fc585229e0f2c11c8975119e13cc35481b1204e087c09f8155099125d617b8585299a212c41086fb265e0f7a493c0dd0cc607cc8a78925124e08e447b81b105ee4cf41ef83851309249e331858501ba077c8a789250406037c0f988c7099e2734b3a89608cc707cc30a860f229e1aec4f181df01be1aa41f5901b01ba0864012801f0cc60444099813f1cea409c24889c92cea2572331ce8f01da22fc17b92c483e70f6c1ec86150c1e453c35d80df03e6278c3548663047223c430786070cbe0e0c802466383be037410c8025003e044496241f387b6185430781df229e1aec1e580dd0432037c012801f0b0a07cc3318239022213cc2f8884720fe4724474c82711170b8c14b8960904f13cc89694f91145198e2c288cf11ee533435484f30df6211c8e4903b2a3a3d9c07388e9099353e491b81d883e716148a781cb036207cc81b9237043e533499e8847239240ec2648e23130913269d38e2312e9087eaaf85dd124a244435486fb084213246dd855a83e7005c0148025003e07cc49294a10df6172482e41f3836217341c192152b66277a0efc1cd03be267437d80dd01be266c2c284f30d5217c41118847115e472481d928d1ece16644c794a920ba237a0efc1f30ece07cc06e81cd043e01dc4c58219133608fc3b48909107a212c41083eb0a4a0fb430786070bca1c148ea89ab03be164c0f389970cc60dfc7fc8ec10a5a1c3210fc1cd1316037406f88af133613d44458223078a1a7c8b6899c83e707344cd81cd043e262c06e821901be14941f6882700ee)))) (q (q (ReplayFast.packedGroup 6 0x16ac1f885b9097e148c8628051050e339489a8d9a8107093452c808d018e18a401d83e701420c6431a82490a4614a40c68267192a33946ce812100a20cf4339943d1b0a1f7c1cb86d10fd61e0442a83050c8a0024330843701060692133c0c70c6a0a1c13d908319110636296855d0ad605dc0fd80a10632148c10a85f715023e2464a8d9d024250f485a94f2818f02340508319049a011c6ba80c7056e29640c6826705761244296803b011a028410a83030ffa00fc21b83bf29e61e143c1879b2172064ca1e81cb1b6a47dc68b43bf822651a404b430381421e2c3d087e51016064ca1e8d1719aa072c3cc42bb8076028418187fd0f164262133c03b042a099c850830284cf1244aa08d78831b063424881a9067a550467641a98ad215ac1b3418d849a031c52c8d75056e011c314803b07e2023405080bd063216e42d581a9067a063425c845f21d6193c13387850f061fac85c943d1b1635341cb83be84cf0324089809b012e078c0308cfd022e332a0d4c03b014233cc66f867305221f7c3f1909f0f120ff406484370226045c04b80611991063612680c714b218a401d808d014216f42dd833d075206341cb8d8b0ce60a443ef87e3213e1e241fe80c9086e044c04d81e31a010636314803b014216e42b38665086e117c1fe84d910121ff461890b90f160a54064867309ee36d2063c6dd225902360468d210b7616ac28b80c7031a0d240d482bb0e8d06a66b3818d8352145c1338d55011a348412685bb0b561e1c0c68d5b07a22c2412d874719a2358c9ef864f1b5932362dd85ab28411e1e063808d1b3234820d4c08d1a42031c6cc808d1a42145c0d4833f22590ee61c883b48353337428b8d5907960c646ae839121520ee20c6c0c70a2e023469085bb0b560d14066cd990e8d031e28b808d1a4216f42dd85b90a4616ac65b818d018e06a419b834519ba35641d48d69042a03346af92b70f0e1e7a066c5230a5a324459740c7811a34840c68047019a099c6aa8cb70a2e0c6412685250a4614a42b4856b1ab6367c161825b1ac6504c52c8d5f007609ec69d864f0cc20d9c73b83dd086e117c19f833d0f3235846b48cdd039604942488215018d06366468517019a099c6aa8287070a356a066c2671aaa145c0468d21019a096458483cf1ab903362918529031a06940664cd19ab6099c6aa827b1a751e6609b951a819b06341338d55196e0234690824d0b7a16e4292852919ba08540668d5b07a229e40e78c8d19f609ec69d80650056024c09b80ba819b32dc66e82150b56145c0468d210b72148c19b83451ab235a47cd8d5f256e1e7c066878788aa12f434d9090819b148c0468d2119ba32dc10a8517066e35641a28d691f36357c95b84870da2059c01b82671aaa0c646468121019a1e143f58d64831b32dc28b8319011a34840e5878719ba00dc10a8cd1066e0d146ac8d6902ce0634368879902ca3596648830499a3099c6aa8517011a34846ad83d11612096c13d8d63210634ea3c3d01b011a348428b82671aaa0d0c6ad82871919145e2dd85bd074e145c294808d1a42148cb108cb70a4e14a418b8d591aba0e4466e8215063e2c5a28bc08d1a420134ad18d6284cf023469085bd0b76149c294851704ce0cdc1d3831684cf145c0468d2104ce0adc2dd85ab2842023469082671ab21e1c2dd85bd07520adc6b282b5196e16e42d590d71abe12fc24b8bef19230e446ae4787811a348418f832119ba551c6b44517811a348413382b70b7616ac3a38d5b0a2e32340468d2104ce0ad465b802f0ad61574aa38cdd03f60ca410a81cf14ea0cfc13f8d591a760634167879d19a21e1c08a917c84cf145c646808d1a4215ac2ae8c9104ce337486093cf196e0d1410a8d5b03f6073c5394c919ad232446b3c08d1a42014486286351ac532460468d2119ba32446ad90911abe358c6b884c1196e0cdc6ac82151f35324628b8cdd0ad615741b781fb0a2e32340e7808d1a4216ec2dc85230ace15a48488d5f0a5a09fc69d82cf05a252e46b384e115da1aa45724517811a34846b58c91011a348402385690ad6145ca82833f06cd145e04685171a41367e0468d211ad735d46b14c91811a348402385bb0b5653c46cf808d1a42011ca7885178b7616ac15b87468353011c2918529068607a40d4408d811a358a261c04925d90236261808d19b9130e6b580452029023680f8d6b0986356c0468d6108be426c04d408d811a095428b8d55057e522c89f451789c602346b585232826357c020862d065e095c3e6880f0f12407c2dc85ab0a2e324465b84b9042a1244503850907f932462dc85ab00860ae40548c908a2f138c6af85b90ace16ac66884db230632dc15c8d65096e123c1fe84370a2d460e08c917d813e53ca80fd01f19f609540468d6b029e0af280fd01f1ad5451621b809aa25b16ec2d587469ad744b46aa808d05e6323413c8d3b225a35542dd856929721da46b5513f8d82359a896c283191929663248a5898b718cc232408d9ac635ac8968c5b0b7a16ec2dc85250a5215a433295570ed20beca5c8d3b04f232340438139028a023491c51358a5a125c5ec512d98b6130c6ad83d519f5429629385231d5d426e0f78cfa98b7355462d82751a75316e2618d5b0b7a16ec1aa8d5d074e35641e7831d07222c241c28bac8987130c1408d5494b3) (q (ReplayFast.packedGroup 6 0x9924a8c9512c860e4c77f4ca78472022c0fa4c9d837a47d264cc7270f61325634d85d92555324e6498285050e3dca649cfcb05063e02648c593240132361b79354979b20f442688670b9a56dc5e69618990f4eb484e4c858a121b2a413c625104e2152640c6bd0d823c5a62dc82d174d30c634a84be97bf016c5824bbf8bae55e248cc1c7259d21ee19f950490ab189401d83fc907f20fc08f81271ba520fe6f1811d1cf1202e7898deb024238f23f5c4ff15051f963008d248e5718d432f46638cc638f2394c7290e56438c9ca47a18a0a5314872479b9d5254ec48c479998b619923c3c18b03062b3a3c0c01124cd19f60df914d06d919ce0c38b3a8c8b18cc31890f48a4b0dec9d445178026025a1dfc5cd107d0ee63298434876b071c07e8230860b14a4aef424b9aa234dc13c8cae848b2f7c3548be6831b0e1c0fd408388aa495202cc1d907b900260418009011a159c2b48059031a09f4122824b0a2e0ac432d8d75195e320410a8739077e32b2125c18d060a09d413e8c85010634d4aa086c11a5909160c6827d04ea0ba405e85b90a4616ac1228cd9060a32146999413097e34ac24b82c7280d09160c6827b010632346ce86bf1b35063602c818d1a96020c35f8d4c831b063402c8cdb0012023429182b12122350c6a887391952353a0c6c0590a4634741418d471912504c6a1818d092255046a2418d8632347466d80370c5a095c3e6880f0bf60ff202cc059031a0c64122864f042a34bc1408d9706aa36246d28391079e0ed2122c56b0012023416a85bd0462020c2b485bb0eca02f402c818d05d2461c125824506960c1c10a8b07162a2bc41e38d2705023642122c0bd05d2092c1c38385042a0912125c2510a4e149414d96c7058d09165398d2316110166004808d048a06341288319042a0164322833f068a18fcb18824b192632541e883b91931191628b912c8497149429480472871016628b85bb0b560a1c3a38215006e02f419f83451b0a365c125816705aa18ac6698d95013e016440583e7214d18ae2dc85230b564adc3cf84530979145e12885270a4a19f431d861e848b0634004808d0a46193c12282871b2e0d146de8215225a0ac48488b110a5a36ba122c64f048a329a1dfc52321222c442968c9c848b1804004808d04a214942948244831b06343278cee848b011c0328c872189063618c8009011a063404182510b76149c29285ab048a32041438ce519de0d1431a861f0cfa1d1a122c251017a16f42dd85b90a4a14a42b4856b0b56011c032802b05aa0a8c14c96310eca08c467390910c76091425f8bbf16ca0f1c5ee418d84a2149c29285230a2e33641418cef19020b543279413199233ac04f81170c5a095c3e687890192091433e914881070024046818d0106336413a82d719b5020e004808d05b2020a182c2751a5d020e004808d042a020c1df818d0a2e00240468319013e045c4058785211a0c1416b8d1d1a52352a182c25114b218ac18286551a8d18ae18c879905ae34721dfc2d7199d020e0c68009011a094434182751a5e16ec2d58a5901061d1a0c6c18d066e002404685690ad60b5c1b6418d831a002404682510d06365c29385250c9218d430f418d8012023416b818d0012023434182510a4e14941df861f0c6a19121dfc6490c890916678849719d506361b78009011a1a0c12882e906a60b5c36480838a4e149498b40098012094c041818d048a0cfc1df912c848b09141408cd8831b091418c862b05020632315c0bd048a0024129808305160ba429385250c56096c161867714b2187c32a864584f6351a315c009067e0c6429185f7042a2c446d5852d21223682122c009048a18ac18c878106320cdc0c6462b99b20cdc67242458012020c0508319007219cc1228ce506760bbc67a862b04ae1f143e690b90f12191406242458072094c05083190f0e0cec3cd8a5905de53cc3c2908d048a095c3158dc28f370cec01c825506321e643e6878901420a2c17480bd1b7e3444a7983d905e259523ccc2570c5636f23c3c3190f0317dc6c8467384aa0a2c17495928c8b02841468215051e0e146724517807200dc66c43bf94b233ba004c0090632338c2fb8d868107020c14582e905bd06362fb8d26818f18ac12b40838012020c18c85f71b0e085418c85f7006e0284145852306aa36446d4943d0fc61e2414094f30196349c09084871b4a0cfc64c92b71b56031c6d0408381060e4c67340838012338c14583190a460d54672828119b233bc19f8cf5031a020ca098cea8013028418c8397077e002467283d10a2e33cc868943c8a2f0e5c2de80bd0b760a2c17e83a9077e0024919834f05d2145c3248cee8a2f1b74291830505862f044208bc280130e5c05e828b077e0ba429385250a46002466d824f19ae145c32a86450f020e2c0ec867305791e06293852516125954339c25b261a0b0a322c397077e0f3c6734517872e0efc004851719b517ee21b86648a2f33cc35f8cef194633c21dfc31901420a3443d87e305d65122004c319072e028414687df0fd61f5417f8301001217ec13543058a4e149498743038fbe1fac19242bba1720a32133c325219a1f84146418d87a20a1c43d8c808107031c1f880bd0c6a16e429185ab05d2020c25f818d1956125cb6090c517b201442968c80831b02f417482c3017a) (ReplayFast.packedGroup 6 0x265e1d88c18911b0ec455a4479938a11e44468b2f0b0a265c36992b1109620840df891b123a17646b28b2116221a6c37c9050932f2ebc588499589e62d148948b52911b11e44e28aa1111a308c4ca8c4118721b4c285899698734ddc61c84f3132f1c845e649959846134e2e684d2911b22348a78c40911b265c4ca85cd2c2e1b4c28585ef108e472481d8d63170e560c446810f18564e9c61c4d638b9a585c369850b0bde213443388530f2a212c54f8821108e40ec8e4907f1b7630e42c285d90df611f417791850e161b3434f86dd0d1219fc615874700fe1c54a184bf3870e0ecc5f94aa19542358c6b88d75ac9a016a6b8cb931abb35746b5d57f16d103460688481042203d49ac4d6981b653a26b3d64d1611358e5508479138a58546b185d90e4e359c02d93750d36415c51b83130b821bd431e84b709c62f326b3c7692cea016a6b1c9b1135e06fc2e687271aca2ffc6b187052b2e1ae462b8e7f0da62ebc5844d658e4e0c1c4bc83a1054a3a826b1cc5f0df622e2550c4791542271263ac32906664c4a550c3892cbe06fc8a78727154a2a84183911b238e434c8ca89790b820a9416b82d51d422f0627080dc95432f9c41e884b104216144d98bb688f3271423c8b2f154246b45408b3b047e2bfca64807716b21b4cacb869f0446574a550caa5162111e64e2847918ea2a846b18bf31aca308c41e884b10420e044cb89950b0e1764aa885c31ace35bc5e04d678bb23104a4893129acb308c41e884720fe08fc5c396710362080c03b8c410da61c8498296129ac731d455083b318452a8663a91ad18ea11e44e2823f154235846b18683ab2e434c341961d0e4e336435c80dd1d41358e39385d90ed259d43a186dd17ce55145b44d61a24e212c88b8c11972606c403b86cf0da52a8663a823f08f2069c6b09127108e41fc550959707662de40d8820300ee1ae4369930518212a866b08769154234ea6b0cbff20962e4a6afc3b3183135761d98b78954359c45508ea49ab31b3c2ac905c9aab13cca8e46938d260a6c1614c7588f227148a78c751aaa31cc6204d55838e176439380f3041a38548cc93192c3a0e941d383131aaa0f6c1ec82d506d61c1c347913b0e8e18fc31886c89aab1c9c2ec911527d21bd263ad14f0b9a31d46a8cb9d188131d68a78c7518e634ee5d4904b183131d6b0e8727060e0a9c1c290d306c608f4152826f05ae3a8426e80dc98e717345cec6fb20b92a9634d8a3726ea0bcc14b88efa0f20afa23ccac308f22b3c476cb9d2afe2a9223cc9c5158623bc47685cd138e11e470e8c7288f3466423c941901ce17bcaff8ae498e7173463985ef13e2142c2798ad70da644a45724c73956a069c425882118ea31cc11e8d3b05e62a9269dc3dd1d2a0dbc1999361262531d663982ef0da531ce5d78aa498df03448f24c33895a0b1a23cc50b09e61b4c572823708f12e761d98ab4969b16649464adfa3824612550c18316f1271e8a78aec938b357c5508b9d138e08d456f8b4d18e6449c423903b138a30cc0e382371aba31d438d86fb0e9e1a7c4df8c6f18a3043c605d39929b12f661c493d4938f27146198b4d0762302c1c289c6954331cc6ae8c75138a30cc42c8b4c938b2d346ac8c730b0a2a843698d3b1096445c4e28bd9173a52048888adf035e1b3a5eccb4d138a354456f8389138d2a865a689c515422f646288d5115be0e245ec941718a1354663989c503624cf41538c0a97b327146a88aa1abae2e724e3d50f17b127165a689c51aaa31424e2cc732bea2d344e389c51ac2358c369823704722e7456f81b1267a2a846054d6398e657d46ae8c750df631cc2c2850b0bde2134433884b10420bbc9e4870b0d9a0de436e868929a6302a6b0cd5d18ea31cc1b795b29abf35645a64d5d969a453c6accd5918a1356e179955a9ab30ebc6ac4d519aa22d32648c091192135466398d5118ea21646accc331aab0ecc605957f17b135466398721169a20f4426870510ce1d9434f86b92c3e31ba6a7c4ef0706581c6a64717878e1c5a6a6c58b23611e1e02695a28ce71e1c3398a789a9713e4a074d3babea17b2249c4931cad201e2c388069a6f16c41d44d358b2207a4b224d338e4e0ea2696cd2d1f0a3dd41438df89a5b34b470982811c1134b614293009a570fb41f784d901b90c36186841c9a532f0c1d88b128e47175c39186e70e851e063c080210022175c9cf85450b1e4bd2676cced17e5349e99193129a4b005401381a52465348e10181b121e2416a690ce4704fa3742355c5230d55345e30d87011a2e00aa68ec31506d9345e18a86da99f72ee45dd8b05175a21645ae4cf3820611b2678c591190d33b65bc8c1910ae305a643c5d7190d15162eb854499d706fc99081fa99cf05cc1094ce583c6338e02281a299bb0ba4093811b1c59336e3c08ec326d9336635a8703221133567798f3504ee3b6a669c38322cd334603a93d2999f142c981903891331c140e3889906d5332e28586cc9953332c6548caf0e9232da654cca91997333c18d8ccb064e0cac76a95471e55333e78f9153063e0c8474c95471e75332e78f83291d2d33262e185b126fd32de65b8ed7065e3a6265bc32706523a42657ccaf06620cac76b4caf9e760c9c7704cad8bb246ca655c5c10b620ad4af64ca99952510484b801310f532a6028953b0c0a))) (q (ReplayFast.packedGroup 6 0x1b4c42c83c70e36140c2ef85d30442503463c88630df6539c90683a3111e1544073879708de5b0c8c249dfac2e06b24eec1ad229e27746ad8be693bb453c0b689c5035a585c4ee8c6b0da6030c63e8ba909fe277c1ec92c92bde214c0df81770f2a41ac03a9529025d277e0d6914f17ce0e24a3249dd8da6030c8a78c7d09fe0efc429879519d9271e073907f249d1536238854c932f080c1028b86835b06b48a78b590df62a044cb8b5686ef0ddc99849b38186249a0d6c9dd15d605b44e284ff035a271c2e985ef109620844ef8ab526c226ca4eec9dd035a59341e581d91c2927764ee81ad02da27148a789df1a76174c5ce49dfac3a0c1c1c290d3223646544ed8845054a09bc16a82d709c2037469e49dd93ba305c0c18ba70362453c63e93610a4a1bec3b68883234d27760d689d713aa3872025c04b1fa122260bb888893b716fc2e083a4848b16b42df8742835b09140d68ac3229e310437d899782da2714446c5cb20b909160b689c5035a09144468a8116420dec8a78b590df605b44e285cb279122368a7888d132e26562e58b9c848b06b49b0816d138a09149dc88472076453c38b8b5915fe1c6c946926b132a2d4a122c1ad26c205b44e282452772211c81d914f15da216438d928d24d62a5457289958d3e071cb698c50848b06b48a783cb224e211c81d824502da27144ca96d30da6140489388530f2a172c5ce86d302da2714a94807b27a526561c2816d138a0bcca87823d0b9626545ce8ba8932b449c42588210b9621640d895d513be039c82e8383109e3b1c9858c6b02ee1b74a5b834f06a60c2412c89db1cee03dc34f92c318f509165f381d910b21c6c37d874f16d2091423cc10f292506b661f8b5708f22f948a78c7d0df606b40b689c50da6140c575838505e60e0c177807b112e3f2c7e48e0308be31a20d6c2f9035a50aa2b7c6fb233d05b60b68487031e15bc61f4895837e35922b7caa517c905b60b68487031e2f921eec20b123105b60b68487031e2d5c1ee838b08f30ec460b43dd890e063c0b6950f07ba30e463e43dd84721b4c11a8ba70df64834a0683a31026039c0768c7920b231a4284807f209905b661c8479090e063c1c2816d05f20f740d6c23715d631f4a7b8ba682db11e41c294652a1e11e4243818f070a2bac3698c7d0df6525c5d3869b0bb2071c4eb8d25071e0f6c4ca8177112a05b43a385c30462039c0878c790d5213dca8e87a3035905b634d85d91a4a15bc39983490e920b1ca8f81a901b6480c0d28ea102da494a4cacc7d15d61beca4b8ba713ae1b4c44a899518f21aa427b9273137d265634d847d0a1a416486c82270216041406d9264912b2bac3698c690e7f0e0c44b4717a9ce2d6223cc479090e063c1d88b5688f3121c60b818f938a11e40c7873f16761c5c48d891d075a17645908d6f16211cfe8a787178e2e1cfc540889516b22cec8f186d3129f142caa748958e2e1cfc54087538712247448d93d48e7f1c5c5ac85870e7e1b4c2859039108e212c81d8a9f0e3626fc5a9847d021e416494f919716891cfe2c38b590e361cfc59d83c3129e1d4c44a90f313e226542f8494f8d3e1aa426e8b528e7f5b4c38bcb5915fe1c5c3e086d32c2e2cec41184f30e7d1f06a0688472562152c2a491a28e2f2bfc1e38a810f82503444a88470e2e40e44f88b530da644a45a2473f96a652cc588418f88f2271452d818f13ba0ebc584873f0e424a4434f81f323c6315c36982ef129d1cfe34d85d90376173462f871b15ae211c81d8769251a315c0879059046231242e1873f13e92b5e2e685e91822312456b86d29af30a6ca234d71a70e040c1174c958dba1fa2608c5cd26892b5e34d80d92966144c86c8c5708de51e24eec479031e0a3c4e28479031e0ebc1c789dd0bca1c842ec9693135e0ec46b78bfe87cb2e4c1f28c5693bb0ebc4eccb9310b2317a0c7d14f08f2296c0c781eb846a06ec1c4822f2cbe043c06e93d4831f271456b8ba90b0a20f4423884b10a62134410879510ce3044369850b20fe1b4c5f382f313b2277410289c52a52461434f8c950d9a19fc3358c7b01da4c140f5812d025615640da81b7014600bc38587750c46063a64ac69b18d633b405e8c95058d33b63699529236932563cf8c9498232b5c11c838917ce2e8e17c83dc95af1c6c42c8585107a211c425885320762a7c3ca8ad724d64a34369869f1746142c23e867f17322a86177807f2861276e4ef89db0055296e23c8a5b076233b43828aa1038e55441e485b1075e037438284d717fe35bc5844aa188f2296c55091271096445c11f83af182133b65509127108e40ec23c8a5b138a33b46b883af18be1c6c935928d0d3e315c26e91749ae30ebc5c94ceda24e211c83f8859013a317a550ca5b154211e252dc479138a453c52d91271096214c410879519da1b4c6b8899717ce142c1c2950f047a071c2ec869b26161b743a385c30462039c3699529266935c62e68b9d14b533b6893884720760ec42e6838f2da633b456b8be713be0e14b2f82f701b21a4c93b869b05860b1c14c825b04b24174710906f061238ca56bc71b10b249ac946869f09ba2e8a52dcaed0e36216454a93612da61b4c285883d108e212c81d8a9f24d64a3434f8ae508fa19fc0878ad7253e296c2214d6381ce21d261cc5d90d3653ea550c3af159d) (q (ReplayFast.packedGroup 6 0x3da259dc16d16751d8e2c887629a9b013cb4541d18b120742535d61d14d512ce6a684b29b5f15f476047b1ac3a1ec23bec5091d0115c62b8877c9b574d1caa1811b2d7d36a60158299057d369681a95dc831b06fc0c644418b121102637cc6f02b536862e783a69b3f1c141e44d9d832e49c26cdc19d037e35c40dd819d032e07943e1826d2aa50b062f187070581139e2738d5d255d365e4d78a3689cb11c42724bc187da0fbc5e047618e42175c5df910f22011ca639487609b2b410c8c94d91826e456c0ce81fa89cb139492b4d8b85da3f623b1c19d0ec53626948965f12f5361e5248d6b876228ea6b2c3af1491358629196b683af01ec1be81d69abf139c9bd8d5da56617ba604c4f31811356e26d80dc9aa30ec460d4d4d849e094416e48ed8d6e1ac42df904311d934ee06e915a8f9334f45f9429f8f920d32139c29f053a187c015870704e533b63778e5c99a3066c12c834a98fb039c0d7924a98f728e41d88a4698f314046684c6b8b5616e425f4c698b7a08c262dd64d1771315e1d78bf698a3584460d4c418d1e4aaa61fc50327a530e606c92cc98570ebc5db4c19875e2b1a60bc1bb18170d9c1b5830904da1f0a5f9c19b174d2f9e32482e097cb0ecc5bd4bb787662fda5d4c3af18852e9e12c83529733176487e47918a0615f403f83f327a61e4422247c98f920d2a5c3c215025d2de6106905496d3043c9344b598316222a5a9c72124ee06fc1c38705295a4a4402d897b0c0e35ba4d6d2770e421c14a5692910a6625ec47589ac927749dc39081bf070e1c14a5692910a661f6c1b588eb12752bb61c3823311312bae34c943295cb1ba48854ad7aafa57aa561c2cd074d2a562e891471b9e3da252dc0ff2732441a4efc705289915de1e4810f0aee08ba4eec7210ec90eae10683aa93b3129425785c493af0afc3c382c293ab006c0dc92f8935f0afcab382c2932f0ebc1d98b6e92f71ae406e90e2924f423c65c491d87622dea48dc3af07662aaa40dc3af17111c5e1d78ac48d070ebc54543e589ee1aa4b0c41ad8e2e06b40c783e50d061b4c06182f11036249c07383b3123646646b58b789237030c41e884910de0ebc178850310a61e5449380e7037e2e1c5f98231040246440bb899690370ebc61f8be52afe206a341d1e31aba478c34143e5835a1c5c0c7891b123a41d41f28be6923b246c5e390751881246e48e872d2372246c40d493b84da0b5caba418f8e2e06b40c789c513aa275c1d78c3f112a206e1d98c16826b11f433f86b10d6e567430f868f02691c5e0b68c5d031e206c62f8769035a1c5c0dd91e31276359c611493b98ba16149dc88472076121c27f85cd040a153438d8c5724d6043c34f8c0a8e2f05b462e818f18be16149dc884b1042212443784870df62e4c4ec8203184624ec3698241018646447228c750e2e038249dc9b1135e39048d38bfe91db34f43a3481b82da31740c785852772213443384ff0e4206b440d91e325221a7c9a0481b82da31740c781ad18ba1c8440d8c230b0a4ee44258821252246e434f86b917fe315c96191a690372e4c10185852772211c8e484ff0b9a4a4434f86b918ae4abc6668395216d1c5eabf8bfe8d070ebc5c343e5aafe357a0d6c3e5103623b41f281ad0d06449c369884b1042445c38b4683903643241f2816d103608fc03b8d5c835b0f9440d816d0d0606b4369824305e238545d394cb2d3a31f4ad68c7890370f9440d83af1585206e1f286830ba624ec40d83af1aa124ee1f28683123b1c8440d891b89fe2f32341c91b031e27140b686830ed259d45f2468392360f940c789c507661a0c60b41ada19206b248dc18f07ca206e1d78c3e876b071c1da80fd296e598c43a43e587ca05b45678c5d1036090c70a8d6090370f94864816d03da2e4a1f2c16d184605b45678c5d0b9a0f945ce8c5e87cb05b458483b117fe26c44d7872107ca071c6b785b10be50f96382816d159e31740c784870b1a2e4c11f81b1249601dc07386d32522536c34f83e48ee713a49bc475385b60e341b547178d9e1564a6141eb9a9a02043b9881a835b05b462e823f18b505b60f581ad02da1d4c57f416d83d606b40b6891b123a0e240df89dd162105b60f58b2f03d62d5c0b689c509fe172c2c285eb108e40ec8a7871692731c041b341eb835a07aca40897b16d206fc1c49481127624e44eec2f3152925ee0b68a5b13be06b40f589c50da64b2442588210a02030caf783892cbe06fc4ee914f15ca2bac82b937505e60a5c2d8831311de23ac56b897a95d72b5c5db4ae598320cccad74ad78b0a31d24eecad7290224ec49c89dc95af27141c581bf054e388c18382390da6030c28095ef02ee20bc0fd834f06960f6c39c86ef008e51148624ab58716505a52dc1ad0712296ca878be494b706b40f581bf071227544eb8a5b07b62f9454ad05726ea0a5c2d8831311d623be477905094b751945f249dd837e0e2485f91c71c46434c88d85bd0cb249dc78e9243054a326430f8d3d03360974b054221a7620afa0f5c1ad03d605b44e289df0da6030c0d6850304422e1c61f95ef259205dc4298795071206fc4cbc2ef025e01d403f906b185508860b689c513be1b4c28180c3132e06b41108ba7259221244298389037e21bc3ca919102ee0bbc097807500fe41ac5cc422193be27744cb816d138a) (ReplayFast.packedGroup 6 0x131623886a909d2177c3cb8825111e282c26248e98362350240dc1a31d8640223f3c27d1ed51eee38388e88f7305bc9e2477f85ea30141378d648ee7148c6d2454d8d521dca273c4e90a99134e0b5939e879f0a6c16243b386f249f21d7c17705262e6a084c3cb00b604241c081cb07960f3c11f83b30f7620f43dc884b222e55fc2739671075e06c48d489cf00ee1dfc0d681770bae134c2a2910107d6158c26b8d6f2d922922273c3af0fce1c8494886b901ba1ad434f83b30f761ee4656957f0b9a49dc1e78109070224ac5c18b851b2a139c0d6855724291f9e1d783b32afe1eec41e884b10420f3c084868317151eee1d9810903960f2c1e7823f2afe206c0d887e70e424a4435c86b501ba01dc1d78a47133230ecabe8e8f0f7630d23f3c10910360eccabf81cb07960f3c11f956b021206c41018381079601dc1d787e705d6291a40dc3b32afe0f3c40d43b38212072c1e583cf047e265c390870525221ae45d485cd076626741d78077235206b45e68bf11cfe28ba5e6c72125221ae406e86b520ae1cbcb0e90430be6448a4cecba90766265c39092910d720f3c4ce8b769753265c39092910d721a7c08481cb07960f3c11f858d07020ecc5bd8c1300ee06c451c82f109ee03b4522878f0f4604ac10a81d4936f41bca7a4997936e0ecc08489972ce230f462b4997936e0ecc41e884b10420f3c084858d07020f2c5be8e45132e4c4a4dbc3cf07662dec83a8c1a879f0f2c08481cb079e26dcaa8870507922ea41d985c3235a0ebc4ce8bf0936f0f3c5d4883d109620841e58109039646b4aa8858d070226dc61543cf879604240e595510b62071c1e787050792135c444c0dd1add0f3e1e58109039655442e18769079e46022f9c6ed221d08260e082090be51ee6084873b8dba1bc44bb81ac8d071beca6144d382120e042b281af111244021e7d14b0dba375c0d64109ad6a1cec1e786830fb60c2c1c381090e423624303893a821304241e58241079e1cec6058682879f1cec084868307960dfc02d876909a60e1c79e83cf0f72090256bccd90e4e0a5c8218ad689a7134c41e8bb790a620148eb4bad88fa143c9c48c6e8e770ebc39d83b318b6134c41e884b10422eb483a92b5176e1b743908bcd195a13fc5f7473b8e76316e1d98683037e134c1e58c5b1aaa35c461ec83d109620841e58c3d17bd35561e582f517bd316e1d98683037e04241e5824118b635546b8d5970e0a336435c84d701ba2f7c6b2c29726ea415c1899043135e448a6aac3cb0ed2583262dc3cb0e4e1a0c0df84d3107a212c41082fb26ea415cb0e8313187a565c299897b06de1a5c89186dd0e1930f61e58e81127927860ad8240932f1b7449ed18120ad1cee084899689a7134c83a873a89a7042449f893d0d06134c1c389e11c82206a4f0c37f0796287412082eb075e3c348bc8b888e771a0c1e5873b075e0ecc62d89e10e0a277402d86b901ba30f4523893b2c0130f638289dd0d72037435a81bf09ae46e414b937514724e7418982f500ee410c61e88ee93c30ecc1d7873b0d0627844f18a6f1886390460d4c5b87660ebc084868317562e248dc8b7a987b1c8494886b901ba1c140df84d70bca148c2c8876123aa065c0ce81e503c63644299836b04da453401591b7297a36240ad86e7088e1fe25f2c73928ce34f239dc1090d060f2c08982410e762f941d78c4318171c840df83872b912f96b00873b82120f2c08982410d061cec78e81bf070e0c1c8dc924306ce278c39394990f612b5e56b90508e77134c39383cb0766306c94882eb0d3e1ae48318a4509ee4762269cbe502130424269873a936f26dc8c0473b82121a0c3a58ba926320e1cb2f8b5323c606ec1e583af208a291c4cd8ec70e760bac073810f020630ec6fa922f18592ea662d960096a706541849222946b1b74656473b870e06ec0cd8195182e35c408187c30ae6078c1fa41098d060f2c5a9883d109241948f18ba9021207cc390873b1d8206b48e18e97146a26762798bcc82132ea48f18d65175220f4429879510962a7c0dd83cb18160e1cb2f805b075e26741758ec7021e042461e8d5503363972763c1bb070e597c93b88eb0462358e3b48f929aab26740dd84f5237e30bc64e906b00ea023c6b1812c981730ac5d4c3cb1ae92d4e3418d5507962ea4b00873b83761c1426b838703e60374605819b16a6016c947873b174d3b060dd870509ae07cc06e8d9b0b221d826bccd791a7939760ca87c297532ea46aac3cb1aaa597402d4d55ac9a2fa262dc3b318b5306697a82c69237191432f47178e42571a341d6b50d061bec38b85cd2b6d20b63548d548e2f0f2c48d8717047e20b454b491b8d061d2c1e5876904861c5cad88a968e2f0ebcb268ac48d0739741e5891b047e1a0c60c87211cba1c5c48d92910d3e1ae441e8847075e2a2c4f68a451581246e60c87051cba0f2c0e384d72aa2367c2d880dd1ade246a341c82d0d051c5e72e87169833306472ece5d2afe5874acb9603107a212c4108cd926ea0a5c35c8313273a03748218e8120a13a5e2858bcc9d031b7495a4e5daafe58aa722c3af16dd375e2e88dd69c3b515cb0e90429baf06141c08dd70ab24dba6b8c1bb1ae1374e5de8d949b9f11f416092889b8718049b24c318bb230c26dec6332d190eae39683aa90ab125c42a4db58ba2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x100686496d3021204b449c84011b3e2ff2200c12d2da604245f5812d12721c84948869f2da6042455685cd08022fec961905c88035b4c09689390e424a4434f8705038e04245569127109a219c4258a9f108e47242c3896d12e2176451a8c8d08021d4c1184c8d89e62fe4362842128fe1a24265843d08de039c1f884b7045e052c25f4a35835a25dc51a828e95bb13fc2798adc9833042448b4939ada604b486489390beb04242fa493998e624e22fac5f5180524e6b69812d02122ab41d88d671575245e1d88aba911314149a94475922e382a096c1c7127204b423a870509ae55446cf85b1111111d693b81c7127204b42e681090ed255445128cc91f261b7439d8acb11ce2b4c47586fb09fe3232212d0a31831108e2e692d307e613e44c98423084a05f424d86df0dc211d249cc109025a2c22185c30b12710efe1df93d72bcd255684889549d43597c7c1819903423a827c1d65f06a60d3c12c83091d43040c690498f81ba263c33f89909cef14049e9412da29e04b2379c6f321c5393e89389f39096445c6ac447ba24e2124832886f108e17342ed851f030a25dc6da80c120b6074c40891910dc202fc23d9326825b27cc09691271096445c6d7c5cd1ab127ce4f9812c9b3713a4b5c457d8b22407a1f6c57d2b1507161f681c498cb044c6324d5f82124e2a001c6270005104e376841295ff05b457f499d82622672678d1eb19e109ce1288272826b143409a4cdbab0e336a438c0ed10e123aeb2f88ea982f067c6cd458b870e305a0f5c58b03d534865e08e768bbb17746d7479185de1e424eac52913a9345e2e58d5e8c33186468b4cab9a42393a654c2b71955209e24b882695470c6465449f398e65b4c86249e98dba1bc485341d3a24e212c88b8a9f1042212483288470b0e176c28291411f06074a081c10f01ba040a44dc0e7021e20b44f9412d870a5b4c0e3812d07c251944f48aa91822211c55189f92c4504b644d8ea1025a071c1c287bb24ee597c47b904305e6304442688670a160bbc8c2869f216a039c82482311cee448c12c8be4a16b23dc2e689b32cca2b8c05e86932cce0b1a096c6fb0b0a0bcc608884d10ce212c410850b038e0e143dd965f24ee04b456ac231080b0bbc38590b50d9904b637d85851822214c3ca884b1042211c28585cd01ce043c79e80dd05de26ccb32812d0e162b7405e807f0dba1a4c9668ad5080a187a750caa91822211c0e389f9292608c42e18aa398222134433850b0212076417792c7232527e6073810f1545226e0e383850f76597cb699319113627e44f6871b21d60f6c41e8847207649ac946869f13e6043c11882e30b8617044f494d905363a82875c1c72da650ac11782e901ce043c4f986a909e620b48ec4aa39e7a2a8a871c1a106a54346af8812ea18b449c42585cd0706382c427921702ee431452f50a1915e13cc27f8a431482176434790a0a19b0f5c78a50c5852605b2860c4f309fe2ba4a598ae2a16b1b743449122a153142c2828a3ea14f25dc0b650a188fa143482c91bd23f9323e2c98c8e8a7b2134433853c8827104c2a2509b8af6173484d509989e615ec2109098a1374bec85b8559213310f429687e8887342642828c1c83a7147c0c28db5106e10e40e9509989e613fc610913d183d154e1e28552a11f0e141b35081a9ee2c024dcc921021226e25cbc24f0d912e565818109172d1ffe0848b328ea32e540848b008b3716c48c645538ffe154c83f903b0b3616643a85063821e2822826d30714a941161c187108757094c12883ab13111ca63948fdf01b937ee87f8a7a8f430fc46fd8c1e83db08640f6477d8fd228fa0e8c50900fa208454f911703a1073e3d081cf22661fa20e8c1d10ef93d6e7ad816c9fbf1ae4ac44e519fc63f7c2488e50991f0e1c0df819b011e07ea63fcc7f0012323a339c52b02120614339501f83c6591280dc207164d24de49b9081110d2e4ea56943918cd269e0ca94b0910f13dc4434913934e04244894aff9726042457f501582122bd2804ca3d021228027ecca17021227ea5c6cb8d02122be27c4ca4b0212281250dcc27183e40dc50d8c209f03080c5bf49b781ee26da679d38719e53da60738f3d89ee57ea79dc8650d99371e08f81251b8d38ae0918e2a9e5706b459d4f1f89fe293277fc1b10b0e492a763c35b2d11247e0cc829287df0fbc48f4c63977a1b6c821499998c626626adc04704c90fbe08489b48383070492c43ed87da0fbc6ad4c57808a315a761c45f22713b0622f91f6987b53c402a83452a8e30f274bc14326f9397639093809c8b10dc28e4df5808e5412548c5b12d51295e0238a5708be146c04b8a912691375e6ca87449b4b435c37892b69b2b16bc94946738ce62ab26c8c5b125b135ee2df90d89ae306ec1184d65848608b26abc64f0e5531962848c649aab18d48614d418bce59da698d23f046131be0238d7a98cf41bc1b44c5b809a015425f4c57a3fe024a61ed3ed133e0e3261ac437083130ae05080ca952301845484a5788be295a602c0651809302e22990a2980b010c0a38d569417142c5054ba98c760adc6984a918276025a52bc64922a9282e27f850514ad273e4e7878286e716041b949cfa17220e24cec0432a3511de23b8b3e9333505463384fb18e1265e27d8a6292574e2c59383c7167d209654894e7157d) (ReplayFast.packedGroup 6 0x35d4280812d03e604b42c58591020a100408485010cba28f4608884b109220741d58c21122a307444c90ff0f421fe244cc721131617ca2c5c501025a07cc08284010212140432e8a3d182221248328c2323862fac4c583ab025a042c08284010212308432e8a3d1822212c54f91bf183914062c581050802179c0848c270ed208343938899122e317c355846f0a023154b3a8b08922f1004084858b113204146138c11109241948e1931918052266200858b02120414613904d025914062eb84010b9a4b2428080c310922074910849e90d3062c969458b880204246b3812d080204140848917184647ac5f585cd0b164f0c425882110921614285891910d2307c06188990dba4b8a48cc50b27862134433874b206e4612434d1c510d1245e0828401021217349e1884920ca470c5f58869025a26244c5810a9133164468c87f902ee0fc493f48698b1604142008109183a17349e1884d10ce211c81d91c90a0e044c37d874b0ed21fa47b386dd18421d04122810f0d121b14584869f0d3653623e8c07f0889162e0828401025a478c804428f82fa3802085cc8f16a606ec2c581030f8615cc04483f4820b0ec443485cd0b0a04240968401051e19743e881ad020a17ac426886710962084085820514622fec8c2921f0d3e05dc8b691211a3121a6084812d08020a3c3e881ad0b26179c0dd85232406042c1c787c7080643fc29b90950762037443441058a162bb43e38763032e04123e8c65d051e042c10284010b9a176c084851f0fa2304428583b1108e2134433916b207645b4601871b137e20445fe810f08de5a9a3e8c65d0216100408483b114610f7621183ec851f100408581090b9a161432e92ad0bd6212c54f8821025a06ec1ee81ad0b22175c14795bf06de1f4444c81fb259615f244cc38f02120ec44b8886992da305a3e8c4010cca226451a428f8802042c084828e87bb042420085cd0b0a4ab42f5884d10ce212c54f884920ca470c5188bf900fe13f48c291bf08862fec34f891717f90a3e1d88bf8821704b41ee817723d606b44fc828f086e10040858585040a0424608850b243e210443492411612213436e80bd07e2219c96695650fa1042e09683dd032a066c0bb91eb035a27e414785850802173408488b3116204142f58849109a4194433935b15aa1b743b48a251231041645884f315da0414527810b20b10f76084812d08020a3c4fc8b53191e0e1c64e9233020a164c41e884d10ce214c3ca818d00ea06ec2f38ad50ed230645848c8d07ba04244d48ccf85de39da646d3810d3616ec3928741240634f429b83eb212a037260cc401021222cc1ee410589c6142c2798aed1a26293c015810520b11f463e8918495db142c78f43dd87ba00aa4fcc12d051e0e1c8b2428f93f205dc096819f035a17342c2810908022bb495685eb109241949ad86dd0cca0a3c3b48585255a17ac426886715a90a3e3a09023051e1a6c28e4aed8cca04b4119840115da28d63b48f5e93f317342c28109080228d495685eb109a219c4fc812d15ab06ec382916d070e0dac16d82310b621a7c93b87210d8a1a243a386ef1b1128d64fc8aed025927e609684010ed227e42e6858502124ab42f5884b153e20843b481090cca3b3481182150a3a39cc25887410dba1c2c37d8a55254a31324fcc233239524e638186ff20861c849c08cad0eba35e248bc41f2655218603f92f08fa31b3433588268ea7094c8bf422184420b1a339c53d0bd119768f1812c8beb19942c99660899356040964401825a08d40dd822f215a4e1c1c4965f0802533c0814401825a10041c48235270e597c26481ab002e2f62264c235037608bca408389270e1324035969b215e170c3e881f903ea164ca8f8317212e181430c865d008e0b3c9e84401825a06ec11a8389045e4e1cb2f8103046a06ec117942b03360e2496d96ac825b04b43908673080204243a982431c2a42bc1008c190b0e060c89383b1109628f44109117250a487c36e8c1f195a2c22096c9170ea6449c4259117104204b42008109048619cc0c187691d4a069c1d881c71c2a17d451e837b250a1bec44b86dd0bae218460e49178ce6100408487530486385448b4673825a1d4c0848401048638545f581c7127208bc856872125222ab4893884b12da25c4518867303a22fe42f988608ce70424518850b155a090c0d38bff146a19cc2688e9c92731d4c084812d18061d4c084812d155a449c4238401048628c48ba94931ed22ff23a9d14f0ea622dc49c85cd1c9e1d4a49cc753080204b42e68b9d1475226e03d82ef199d1d4e8a78753041a226c82b8aa891371d4c8cc820d1136415c41e89f9108d226e3a99199080220f444d88468ea7453c49c8ad5158e1d4c200883d109620842c281c713da237c46d85230bce17342858a9d191a31d49a1921f017a2afc17986931f062af42c79203236e573a7c1c6fb13ea0caca474c8d8402168c2d282312812043c5604ad58ea631140b6493987621d4e8a7812d157210044f58aab0b9a4f0c423884b109a40ec41088670df616140e3850b137e2acc21cc10f15a9100686489390e424a4434f8705038e1004b6981090ea6060c89383b1108e212442591c920ca208488b837b267a463c942855718461b7429185d70872439460e90ff0b1e47cc60f912b18411d4e20096d31831)) (q (ReplayFast.packedGroup 6 0x2a1a259c01b0a2d12760c2888b10b22aaa245d06d0bd9108e8358c9d011e1ec20e9c1772cd101e64259117109221bc423907f040606140d8924f2c9e416a006c16d188a05b403c81d3001a108c24581bf071240fc4258821109220742bd87bb093a210441986dd10ba1404259449d837e0e243dd914f147615ec266849d0a030bcc51044cd8df61c2a24ec8a7114a1c9c36e852d10ba126451984ff09661274344912320aa2882259c8a7114a02f45109043270512662ec9278891700340e9816d266e27aa211c105188a284a006c16d188a585c03c816d0846074c00684232a9a05b2006c00d10821b7442e857b106602f42e6961d229e2ae446b86fb0dfa2a6c9d5877f18fa23aa006d14f207e212c410857b16b21bec3858185229e2d6481f884711ae234c46a817d031258740068ab302021dfc54d4423ac2e05b40e98c45229e04142e68b7d07f72e7454443ab854e0fec11e41d380f2074c2e6816d0af640fc424906507560fee1c580c9060e388c88d90bf225e434c0df81a9053e0b5416b86591782225415294031a7a41421d5c105043708f415341d380f20e1488d965f21a60b5c55a884504de0a9416a8bc11a7905a617b83de8193094c126829e80f3453c03c409f8cca197c64f8c8f04b636a203cc16d00f2027c6228a2f266e585c555409f80f205b404f8a4901924cdc2668ac6819305b481f884b185e032455a8ac6819325dc0e98709242d027e0b68079013e1bec2bd903f1096208406481690e1605b481f82030af60e2ca0b81bf06161eec45588af109a219c42490650a3e173436e86df0dc2086c4198531017a0fc41d583fb0d1e365474743fb915222b418c85cd0bb60424520848b092e0edc3cb87f50d8a19bc35243ab915622bc27f90a114820bcc26e421b8dba323c81f8847115222b445588af02ee06240be8c9d06a60d3c0068309148600ac214949f0d62187c12d8a2282d30e2c0b6903f0df615ec4258a9f109241942e68ab5115e22ac51f877d215206fc3dd830b02d220cc29892d3017a0fc452081f38bb231020b4c6dd147e0e2c0bb852d06a611143cf807503ea199432e83db203103260b68079013e17340648169173a27b20b4c5cd173a10dc37d903f109a219c425882110924194423903b0af604142e681690e1607cc419853104362b042148511020244a426f88250d3e4eca10dc6a9251a1b1438c882683e740fc4249065103a211c082818902fa05a446c88dd207614b40068ac1293644a42d6846f0b7e1264412400d8dc21b7c37d903b0af6147c2ed86a924924a340778755043603c438c800d106e109c3bd416989e613fc5609129157d03260b680790df603244f681d3147d03260b68079013e1bec81f884705ee2124832903b239215ec2e683850192074c4fa85051ece237446c88df158204040b488330a6202f41f88b99124505a636e8d25207e212c54f8849103a211c81d857b020a05dc0c4852d069e10f4222830900ea2eb42118824819317345ce8abc813f01e40b681050b9a2e2c50a86fb013e2dbc371965113ea2a2c2668b80813f2ad437d81050b9a4174545407982da01e404f80c910b20ec4b0b8a3a8193027c08296170755027e04f885907622d647058ab8813f081428f81050b9a176c0f985010e36027c1d8903f108e40ec40889bf08de526c5bb409f8df604141d88a8903a62dca03cc16d0af6027c1c580c9207e2164424884b20ca208455a88c71186230446281bf24ee05a403c8593191e0bcc3dd88eb0d4e1e143d08a6504420fe412d92b70cbe187c954829b05864ed425983fb14d11e8664784dd017a034c419802b02ee32723c2c1bf28ba0c248918e3326291a9e46188c709e613fc5348a650d27176409a407990b240fc423907f24ee06fc46288c11186231c4258a9f071608142bd85cd14be141417988eb0cca01e453284dd1ad202f4069883321360e4c0d984ad0cba14b43f486f71c660dac184931a8cbb11147ee82871ff106ce7d3901d05ae3eea0b4c09f01922ad442c8a2c8193027c1c581050192505c50f40c9813e2ad408286fb113e228438d838b02da15ec0df8a1105e61eec1859043207e211c425903b104226fc9358a190d3e1c2c36e912317e65174051d0671a41027e08280a310b2027c11e83852a1e28b204fc0a302da032481f884b222e2124832886f108e41fc42c82050af6147c2e685db030a450c0d8924f20b636d44f48395072205a40d9803b013e0f9c1f888110916538c3c2876f139630e44af40c9870a34940b69277207e2124832885911ee23cc47a80c905f243042c58ae307f20fec574810100f22b6c92e851120a616b4476407990962a7c424881d1bfa4b4c1f680790847085421143fba07e21248328847239241fc102857b0a3e1734892871f0e3a458c1ca80ef01e24bec85b81b522561a9c147921d07f614c22c5c0d909b90fe61fc86e10a5d137693b869b0d2635a416382c304b60a6430f906f0f75032642c8aa8814705b408280a3266e2a62051c1050b9a028c5ce89e6814708142e6871b0bb605b428f903f108e2044237884b153e2124832886f2076041426e89771b6a416c314803b0916028c0648785213e1bec0e983fc89bb1c6c4df926b15261a7ca4d84dd02022a3c412929f1e8d140608283ab8762284a0f9c105025b0ec45be41058802) (q (ReplayFast.packedGroup 6 0x1c9c0e98079109241948e180bf15360e240df89472d6220cc0bb9271084600340e9816d0af617342f6884910de04a410180c120ca470c4258a9f103a02fc4a1894517662ec406183dc83e7074c006816d0af617342f6884910de04a410180c100f241948e1884b153e20748a780bf0a3e07cc42c8ab912fe260c60783890186133c90f83dd182a05dc3508c0683e700340b6857b0b9a17b4424886f018241948e188530f2a212c54f881d12ce258c5558bef071206fc061921f07ba05dc5f6851720d5074e0e98aa502da15ec2e685ed109241948e1914f017e2eec006816d0af617342f6884720fe47240948dbb03a6587403c884920ca470c05f8a9b03e62ed4146c50d1a260a320f9c1d30b9a05b42bd800d017e17b44249065238604a403c872715360e240df87bb2c3a251c5d889f50dba217424c41d382da15ec2e6800d0bda212483291c3229e04a405f81d30716127410181f307120eaa1c5c69b0af617342f6884920ca0e2c42043ab930226142bd85ed10a61e544258a9f1042211c83f83ab182a0a342d18c06875705dc0df93050ab24264603906b00ea0bbc44341f383a61a6c0b6857b001a17342f6812900f2212483291c310962a7c4108847239241fc05f88590df636ec4b2896915562fc41468bed03e61fa41c5c8330a621b7405e83f11b2a32b2146c1bf0d6107ce2d18bec83a705b42bd85cd0bda212483291c3229e02fc0828cfa825305b42bd85cd001a17b4424906523862134433884b1042453c05f810516fa142c37d81290e4e06cc5ae4129817e05b42bd85cd001a17b44249065238604148a78b7d0df6142c429879510962a7c423903b0a3e176c5b782050e3626fc408926b16ee11bc338869f08f62a240df838903e610a433f84e116ea039c061921f03a604a20f9caa116e502fe05f85cd020a05b42bd800d022617b44249065075506ce2029054817f0f841c58319001a05b42bd85cd021217b4424886f20ca032426682030182137442088330a62487c36e80bd017e0fc431485a5076e1fd43f9909f21720ff42838113051a10dc05e838b24ee06fc3dd81f305e64b344c8851d11d619940d941f3817a4f844a481f28b4b17340b6857b071617b44249065019221641c5914f24ee06fc3dd85a505e64b344e688eb094f0b1c161825b094d16964b08bdd0d1e365424c44dda29e169426e84cd07c219745e244dd801a05b426685a507c20e2c35282f30af617342f681770a16212483280c9109a219c429879510962a7c41082ef230a168c337869f090e263c26e46a587c206fc1c587bb001a05b42bd85cd0bda2134433884b10421bec0bb838b0af60bbc665870b0d121b74296874106a642443958f4b07b63f722d1c57b0a0e168a2d2c4cd10b20f8432e85a48d4310a4101850b0b9a17b4426886710a61e5442485db05de39dc4d98075257a41ac23781af0f2e0e5445a465d85e6453c006816d07161974337c1bf0f76142c2e6857b0bda212483280c9109a219c4258821230a19bc34f85591c66492c18480e717820b8c690829b0f9119762e6850b02ee15ec2f6884920ca0324426886710a61e544258a9f10420bbc8c285a309ba1a7c06e867f138116968a7800d0a1605dc0b6857b0b9a17b4426886710a61e544258a9f10420e2c08281bf05de168c2d28bd717ba31e483545a582ee044c17791850d3e168c5eb867f20d62f8c3fd45a390c24a9228bc075199d133628b84cd07c20e2ca324517899a17340b6857b07c20e2c00685ed10924194064881d108e40ec18c810502121d9c28b88410a621b741f383f10c521a844948b8b0a161b7c32e8b830186487c2d185a5076e127c93587f50d161a9232ec767171624b41c58bf30bda211c81d865d195a4b340ca871501a600ac935928d0d3e51845c246a18b9a2124832857b0a6218a41f883e70dba21bc423903b0a3e04142ed8205042e487c05e80bf259a2e8449a86df0e3626fc40886a124d5145e3b384cd0b9a05b42bd83e1071600342f6884920ca03244258821020a05dc28b8b8b0df61974179838b0d4d1976179850b125a1972358c5930d25145e10281770ece13340b685cd001a0f8408285170d622e840b6857b0b9a00342f688530f2a0e2c08281bf05de1e4473b966917351ac62e6810502da00340bb82050a2e0bcc1c586fb0af617342f6884b10421a9e0df87bb0cdf05dc177870b0dba14b41a9872b256e3f7228bc7670af60e2c2f6884920ca032428b894105e6142c32ec5ed10a61e541c5865c8a2f0bcc2bd85ed108e0e2c28f85db0e362044237857b0bda211c81d926b0d3e142c42490650192214c3ca884b153e145c32ec2ef09b9145e06e867f154224ca26ed277037e23ac26e8d69017a034cae1812f01ce01d495f8ceb07ea486a266d14f001a05b408284cd001a05b41f0838b020a05dc28b44cd96be142c2bd85cd0bda214c3ca884b153e212443788472076147c08285db040a085c5b694430e3626fc408926b16ce11bc34f867f0999145e5af850b0af617342f688530f2a212c54f88472076147c08285db040a2db438d89bf102249ac0df8b6708de1a7c266906b0cfe01d46678b64899b2a845b143e1801a13340828113047a0f82266c00d02da15ec2e685ed1096445c6d78385001a0414089823d2a1e1d9c2e684cd0a034bfc55444cd820a) (ReplayFast.packedGroup 6 0x23ec3a78afd0d3e201c3aa84050e16517436e8bf3014504ae37d81d50a1640fc426886710a61e544258a9f1042211c81d8585037e1eecb2f82f3121222943aa9277094e02f41779185080a04ac34f945d01ce0b8a452c6fb100d1e162e487730a1640fc426886710a61e5442588210b0a06fc4928681164a49dc33791850d3e23ac93b8925037e1eecb2f84a7017a1e14095812f01ce01fc6908c8f16911dce4fd8a0110ae283a268c1d5099208f40df82f320ae16c4b528c9b0e4e5194452859109a21dcc9c188eb0e720fac81944d1852e55fc17984d0914b415c2d881d5037e5a949ba82972afe0bcc55288ef11d6005cb2593c084e706fcb52830721a63c746768cd104e522864458890913f1bec81c88999096222e41087f490c340c41578352906f1b743788f5a8f931f24537482b95de1004542482593ce27dc20089e490234e8c82b480786f21a823fdcc7b14191fd62c690448d631bec2c286b126a5133e8c28379099d1f9e1bc93c88f93287c2008a0e8f8358cc754412983aa0d4c094825b24091eae332809b00f6545c70847a19f4237fc1428f6a8f270d4c0b7834c8f231e442ba843110e91e4641584e10b8234c2086c1991a42041c086919a8efb02f4253477b84ee37e23b2ce0307b6384a379cea102d90b8e0ea81bf0f762424185965f05e60b8c14d861f04b60b941368d212bca323c3798b2b165213f40b64755962e539c57947198a160bbc6498ccb025e1a2496e47099f2e401c1428e268adf0bbc53744cdaaae2e5a264c1d52a1d061e0c3880687c7172c92f43bb92f61d920eac3e32da613248a7870907760e240ea83850647354448e83b12a7107561b78c4317122b1437d81b10b1a1c444408323070a07540c18bf489930f8c384914f0712003426483bb06de0e14266812d8ade2abc096456f8b0a175c42c94cd1096208438686dd0ade05dcab791010a8a163c86b86651d5a301a2b7c8591c1615ba384c3e307760dbc8a783890e122cc45ad8a830b1a552cb698b008e130f8cb69914f07120e14384836f07760f8c37e86df0b1a1c5637d87112a9621dc440903b21e626fc9dc8afd29662bea36fca710dbe29d2384c36f164a2c0c54295bb02da175c8728b490b1e167c44095af0dba4e843fc90d7269a0f647fa459f8b0a43cc19193b90b3e4efc5a846fd966629dc2c686fb0e2221dc440903b21e64ee459594b3165a2d34b5d46df8b0a5642358c5992a691a9e390914a8cff172c73a43e3870a0f8a2b7c3b115710f8e17983e2899b2abc2b7441da7b63fc21f1c38907c6453c1dd867f020a0dbc35183b1099a306c55b82ef0df601ec2c68711083a473443f866518261e4c8e28c3f18191a8e2b78ac5148e2fd437d807b0b1a060c3d587108cff0e241f1914f07760dbc35186a7155e247426683b10cfe2ada353cd510b9a20f442591171ad60ec46ac8ab88d4715bc37d8aaf158a2e248cf8a468adf2fdc6218517916e2b1a266c3b114710f8e8a783890a2e13340e3836f07c628345418b5b00f616341778feb1b0238248e693cd0cca11841608b5487c70f8c0e3914f06de15bc35186a58df61a82351ca850cde01ec2858e091fd63b047f1456f93ca283c5ce86710b9608c46648a06899b0f640e3822f06de13345068a8316b61634177856e899b071c117836f099a1bec33886a18b0a46ac95846718df61614073871120c620b443b456fa39a043c5aa45178a2e0e248a7823d0ade2c045068a830cfe2d6a2b7c4cd0ade1f04538867100f6378c285809b1e26117c20e456f93ca53dc4fd44cd941e2a1433784cc8a2f0e248a783bb14ee2cc4500807b0ade071c28b83d9045e039c44d467fa53a06c4a7f467185de27ea2b7ca7714022ccc2b78af48cdf0bbc507451785de142c7f18e092a82107226ec9f320711336285807b083a3c4caa08de287770e141dd84cd05f2415c64d829726ea2ebc2de89af29ba0d5c1aa873905ba0f8c09b813f09ba040486b84671332408a23dd0871d5d0fde23d8eda87771c9c26682f9071e0dbcb0e9057052e4dd42d8820f144a448c1ec838507120d54a6e82dd2916040407c80dd29761ec463693af00a2011c0b683cb19560eec006851707ed0eee1dd87f3217220e4783465d81aa068ca8843f787ee2ada2f6c053084913361c284cc8b470d0cb1944cd85e60a5c9ba835529ba0e2414b82dd20ae16c410793752c9a08f41f184cd0b46169639c89ae8b4716c4891939f0b1e447c9d7952289a31a6c6cb44cdac9a08f414b816d154a069c47784d10e72522c7a786a3099a145e0c28e9e899b3c547ae82ef0dc627fa24ec4cd093a3df43f344dd85b6537a267d19d0e21133624e8df904ea37fa24ece091efa3dd224cc4ab18650116022881a88f73c541418dec884713cc2858a08883b10741ec83d51fd510768668f5e87c3163c1eed3a1083a4e7a1d5d4eb1d490e2e9d78c6c83e7587452841d38b0e06c48fd9392839f161c0d89119272506ce0e8884a82530e141a740bf8a0a43942c281ce801b07cc39381d3001a05b42bd85cd0bda212443781290406030403c90652386212c54f881d229e02fc0d98ab9130a25fc4c18c0f071206fc061921f07ba05dc5dd8c0724e229ac83541b383e61c9c006850b02da15ec2e685ed109a219c42588210df606cc006816d0af617342f6812903e6)))) (q (q (ReplayFast.packedGroup 6 0xc2412d92b70a5a34848618ff887170fa402582f903aa59ac1b38169071629d457994f7162d0e2e8a78b2486cf55fc0b4914f06ce0034025883d10962084423961d0b9a0fa41c586fb20ba2ebc46b8ab10efe13fc07381012bf62aca1c5c5d70e4e2ae4427930b180e1b741f04367aafe0d9c37d83e902d229d41c5888b0f790e2e025961d053a0fa40b48af3120629d40d89057244e1dfa1b3d14f02d255fc592429d80960754b36416982d21bec45c83668423084414e8d3282d30d9c1f48169229e0ec428b4169809607540b48367001a0fa4107c31900960be40ea8baf20ae0a5c10785a50e4e175c18c90510f8219741c5881a86cf13342c2836700960be40ea966b07d215bc1bd85990e2a2bd22ccc74b009653dc37e456f80960be40ea966b06321b7c53b44cdac3a012c17c81d506ce1becb3583e9063213342b7837b24222be40d88baf0cfe2d022b7c8cf14f61414a078847239240ec7b38a7f02021dfa268c5d70e4e0f72266c7270b0a0d9c37d83e90632012c17c81d506f21c4443b8881207643cc266816d0bae163c3f385f10b32138c1ef83dd24d61ce434f86bd1f9913361b386fb29a90d9e1f4804b05f207548a7966b150a2c0cadd837b02da175c8728b490b1e167c44095bb02da0c6498587f50dba1bdc9cf93a103860d9a264c24d09991256832886f20b659046da44398102110a202c1011a750fa602581d504722e8a18dc51128e50bce28286c483a33194505899714b904be75c832706520c6c753412b8bae4a9a094c5bb0b6a4d745de40a7940e0414531409f95060fa4562404b813e07540e387bb099208d440882f3025604bc8a7804b02520744177927703aa071c3dd82f32cbe0e0c0538fcb28ea327c25341d1a4ee16340ea81c70f76132411a881105e604bcb2f914f1886266c37d88eb00f60e0c1778897094e1d948e68c2d2c6e4df48e28c3a8253545c3d58129080a0ec4a8c81d10bae163c48d8fca880b1eaca8b8b23039a01ec177865f0a6e1cac3b291b718ae3aa2094d5170d462cc2025c1d5038e1eeca3282f32cbe08d44788a83158a0bbc1f4927711d6129c2028be50252012c3c9912303424b3a202c2af0e563eb41c98fd480972f94094804b0699029e7e38fcb0722199432f80a71f8246dc02543e987622ada19acbbd274907460b681a71d6904be0ea965f038e132411a914f13ee29bc45f8a0d0df60bcc40887bb0ff6291c93b82050e3623ac25380bd0fea0bcc0ea887710f240ec437906524d6416c41b869f0de504ae04f812b099208d44088335113e07540e387bb05e61004b2f914f124a142c81c88530f2a074493b88eb094e02f403d866f025d07468a784012072212c0e387bb164a56ec0b685d703a22d242c78404866b161420081c7229e20ac53b86fb0523142c95888471096213481d882110ce26fc21c8a7e8257027c0ea81c7099208d440884010432453c41287c9113a04ac93b88eb0df610041c1867122ae08c40b686f1224504ae37d8401038e1eec4ff837b2b7648440b68a05236e1bec9088a051402197c5ce894d0b960e4450391051fd9028e34f80a282532f941a940a78a6e1cac1a9409f8256132411e833523d605b42e892770632134438c856f037e07543dd965f05e61c2c10280a7025224fc47584a705de02f404f8fd507220e4c7e28fad06120a6c14c82af1a7a2184364826d2bc904a638d82050ba2147c37d85df0f765034a7391a3078e0e8c3d7888f036a06dc07480c10fe21e5ca9f83e9092a1f141e3857f05de2f4c7ea86e10e56095c7b740a7899208f4268812b0e3215bc19a91eb02da1744385871b040a15fc28f92770df6177c0df81d50f76597c1798a1d117622f445f940d29ce468c1e383a311d6129c3d7888f036a06dc05e8bd3042e1e5c36e81770312029c1a981290ede1cac15786690fbe0a447d9470ba4ee0c640df81d50f76597c17983cb1712291c4cd82ef040623ac25380bd013e3f941db87f3217219ec3a743358256132411e84d10e321fec2b786fb037e07543dd965f05e61d54102891d0762503495091a3078e546443b87af1826152c3858fd50cca327c32f872b086e0a347eb86331ede30347e9833523211d565fa83b3039a05b42eb8591123515be8a78c431756081c8a78d5103aa597c4f181bf24ee23ac17987bb094e02f418c959f0ba229bc2b7809f1faa0e4c3a7cfad05360abc69e81291926078c703409f837e199429b865f0e56164c3c98353013e05dc0f1826d085a085ca5587990f6a039c27195a48e3306fc0ea87bb05e6453c00685d70b22246c3a7883d109a219c42987950bae47ac17187190df617343f38a1310b228ba3a7c83d109a219c42987950bae47ac17187191b0d0b8e2c890d7275a5414819412b89a2075417984c9047a453c0958b0116622d6c906854b05c6564459142e3941a0f1c9688b550bc61bec1d180e7241a152c49081bf24ee23ac1778bd31faa35cc36e86650bea2fcc82c822082570754179914f025605b48f582e30e9e1bec2c292b1108e40ec40387548e9f16448f585d7037e1eec5928405923619bc1bc8fca85c716144fd8a01141e56444ff412b85e607540df914f0b9240fc423903b0ee61e141718909114a04ac3aa927711d50b8e37d850b207e2134433884b1042211c81d85c90b0a597c42b871b137e) (q (ReplayFast.packedGroup 6 0x427413084130796329c0ec9476808b01141c2830706960d340bb86dd0de221040b64045809607541c48169009607541c481992cde038c1b78727079601141ea81d90bae1cbca2b87430c6e1b7412e8b1515e229cc47f86fb21d20cb403a849c808b3b8c1d5831d008a3cb41aa8efa81c707541c4804b01c605a60b485cd1609038e0ea83d907120664b37804b01c60034191816c81c70dbc39385d703fe097458a8af114e61bec07190e527c605dc58587c7161907fe36e83dd0b1e1994ade41d584360754006816d034e172413681ff14e909b681f884b10421be4754425d898e20f20eac5d704360664b37804b04ba2c545828af114e6075437d81b1039a43942e58b0b21da2c3212ec19905ee086c393804b0b9a20f40ea816910962084ad786dd09a23aa42c780450cca08f66498e108437505c0ccd14f03320e1499490d322360b5416b8bc104361c9c1869277070a0c1c0d4961d217e446c8698e2323d606fc0b686590af6172481f884920ca0a7c92182a51932097430f41cd8df61f9a0ccc04b033227f458288a5162906660e6804b020a20f44258821001a175c393823d0b9a5a3c0ea816904da56bc36e911507ba0f5c2c78198865b58741aa826f1c320e82136ced7196e32bc0228de704f23cd4775864f0a6d07360068105021b07341c481bf0bae027c0258cf10e4e5a94b2f8d9d0b221eec48d826d07b6515c3a1810d065a07eca37853b0d1e4aa2196c59103c6022429f83eb0f6109b69748cd500ca0b3c1688bc10f6107361c4804b037e175c04f8cf10e4e36742c887bb12361b240e6826d0f61027e2c8809e839b251c0e688a280b30e1402583cb156a0162191d5bb14e50be602583cb1c2a52040ec429d841e2554a8f420fa12226f20ffcb9d164907561bc95248333199404d83f682d32a6c5ce8bba821b16441c4804b0cca321c7cb90070e1209dc1408fa91fd65164a708ecd21160b24196939d19f5028e2c3858314f5027e0ce959880970fa402582f903aa59ac8a781ff013e05a408684c9041e49dc14e81ad0146080c191819911e22b142c5940d241a2b8497b87af035e174c0bb88eb0f761df410b41998df61fd4a63887681471bec54b8b89127e1fd4102871b0b1621dc5cf92f72076174c27381a1033249ac0518ba486471bec1e38ac5133616341c181b10fea162c44090f725ed0a762ef851f0ba20c8c101829d19a623c4562858b0e364984a06920d15c2131444788130aae528c57383ed08de526c56c43238df6177c54b8b89127e1fd4102871b0b1621e424a8b9e853b1bec1e388e91589083e2648c4313c62bbc5d582050b1616341c185e118ee174c10781ad25ee05dc0d0819921de4d447988405072a1ecc432876d1a42085c441869f0fea153c2d38489091a1b12107c5d30bc206c41c182050a3e451c54a8cd31a461e8c1ca933883ff55fc04fc3e900960be40ea966b229e05a4086832303fe027c6288b8917ea060c1bd81b10df64ea43b688830fe907fe1f4804b05f20754b35914f02d20434b0e81ff12fa306c55b8b7b0df61fd43bf89c710ed07fe1f481ff00960be40ea820f07bd07fe02582f903aa0fa4b35914f02d204340b681ff18362adc5bd86fb11d107fe0b481c9a3861b8cafe4169821a05a4598804b05f207548a7966b16b62c0437d83e9292e2a0a0b4d57f07d205a4086804b05f207545988a83229e2d6cb35908082d30434591829d1602453c5ad804b05f207541f48a830df606c41ef926d02da43e45a3858f09a20a5c2d2412d8ece1a9a086c1d500960be41b3914f2cd607fc00683e902d204b41c5883d108e40ec0e48c730de21d4c54588d10e36162c4df926b25ee2a4c34f81a1021907260ff804b05f2075441e884910de0e2c0b48367229e59ac00683e9025a173442c8b9d03aa0034378875324ee012c17c88df0b160f8497b85650392070c0d087f9233652ec8ad842508120a646e9826f05b90e2e0ea804b05f205a41b3914f2cd607fc00683e9025a0ebc1c581ff00960be40ea966b229e0fa441e884910de211c83f816906ce0034096914325f623dc0d783e183aa0034378875324ee012c17c858b11d61eec97b9605094d0e2e0ff804b05f20754b35914f07d205a41b3800d025a0e2c1d7ca990b9a382c42783ae871707fc02582f903aa59ac8a783e902d20d9c006812d07160f8402582f903aa00341fd8474899b05dc70543fb8de21d4c2eb80d90d363a0c2c543e1840620f44268867109221bc42386f10ea649dc2e688f72182162c97b8ae302ee06840cc942d22b634841ca80bd0d3e333457486c50d6e1a24253438b83fe012c17c81d52cd6453c1f4816906ce00340968ac70b9a382c4278177052630ba096c12d0b9a0fec2e68859173a2aaa096cbf715720e0c09641ff87160f8437d83e900960be40ea966b06ce07fc57a8a71114249820ffc38b07c20fa4025858506ce07fc53b94e7281a224c4238829277229f4a598a7f09e61aa45e9859724c61b74a3f8dfb02d90e2e1f086fb07160fa402582f903aa59ac1b3965f099a23ec538858b111a2bea266d65f078e242453b858b132a2caa1f0c38b07d2012c17c81d52cd6453c1b3965f150a2c0c4928b330362081c2c58b510b965344423884b20fe208488b821d01ce4c2c1c1884f0dba4ea45a4817705262e9c1a7835302da) (ReplayFast.packedGroup 6 0x3948f585d705c6011468c874703d254dc64f8c6306aa4f9a0b4c5d72aed052607285d7071201142c881e51a322efc37380a7066903962eb81bf01ca1d1409e83890ed104f630d8609264903960df84d70712175c8f582e30e0a03940f481e50ed2093c77d40e58bae094c8f582e30712346439c8ebd01c725b4084890081a30d641d040a7a21a1da2022c015037e16442eb8523008a029c90185e50b6a16dc07180d101ca0e9c156876928ad03966ce86110c1e09bc072864905f652dc8ad95f900550396215826f0a4616440df92030b6e16d43838ac30cb5038e06885230b2206fc05392030b6a175ca1f874301c6148c2c881bf014e480ca1f8437008a18348f585d70a560394a9d853b1b620b8c69c934b008218b43e783fe81cb148c2c881bf240617942f387c719ee0b8c3f28d3905720cbc6638215163a2bcc5928b23162e2c6427f882281c7148c2c881bf014e038c90140a78c1a47ac05380d1027a05a40a48317096603920a4c149002a06fc2c885231b3a1c9c383860f03e610cc64d857882d30524383860f002a06fc2c885230bce15e421981690e4e36740f94169802a05240df85230b221c1c2f385790866029c04b86530cb24d7409e80d123d6175c17182c10c22183c306953b21ce1a6c3b0851b0ed238940b4902c8293034405382fb008904f60df897881cb09048f740d1871206fc3dd40a7808a0bdc308860f0b22034405387610ed1029e2c88707037e148c33280a71b8215e2053c0150bae1644068853f037e1c1c02290e70292029c34d826f0a46346439b86110c1e15b4329843304be1dac072813d02720b9a09ed1d3027a0b9a053c7452d9a029c6bd4149829205147a640d1a3d6175c17181bf0e0e18342c88523033203443a285b50e4e196410740d18bae06640cb91eb05c606fc308860f0e0e183400a81d504de456c107872701a21ec48b095e8841f19940df953b06d25a1c0ffcfa91f2e09e471341d5808a0bd43f241998c1e183430081bf03321cd40ea41998c1e183430081bf0bae066439981d5a64a1da20ccd25b0e8d05a635e9022814f054c0aa91d280b756148174045837e1644291804519e2016c13780a726ba1b22053c26f1a3d016e137804519e216442eb805b014e322c6a481e908b614fa053ccf10cca352202dc389008a33c438381bf0b2247ac2eb852324064d742bc841f014e1b7402d93f100ea07a429f83f117be2c2cad788170881029e6788d1903d24fc2022c0450096175c05385b51b45029e00a85230b2206fc90187070af210cc32c935d008a184430785d7014e0b1c15f80ad0056065c87380d9012e4fc2053d1eb0bae0b8a04fcfe11fca1af47f340579f4e1b04361902a808b47ac2eb82e30d36012c00a81bf0b22175c29180450566015c819809f241d015e022869b0e0e18443078015037e16442eb85230e721cdc02b9035240615e48738433032e52ec81840579a72360c02b80a70c9e09d46a940a78ada1c1c8fc4057a86e3702022c69b002a175c15e80a70e6e011402b82d7286e352202bc5d7002a1a6c15e80a70e6e011439c85910a4606fc16080570a3214540488cb0814f1a6c02581bf0b22175c2918d19206617b404fd2030b6a4d9a02bc0150bae1ce439b80451b0637143608db8808b164429181bf0582173c38386110c1e480c2bc85c521ce10cc05b918a802b148c2c881bf002a005c2eb9397275a06742098d190dce029c0b4809f00ae557484594cf0ec601149f882a102aa147204fc6590c3e410c1e74045837e1d8c2eb8057299e011411981d0808b148c2c881bf0022005400b87630bae4e5c9d6819d082634643738169008a029c04f838900ae004c0cc85d70a4626643b482c1066906662eb85230e4217144cc821325fa565a022c0450c3e410c34282c482d306742eb81bf013e34641c48017002a05a439985f30ed105a60ce8d190bae06fc2c8809f07124eb400991eb02d2425c75e8bde82d3175c0df809f0712015c3b185f91612016c5898b0d162a2c2c2e5813589f2596a053c5d7037e027c1c4819d1a32175c02b87630bc6038c39c80a681c716d42f285d723b9029e28a89991b71011630582c1090900360068389070a0dbc022804b229e029c08285cd19f606649c29652814f00341c4914f008a012c58a8b0714e653dc57896d30096453c58a800d0df60dbc35089fc801b00348a780a70432038c11b82350f9220ac81c884b1042445c36785590fe9038e00681c7045e039c0068401229e029c492965f04325b4c3e4889b17b22a12053c6fb0b0a0034b2f81c708020114b6980e302d2029c21188990be1029eb698585038e100408782310b62075481f93b9207227c40b680a7113a28142c7813483ab1bec44c41698df616142008a7705222792071d65f2b06043c06e8bd8801b012c0068af1008a2c1c8a78b1510ae1724588858529ee29cc8f5959119f50036071800d0bae17348a78045009620f40cc816910920ec48328cfb106e0a742668352833314045434169953a2e745e240e3a29e00348f58045009633ec02585cd229e01141d881cd178901168a7961d0332012c02280e3070a2ad471190d3223644bc93b820f05ae0b544228bc10ef1038e022819900965a449e79489213a4f1c260804d20a24e7417b80e307b2055c16c861481c70664022804b2802))) (q (ReplayFast.packedGroup 6 0x201448683c52b6906ce0d9804b809600520d9c9b90342005c0148025003e041449294a10b9204142c2890d207e21f442589091042016498c890283431c84ae380dc833304244dc8105126215fc09681ed00f2043209ec2f5002904b64738109119d043644e81091165042e161801481c357d42f740c1858a005205cc1b326c5016637d915e802b042c0848b09229e03045f486fb00b22ee40858015076602e200ac10b02122c2406080591772038400a8aa7071233c40228379195e14dc79a4015818201645dc810b17d21bec00a858d030606c41bd90b10a49038608580c100b22ee400a810d154e060c0d8852507320382086c0c102160424584823900b22ee4694801504320432070c5d7018201645dc810b1a521c9c5f486fb002a072c0c1837b22f61b741ee9141179500560608059021604245848bb916d6071c69482f9002a4442060c10b021204f200ac10b02122c2411b801480b3083c085810916120034060805916d6071ca05812d045d01660858109161200340608aa700b22f0ca7b81d881830684085805902122c240068bc3033208d411c8b6b03b207cc08581091612003451594290df64a845f080e9281a1ebc409920d036e06d42ab85510a96539c447871b078e17840df820512b2255c4ad895d0ba21e5c10d8bd50b261a4c0708bdb018611cc0608e48843714244d1419982160424584800d041e06fc1178b6b179e02e40d08059178607640848b09070a17842e8851f040a255c4ad83c70e36539c906940d28523c0c44781b5036e1ebc0528797033211bc33a8be1018228ac92e95d081830304b23420f81ce068402c810b02122c240068bc3070a083c5b5942903b1083e0858109161200345e1895912ba5b4c5ec8aa7025a0e0ca6041a182160424584800d12b225741c281a12da62f640968a6d292504b608581090259068602c828b02160424584800d178608141c28b6b0342083c5f0821b17d20f1c38d9261111e1fc41cd82fd06c5086e8448705267e4da42ba92ba841f042c0848b09001a2dac5e1838503330424584914f17d21beca7b8199154d0686844828b1786042458482d505ae06840ecd14f17d10686102810916120e141e3871b24c21beca7b888f154e1fc40df839b05fa06645f084e10ae6423a0ccc10916124a84a0b8a2a80b3042c0848b0921a60e1488d8307232a0b5c4ed961d225e4ca400682a7105e490c15282a306ca09bc16a8bc109c21bac0ec805916d62f8444a8a2b01da34f482890bd1851042e085820f043606640f68af08333042c864810b1626086c5848199160e0f0c58a8d9f01fa2c3cb16869f0342052210dc00d1625083e085820f2c2e2c22107c20f162a066408583c507862bc49838b06841f042c10791e315e1083e5898199229e2c24390810b11fe23f41e08b071c820064948820f160a02e434f91ba83332c4c0068b130332042c47e81a115e207b427984ff0a0a2c3c586828d1615084e2e593c2841f138c08581ed2b2e13cc2828b0f16161acc2c98091192210a49ee41f3a3d602e20d0c10b09e613fc2828b0f161a44f4585419996122edca13410b9626042c0cc800d1612090400a80b90b92367ca0c8b1510fa2c1a0ccc1a1162a06647ef810a83432c4c4fe81a115e2003458483c503ab154cada41a1962627f40068e151612253c5834199962604f408583cb0ed206642bb8af0833306645e38b0683331c14a90810b9626042c09ec00d1611042e4fe8b13161e13d4a1388472076066458a810b290e2c1a085cb0f03322c544fe8b13027a2bc427a942710a61e5442588212332039c08593111615042e0e383cb2082385447f88fd02162c1437d837522ba005405c41998e262c3c4fe8b1309ea05268e09618827b088c91491af0d3e2c541e09597160d04b60ec8015825a2c4c00a800d23d6090a00ac12d162600340968b051612090cb5788fd1b3a466400a8102825b04240828b09145608d4553858d025a2ee48a78be90df634a4a0c8be109ee1aa4267412d820a28ac0848b090bce148c09e858f038e4ca41c2830b24062f0c9288bdb040a04140848b0912b225742f385230186174c0968293236e175c3788be902ee068430f8bbd0e8e1c6c10b86770cf21ebc1138d9b0f222f8209ec10502122c2411a8aa714562f540828109161204b45f486fb0e7d02e60b68b0902122c4202bc2e900ad02de22584590af100664d581bf0e4204f400c40a798a604245a7406d82122d2a00cc019037e46dc4d5872100da1cbc992406d8e424a4438285e5003256840df94f5236e16444d58045229e00542eb852323aa1d842f9897b182e40cc87f86db0c3251f422394bd014e1aac26a80b900d9029e00a87050bca0064ad08721135601140df94f50be646dc948897b0c3252f4291859123aa175c819844728fa1b6c3b08c17229e504405b806d80da14cc4f092e880db0d540f282dd02b2029c17d40198e2e01148f585230b22475438285e5037e275421a914d00da00648cc89df045e19f40f290971a310066291859123aa011421a87050bca00640df89d5029226ac2eb87210ec217cc94890330332084c355875b0952128c12f8e0e83331c842eb872f264a57dc3a341498e42164483d872881cb175c3768645081e190a053c04501ca05a4095816901ca0e2402281490dce029a0a4c1690292) (q (ReplayFast.packedGroup 6 0x153e301854e84e70e1c13946718e4e0e9a337c3190f3519a628487d08cbb012c61e40e58d2a0392064c0c901c51966071829e8ca70104af0406b849e01aa31bc75301c5187e91980e28c1b094c36b8260876b178c1da4515809614521f0c47307c117e6025918089df0dfc88941eb89de07aa1ecc72107b116be2d78d368b3f311c0848b42854706b45974163854600aa092d65f2a2a167c1d0411fa1a60e32012c061004904762fc811d1c52049473c411d823e58ea08dc83f1e2639f408d8dea823304740b1863702323752247cf131e2e123c78845fd823a000408c861f1ba9047608e860c816702cc128802505ee3472180cf3f1d3614b47a242ff9bbe378c13a8ddc852b110425d40a9a172059417f8301001617f414a406b815201ac015464585860ea231bc61f19ba058a30fccdd1b8d187652981051405186e18c8974813310dc04c460f83c6090a2d3c2811c0d048609080c48233047c08c8dca823b04742d3460d9c5a049c715460b8e0a0db2303c52900551806324864f05bd17e67898e3d022e39f22f9c4ff0a06294a2f6c4ff09e601b42f6456d8ada316427b8a528adb142c2798a4e846f08dc084856c8bdb13fc2798c4e8bbf065c01545d382122a122e7c5871af90ef658b810917d50ede1de8109076d169e66e8e2d022a39322d2cc2502122cc22cfc31100551666855868c8aeb06b45ab4571888212fa2b7c56f0ae215d22cbc625216515d622080d90aea13222c5c20d074d15d686b8d948ae3110406c84c90e8216fc2ec87370de212fcb4b879e8adf5b4c3b4456d8ada2d542778b468adb14142798b428aa71b349fd85f08aa32d6c3548b548147028c2f8409f86ce08a202bc057013d153e305847f05e914ee1a18337244514be6ed852e84234e5c0604015842200520b4c169002904ae095801484e709cc00a440188020052292cd690029088611080148933126400a43f787ee00521f0c3e10029145e72e801487af0f5c00a43d587aa005228ac93d002914065e68014879f0f3c00a43ab875600521cdc39b00290e661cc801489af2fcc00a44d596f20052268c8ef0029133e4eb8014899b26bc00a44c9a7020052263cca900290e261c48014898b479c00a44c1a59a0052259d67500290d961b2801489534f0400a430d861a0052253d4f900291286adc8014892b348400a42fb85f6005217cc2f90029123664d80148047008c00a4489a0ae0052136c26d002912163488014856f0adc00a425984b20052157c2af00290ad615a801485730ae400a42b38566005206dc0db00290ac6158801485530aa400a42ad855a0052155c2ab00290a6e14d801485330a6400a40d381a60052163c2c7002911d634c801488e71a5c00a425b84b6005215ec2bd0029033e067801481ab035400a446d995a0052220c69b00290cd619a801481b3036400a440f881e005221ad64d002910961bf8bc8882755fc00a4129832a00aa00bc017025104ae00b812a866b005c19a4273802e09ca207c017094d102600b9066880b005c3c84401802e57921fdc017276d0fde00b893887db005c5c943eb802e33ca1f4c017136d0f8600b8c6287bf005c63343dd802e35021edc0171a610f6600b85f287af005c56b43d5802e38721e7c0171ba50ed600b8dce8767005c60b43af802e1f0a1d5c01713590e6e00b8aea8733005c49d4395802e0ed21c5c01720090e2600b88ea870b005c69e4367802e48fa1b2c01714d50d8e00b8570865b005caed4323802e4c9218dc0172af90c3600b8d6e85f7005ca9b42f9802e52ea17bc01720dd0bd600b9288858b005ca0842c3802e1daa15fc01708d90a9e00b92fc854b005c81e429f802e2ef214ec01723350a5e00b91588523005c710428d802e1cc2145c01710e909b600b904284c3005c30f402b802e00aa014c6330051097e14b801484bb0c9c1958f8e84732e3c0848afa846f20ec62584ef18b108d632c8368843735dc8c48cde841f1e8435d827f0ef507ce16a815683b3299c0ec84f309ee298a0ecca6714c203ce2858c7081c7012c07180f2836f042448341b58b0a0f1469341b3837e0db2071c0e30212587448341a1a6ea0052071c04b075a038a0ccc10911f104b6382824f04a6071c1b6410d99920052079c90b12da094c1d8801526ea262206fc4a10029037615f8014817328dc00a40298b5e4e3a012c01704a24cca00fc7492a761b643a340178096005c00f8109126204144dc401f804a243400f85d70051009600f85d7002e23ec0798909121a47ac7bd4017802e037405c802503d902e6084801f021a26ac00f85d7246e04b44d280b91371037600b801f0bae24340128029a46e04b448892f3137100964d5801e802f037c00b90751219005e06f86fb0432007c00b80290212080c012810d048226e43b4885913160374a4281a3025a4dc44b840dd8b9a1614084801f0bae03741f5861d0b2240cc29f86dd02ee487c3f489a9051a2692012c10901be1bec10c801f0bae0fac0128077134a08fc4dc90330b9a325206fc9bb02122492012c01f0636037200fc01f021206cc0d080170c0e012c4dc8931137626c42e6883d10b2161462288490332262c4b89065060e0e1c06f829e803f06cc0d080170052009400f8925294223ec490804b036a227448680771c3e1a7c695813f178106d681f8853001a) (ReplayFast.packedGroup 6 0x3cb465c831d000516a691286a30486079c2d487088de7274c0d246eb8b2259fa370c2d305b20c6c26646df886e50ba306c6310c191b660848b408dab49d43828fee86e7453c006824314062834b508fd92b2e1a7c2c3872d2b8e282421185f1108e212c83f91c9222e433c36a82cd21a6180c1b985010da51b5687d825f2a4e068235dc32f1f2d16a63a08537223a555c2d480170e891a9e084890e8d4707941214121852e4212017c0a1005e048234dc1af1cb24a0a34cd2b31a951a5e16c822e8d2b40bc81686bf1fd515be11f856f04851a4e400952f07a51a4623f8c5a8927395c24884931ff51a3e3ae95c08d0b062c0d6465983ca43820f9c2c903e518ae53c810515a1177e2ef82051f01177e80d8af6833b06742ef460b8ea213fc11c437b86ea0dec53c4599838e182a2b8c5711d760cbc7bc4571863e0c74755456d884604242b6456985ee182a0eec569068e038c390954724de0e3439c81dd0e0a0f6494894b9059a182c3dc80c08ad30d1c07187212a8e0e340ee926f07b24a4439c80dd058e0b5c3dc860a89431bb4373804504c10db617b836c881313242208d9487db093412880dc87af2b342748aca861f587439684a104be06841d3830f0b820f5a0b1c1630da6294c52a8a030c3a09042e68a1710ae28f41b493c30b0a212c4108bcf1462175c39394630dba0de4989416382c628c4529903f109241948e18a0282c70da452985c914aa058c51e88570c3a285a0b1ca0314a60e1c78e88b1020a09041f6819b2486058c86943ed860e0e1ca8f8ca087a31024a7e802a86d300345298a030c3a285c8258a3106d2212c54f85cd1c16061436985d702ee02fc1498f88875349dc1364369940620f452942bb8daa0aec32c4349a95601cc326907c8577011437a421b8b5e4142103c52d1389061e2e48186836706cc1c641a980f629da0c9cfab072e3f0a0c8c847042500364f2810913de00344fb416d840e1c6c40f94e68153431c1db408d8cda189401d84970b3230aa026c16d1845002602681910012148c05492b70c8209342b4856b011a110483c93df1b5a193c1b44191809a02a400480550a464adc2dc85290ace15a42b5855d032211ac22090d901a621ec1f64191809a148c00492b70a261154054856b03220d24835804b048634420c8c5230012190494c40a98a46149c9f6408d855e0ac4315404d8012148c95b85bb08d900262b88009067a0d241a183190b7616ac3a382b11b3202340268d8519760e5c05083b705761fca026c57100120d242dd85ab0e8e0ac40468191067a0c640268d6d072e0edc05487f2809b16ec2de857100120cf41a485ab0e8e0ac41d4808d1b32012c02681a9050e09ec6448cb51a7e350c6a3845f07a2064a0d4c5bb0ae200241a485ab0e8e0ac46cc824d0a4e09b402885670aba193c23484630d2231bc0f18d10832735141cb8491183d06462b8800906921a3a0b2c2b70e8d0336312849710b62152004c57100120cfc1a281a88017012c1214009801216ec2d580cc801315c40268437049a159c2b4856b0aba0594234821b0d1e31fc342800919663304896803f14b2500c4048cc3011a42e45138cbc80131a1418c8009005e337c6bb803f042a20343fe879d0f1606440c9800b00f653ca342ccc5001235fa10dc5710d0a086c347c2b722591a16174868482cb15c421b912d17521a3c0b2821b0d0b1a4c0048cc482cb2ea42918b3b02ca2cbc158808d072e1a146b683371295059629185bd16762ea42dd816500120f4465d833705620ea20b2c38f1afe337c6bb803f1012059419283071ad91a3e2b8912d17521a3c349852303591a4e10d8009196614b466046918b7a16e42948087027602ec01545718a4e148c9968571008e548c896468f99ea08546624571809615742b38469049a16ec2d590a50ae229643a1868da5221da2342c2ed167515c62ae856708d24294896404d8b7216ac02685708b2f2cf41788a0c809b09342dd85290ad616ac0268d990802165c044868520d653c43a346859b3216ec29185290b56508c9e24597855e02346cc804b0d0a144c24384370a4614a412195f30d1a34546858cd71906189401883fd101e217c2cb468d8486295c68846858b7216ac25b8d99097119fe0b68acf02122a0233ec149155919e627f850b140d19de2748c0c8cb709c432d4291a4ee0a4221dc43b1cc9108e33b842309ee2d5233bc423141919d6842809283b30764ab8460382922c621f2c16d17fd0f2e26182c68293042459181090c0627fc1f2814915e60f2c39087052522548434f8223163d0f2e084860313fe0f94390814915e60f2c1de83c1235e571c58f460382122c8c1f2810902922bcc1e581ed0c061a7c00c8b21207e212c426882110ce19d4b078b1c8ceb0f943908e8108d9180e8b683e4824b097c09243e582122c940a4907515e50e5643383e4829304241ca89ff029246640738603164a19d453a8b230a16509c4238f3d16d22c7a33ac1090c062c940a4839513fe0bc41c0858d2832473458f41498cea04240a48d9f163d0526084839513fe2c8c28586750e424a4434f81488ceb0f2c1de8109072a27fc592894f16450e56b3d81090c062c941e590c9077a08cc5918a750b0e54cc07189f127720e52301c2ed02122c8c39092910d722c7c279869f13850e5658e83951635))))) (q (q (q (ReplayFast.packedGroup 6 0x15b20efc21f012a09cc0848b4903be0c3c59441df809602540ef8bc71719087e0258273012a04245a487210292077c5c681ed2b8e4a4400c82370d3e46ec5a241df812a09cc0848b4901fa15b41e4821f0d72077a2cfc4f30f1a411c91d42738b3e025602585a90b162cd404a8b8d0b9a18046268859183a09cc0e68bf88c03012c2d4858b166a02545c6883d108e472483f87050e4200644ee95c718921a7c2198237188a3a145fc83991f1116a60258095047e2b240258b350b1602545c6804b224e212c88b81b100ee1b3c525459f809616a43a581090b161804594859f260e06cc5c6460182120f0c92f83ad0b9205248f58b448b3f012c7c485a90b1616143a587692562211c2cf8b8d048256c22cfcb690b3e49a22d4c6010b51167e073859e8b53012c2d481090b162ca453d8243299238545c64601809616a40848b2903da46b45c645a9821229eca43889110421a0a2cfc82d0865162e0258c4b02122d1a2b6c10908662d1c2c588470ada2d244268867046e484a2c5c109168e08dca13456d821240ec416878d01ce466459445698b7a1a3a219c04b0b3d06d636e81b4812b012c04a43f7809613dc59c43cd8866196a1dfc04b1a350d1e07183ea86830d1c1a043bba12e3af21d3c29905790e3616b80dc868f0cc41978ece86833e641998eb0865b0a64830431d80962cdc08280a6862306e40ca81fa857f012ca8684ff0a0a1b6211bc04b046d06ce83a804b0b0a042415f8077141e0bc428592b1109a219c1bf8bc70d42586437b81b319950afe02587690432090415f813d1b150afe0258109125604f412f841310a2180464f84ce8367012c34f8689025a44246b18488825b45b4599411f849a094400141039092085436e881d2ae61d02072cff71ffe125c72b40d180ae4b9433240959896041459a406f8212041462c402792f6040a001c04b0882030406e80d9012a0c44390846d0006364c12180270e0a1c8494880e30376012c370853305a2412484b81b2804f1c8423686ef0dd2009a035c72108da1ba437783f70775009e096832c8007110406080dd00060254188872108da034437886ef0dd2012c06d806f0a52009c03585e501a6047c072834b19ce153c14b91d10709047e39083f7297101be06d80d30096047c127840100de0c8a08fc0e50c3e0bdc99f40e58dba0cec4a885a50fb615a415188db12ee241a035c06b13be0cec2cc406ba70e093c03582be81a30c44390846d012a000c02580d1270e047c35140d181c60c44390846d01a2025422080c101b6034c06c80dd0096176407283630a66179434693df05a21d7435c81b30ada0c1467389d91e9d039600184410096121c4ba838d01c90c460d280d0841b0dfcb1341dda12e1bbc19d829081a31104086800301820364025848701a20834188810f1ae103462208517012a000c06080d90096121c0688f6d1d663efc01e862713921f34407856d03ba12b428d93eb1f71034602580d107264024188804b0b4a04145938b33079a1a92068cec51f0e3ed40689012841b090c1064311848208367848ea51dc603447b141dd9f7a3e4481280d11d9106960258768823f425c9b54095812a0694001804b20ee047a0d2c09500062f42072ce991e6e3b5c78080d1924e272204ac7270882030406d80e3012a006c1888644812b02e436e80030882030406c804b012a0394068823b024232dc301867d029228c45b887b717fd0486025838c81a3039405c80950882030407184010966000c06d80d301b20374025812125ae03442b186711522146ca90876881a31c9c1d381bd0b7a16dc6c981f903ee03448424121837a32749708593212619c406894252ac1039622080c10006025425980dd0096039400c876882230cbc1948f7e81cb1f1c17480d9017a012c11d80e5071a32da072c6030cfa05245188bf9077e300204ac7270b15000e22080c101b60c7400185e7012a038c0d590df2b0e039405c820d0a9e1282081c29713b9039604a80e30882030406d831d0356437c1d98002812b000c18e844101821c241a383410fae1bc436e817701b6034c0258095003a0fbc0828841294102562ec844100961da43a28725021a036c37980d301b210041c28433020651b4905860f295d000e220804b034a1104060831d012a100402580d90482036c37981bd022206acac3859101ca1b9c00185e50e4225ec0ee9447024207f2001c04b0882030406c81110bb2121c00187690966007a088c4410182036c18e86f3012a100402580d904820d1c1a09069022114863b883b68223110406080950096036412080dd090e1994001872107ee52e466a40958882030418e80950222138c02583ef01c600740bb80db01a619840cf87090dba14842d4470988821bf602581a48cc3036c220804b0de606963a0925b08d9025602583ef003a110406080d9063a036c06986610de6069487f80948cc3038c00e8177033e07a431b86dd108216a60d694a08223110412786110c12007402580c101b2090406980dd0b5204449ab866127cd16a61f785a90a0a15b428590591f1116a60718319049e3d447828ed91cfa37ac77880332c690c7622080dd063a1c84236804b0b511a8e3018149020a30022d4c16b03ba14ca18ec44101820364025848702d605bc00d8769000616a49c340038ed209047848ee31ec6) (q (ReplayFast.packedGroup 6 0xb6c6fa8e7106560ccc72d876b1c6104e615a82db21ae04e41698e6f0552392c15b8e6d0152391c11886470fbe1f541918dd100ba09aa09cc141027239a42338dd10876025216dc31902c70ad415b8e6d0552392c11887e10a420aa415a81631c9502a615a82a9056e02a41b98e5305fa39c419582da85fb551c718832905b70d5472d40a99cda392c72f839305fa02a41d083bd06420c7c73895471c6102a61cb8319015233a49af8e6f05b638ba1b9c2b50552392c72f8393076e1fcc85c8ce905a239ba1b4c2b50552392c15b8e6d0012058c86b8e65006a541473882650c42392c33d87df0fc2427c3b883b706660c847188e5300fe0ffc295962486471f843b887df213e0ad41548e4b008e0184a8d8097086e058c1918df521ae39c4732803f076e38c419581e91cb50c8e3f0877106320eda118c67b02c70e4c72f409d856e12ea025c429012900361ec847a801300340048163021228340d9877f0096002c70a404b80961f4c006404b801a1c9c26a8240801b00240b1800d02920eb43c2400d8f0a00240b18109141a003436985c910fa283a006c00902c6042450783c3141a00341f18a06801b00240b186f10212283c38d83c321fe0254a96800902c604244f88a0c801300243bf804b001a08c40848a0d06e61e1404e83ad20fe052442394d1207e1c8450386d304e71bc4236423186d2012e02586010e5200643698c450b3249dc1c387210e0a06fc3ad853325220c8caaa87bb05ae09b412d80dc80970424506800900961dfa0eec3752b95012e1bf8bc700321e1436991b9207e052494b884a801300241398784801318740848a0d001e012c2c9801922da1b4c34f8f21084619e4118905900120b64001404b8c3a1c64005800d0212283400785e50e0a071c8b6804b0d3e0b644a894c106aa1e6c2b0858f0f321b4c42695bb10ce05240ee80030cf258623cdc00b215e16f402580e7038e1c1430e8109141a00342c3800f0bca08c42bc84231412107c8bb85f08f3327c481f809510861b4a38cc00d07020da22f9c5f30e56142c38c46d98db2042457e419f833e06323cbc3970cc11e4653e81090d4900be4e7802e89273ff413b8fa281cb124c072414581ba0514060404b80963e72106c04b041915be025856e8d4f012c35346a380961a8a305c04b0c15177e02585de86f7012c1bd468d80961a32315c04b0c550f5e02583d68c3b012c30e41638096058a1b4c04b06d1180e02586028c37012c30d45a58096169211cc04b04711d4602587508be7012c2f945ed809617b21dec04b07790fbe02583ee814f012c053478d80962e5223bc04b08ed07b602581ec8f17012c4ba4785809640223bfc04b1fb11df60258a1a8ef7012c4894779809624aa104c04b04111dce0258c368edb012cb62476b80965a1a3b4c04b2aa11d9e025945a84c7012c1314765809650fa3b1c04b12dd1d86025896a8483012c120475d8096242a3adc04b11611d56025892e8ea7012c4da423f809608fa11dc04b04751d3e02588e48e7f012c47047378096238a398c04b189d1cb60258bfa8e57012c62947298096294a38cc04b14991c560258b388e17012c5fe46f380962b32370c04b18411b660258b908dab012c62c46cf80962b3a357c04b18b91a960258aca8d43012c568468f80962b4a341c04b164d19f602589868ce3012c5f546658096307a330c04b1575196e02589888c8b012c59e460f80962cda300c04b140517760258a788b53012c59f4599809628c22cbc04b180116560258aac8b17012c57b457780962dfa2b6c04b16e115a60258a8c8ab3012c601454b8096318229ec04b184d12d61f684b501bd13c629180090f3d10ce2198ee106663a42219c331065e3a8a1e4c04b167e041463043c1812202521dcc04b165a042461042438b5a16fc3a242318e0a071c8f9421d809600640228769025505ee10185cd02f608742a5855722ee17aa115c04b0ed23d5a0f5c47d25ca025203bc04b00ed07764ef83370b31028eb0486c680df012c6b88d64801f003c04a916d0d3e367c11b804b1b3e01bc051861d230a20548df40a38096367c03791e30c560e0c6a7855903d5003e025809502120f248b6869f001e2a0c8f18a0d0b2e321443588191b3e46fc5aa400f809647a41e48095014604241e08b5722da1c140e38721071e17940e585950456090c07e9049046208042de820b0af2367c3578b55229a0ee42ee8599001e029c0ee846c84571794117856904550f261e080950a0a0f24931923110990f261e4867f22da478c34f86d326c60bc429e43c98f4e27c21e0c04b0bae1c840518095075a05248c9868907820fbc18643c18a0a16241768552861f0eb40a440a3a09e028a139c04b0da9028e02582730212025405190091b3e2cb427885a5281e211c425884d23922a7c433871313a1028e13981090146367c59640a3809609cc084830f046629dc1c080950b4a162427684210146212c4108a9f291a56549a8430fa3c609cc084830f0aee2cb2187c04b04e61694084809509da028c42391c9038e45b4916822e84e7413c139406f809601bc59c427380962c9c08285a4843f096416341df8782173a04ac04b04e602540848b4903be087c5c641df8096077c7c4858b0a16025413981091692509c423907f23921c8494895c70d3e3a14219421f9b3e) (ReplayFast.packedGroup 6 0x1a8a0a2c6dd0b9a0414084873b0e1e15b20a0c109063a08e209cc6dd0233176422092e6816f45b42d28109020a1a7c8f581ad207e211c2bb86b9077229141cc8008816b21dc44090f3107a1a0ca0685a88137398470b8e8881230b34202406980d24adc02a864127f204e486b40699b4a435c95b80550c824fe4b198091181602d4851858f09e2005405b87471b320444131824d2cc201a404d829c816f15ac05b40c78d861af47e740b7a146024460580b5048a355c6aa92e504523f8c801827b1f49024605a80150122401c0638fea81233694126864100aa4fe405a8015012202dc3a3829f0cae1d6205bc24d05f5024600a8055256e428c32093f9012258cc0a08765023202dc0d241198b1e093486e83e1067a4e82088c11901ef056c00440b7a56e428c223884300aa19049fc9633049a163c05a8091002a0f5c19e83e113ba19543ac40b5856e01542c94091a56e01543208090815f1794381857881370b1405a8743003b1d9435540158092005400e8641256e02469fc91eb05c500860888021064e3aaa00ec0150092007431e90db23d6038c10e402182223afa00ec015003a47ac261912d002a007401081e103b60d4a010c015009200748f584172c36098c3b680b6803b0054a0280e3003a121423984c32d0a148c68c809108aa076c23390230eca0f8c0d2401d802a50140248075013600840578091001208849be80c108d203cc00e8f8b06624082057c09b0042038c00a940524aa175c69a8d190afa076c15281d11e9d026e00a804908aa020c20c85d71a6a18140b490510cde1c8430181490d460ef42cb805f8ab221642b64021828a58fc02480210e82017c0d585d70281017e2258049002a346486d86050012008403a829901824ed405784db01e600742b883170e4e0d9200ec60302921cb438584eb0d4615b200ad4050092005407b801d0136436c041863d034e017cb1b81458532051202fc05f044e3a5c0a782c6844f04f4148405f80124df400584330c060524233805e8137007407b8015280a026c0a2822702860aac148c12127a1089e00a80f7013604f4163409b8bae007407b8015280a012400496370442026c37592092bba115403280c1024211a407981d880bf1504396401d81ee005400e809b027a017a00ec263002a012422c844b003a16ac2eb93f92c361824377822704760d449f282f70eda15e200ec04901ee007486d961b0dde050211dc3592b19089e1a68fd106a507662498f8a803b03dc8c98293236e148c22c8263002a0074043814504a215a200ec049003a089a07bc015280a012423984c32d0a4fe422a844b01ee076411d401d803a48220ecc2930b1e247c13185231d8e0a4404382bf05f20a741d380871eca07647a742bf8ef604f49f984ff07dd0a466b08093003a0bea11dc4c32d0a03dc378891f04c6112c22a804908e6121400a94050c6e507417d88430522071c1af81d9057e08ec7a742bf8d92053c66a41d9857e119a07bd68508961154024847327f2130c00a940501ee1ce4090878b200d03de090858f2202038c17d80f707d21e2c0ec8f852006402c19883c509a9076607182fb07d2121439a876519b503de07182fb03b2210c3c082f6802b012427892b72146163c2cc82b71b320ac400a80f7095107662d985b50b6e178ca0f81d887af134cb1940f7849a098c17d8674802b16641588d99056e428c95b80490c824fe4a0d824d280a021c6d284a92c660c6409c833d053a005407b85a307ae396c7d88fcb1fda0bb41cb945487af0e0c1bf83d68b473eec7fe8ff307060dfc3cb45998092164e32093f91b4a05043a0456b8e4206922b4c2990539089e14f87070ce9048e6f1880b024638da112c225044d0afe15f80f70451158625592ec851712b486d4227844e0a2a29cc56b18d101b603687308a431cd46bd43c5878a19da274c9dd034913561e28c1288d30b2c166905281e713dc28180f288cf00242f98503021219e405342bf812a0afc27d80a688770a6c1b444298e02011c00d8021062a0f7c7978d5b2a9218642e19234884706c40e581ed00120e0c7cf43e3852e02da1e2c4ff1811040e27c83f325a6595c081899286e7164c04a4369890a0372195c29b01b908f611e8c930b4e37da191c64d0c92137a17ec17f021229c202fc2c701b203740568e97028e0bf419482c701b24ed406e80ad1d2e0fb402f832286533d447a986bf1e250bf616380d9028e03740568e9701aa0fb417e83231db23c4c16b82751de10c8e06e82c7015a036474b807685fb0d9c34b407780ee182a16dc5850afe2d5a02cc10905fa15fc3a88b0307862bd40d2903f1096208402c82da85fb0f1408481b316b50b6e0a4830722de1cf495a426b8b92491a124c6710b2e16542e7856c846b1c1c11a4237a10e069485d8026846311a404a42298bda029c27481f38daa04245aa417f8c5615a20b1c29f2349055e11f80a482834b9c0d24139868a168a08ec15d023a0022063c2871c4d02960ab80a4815307cc16a80a59b560022033c195070e3284184952a80bf0704067814700860be41b3808700ce08a4a77823680a30cc40634035827a0aa415a8e4b027238bc05282b71cda0b6c86b8e650c4a0f9c3368249001202a4723816300be14e43ef909f028237441b4803500a21dbc718817f00fe0ffa0a0c2b502c6))) (q (ReplayFast.packedGroup 6 0x3941de83752ab22cbc07a83b3033a0a741fa83171abe13e435840f58bae3464171843b0941039608485cb036e47ac59780b7026a0dca05bc387037e07ec188817700564b4c18b83f48147169406c82bf017a028c084837f0e96172c390812d2b8e1a7c1dc92c32d75028e2d285850d06020c00c80b70d0a0ef2041c10510660a72033c0670b4a03f414e8101077203e407a80e7004204f40db8083014605dc0ce8b2f12e60ef40cd8128810716940108109107a57544238557239248ac15f80d90012138c0bd869f22da1d9a033c5a501fa0a7408083b901f203d40738021027a06dc09980830146042441e95d5108e212c0d785572392208491582bf01ca019c026818b077a0e1c18587bb073606aa072c59122d21b7434d40a38b4a1a0c0df80a3165e16440fd836f003234640da822a814716942e4903f108e52d411580858b0a45b434f84f305da122a041c1b702ee07940ce8067165e21044b986dd077a135c0944067821220f4aea804d108e155c8e4922b04d60afa010c083057e00842718067077a0f0403a85a50b06352c4258821153e5a8a041c021078201d422885a50772028c4f84021810a04240418067077a0f0403a85a500422a8c0f480e5077213b43638e050cce2cbc43f814e81cb11f4045c0d9089100861e0808b028607bc0f180212a465762010c5050041021604183c100ea1a0c07281370b4a02142c19609299903960418067077a1a0c2d28aa303d20f042c18487299a212c41080e5031e053e37c916881cb062c23340838b4a0afc03383bd078213e4041810906e2065c0a9808b029e07bc0f184a900420ac486b80e482a70afc0a983bc832f020c08483c1057e019c1de814302a72a8ca7681e9002a267c59740838782160c15f84f900ce0ef40458683020a0a7404180bd077e20cc0bb832f06664ffc76c887b1ea9020e15f8067077a0f043418869009a16442c185cb09f217ac425882101160054041952302a61b742a1825d032e33940f48f3282a756bc1de40838b22198c0a781e3058e37d42a140678782022c03a80670d06020c09b8151028616942c194cd10962a7c04282bf23d613e4026841725a60fcc10a8e62810b160c36383b908fa477c26d408380ce1a0c1e080750b4a160ca66884b153e2f3c0268085028e020c22886c70dc1020e15f808325a60fcc10a8e3a810b0f0403385a5179e022c0428153009902162d280670d0606dc1e08505010a022c09e80d902ba38f407a82150056065474e4153857e105c8984067821202140458075036e16941c3815300560c240ca834b04aa07c45e78067165e09a481f837f10961f6414441f1836e022c0428153005606541c3830906960d3c31f8529037e169413183c1029e05440f8823505da14149fb8fe082a716941e08153029e054417685050bf63f820a9c2ed0782169407a8109179e2cbc81f884b153e17242c1807508e6054c282867308861b1c34f841f09be0ee2239c38706fe3c32235c63d083511a618b857888cf0364135c84104d61b741f884c088cb1b742fc43d38d260f4c2a4880287974adc1e58d2c88c7127c24d862507ce4cea230c04b09bd055e6cf810102ad117e087920688b70c74201853e88b30254a52842e88af012c26d411382265a0a04bc113012d11560898e44888f044c22340938226024a229c1130a310906089914482c3044c120400b8226002a004c161001105660ac800882bb0574004415f82be0022207c40f001110362068008810f021c00443c18782002206cc0d9001104f609e800881af035c00444518a1e002209fc13f0011052e0a5800882ab05540044133826600220a6c14d0011053e0a78008827704ec004415182a200220a9c1530011051e0a380088203040400440fd81fa0022098c131001103e607c800881f703ec00440ff81fe0022067c0cf0011035606a80088287050c0044085810a0022119c2330011022e045800881eb03d40044137826e002203bc07708cd05b62f0816c85eb047c17a426b8af609aa0b1c44102c5113e2ec8dd6889b185c2a740798b0201e20a2c10502890a2e027828a86b30d644d0444b86721962224c44121b110de31a9548812f10dc04b4447886e146a20ac4370829106e21b841a882f10dc20b409588d60252219c463012910be23280948817102c04a442d8a1a0252215c4530129106622a80948807100c04a4407880e0252207c51301291036288809487f7115c04a43e9889202521f1c44701290f86206809487af113c04a43c588c202521dac44d01290e9e22d80948733117c04a436588a20252043c087012902260448094811f023c04a431d8b1e025218bc42d01290be62158094858b038c13042bf8cca042459542a58cc2042453b429da02a15da149c6f3021229fa148c5d30d1d08ae3ff853c844f1cfc08488c8844319f4084890483db1cdc08488ca833306643aa41b7836e196a0edc74f021223320e8c11f076902ce38080b283570fb420741a7885e22120b4c5bf0b8236820a2c1450406175c393872f02d21404244961d0b82056c11f81a5107a07b42598335108e119c383907f0456146428e94f50d6e52720a2c50102121d540ad82fd028a14520adc72702d20872037c5672ac5003e38289dd0d661ab40e3800f14b649dc1c2826d224601bc857800b16a6323c1fd41498762) (q (ReplayFast.packedGroup 6 0x3a7c7ac8f2502a60abc7838397060619ea0a9cf590c46011c71f8037042a1d047cd87771e9614ac9fc806908361d1c20c8520829f050c7978f5d1b3218ecaa48e9f056238fc7838f2501420e5c13341359e2a04ac19b835502863cbc0238f5d2a4604ac78a813506aa1b7419b90d70286011c7ac8e3f1e96125c260814f1d3e1514103414f82de4fd209ac12b1e2a04d41aa81439de609f46f641359e2a0bbc0a38f4f0d863d62096c3931e1d04ae78a812b27a23cd41438ded008e548c18c8d991c7e0ac4783812d1d3e0cf408b412d8bee3d0a095d3d11e6a0a1c13d8ded1de60bbc023861505ae3d0c08b810b1e0e0e4c1b0835f019e04940104129872e008208bc95101f30e8401040f585aa3c9407a82d71e52193c73d8f0b01f238e408b815d07323b0c081c2c70c5e4fda07ccf0b10da1afc79340f59e1637940528283055e3b52076d12302e903ae1ae835506b65b3468380ed1d8e16f468083a501d503b66d38d0301d70e4401040e985560b34229916d034a102206bc04b081a10ba05fc6a9255d021621980150129020e15384d880f30bdc2344021810600842d2807906fa021411580b58df64842042c02100f20df404180810b4a02141de81870546213c2e390e4810b008404185a5109e16942e585c9057e0a8c3908272810701e401085a50396020c14e823f016a0ee4279923b108e4a2c11580bf05da04f4789840f057e172c04240bf816a0ee4041829d00f2169401084f32476214c3ca810903960bc40d48886816b16940108083016a01e42c3829d03624ac4425911703ad02d60258083053a01e42d28101081a011426d869f0d7211f411582bf0f7e0642041c0210396020c1dc804b08f20394005840c810700840e580790ed2170c2de85b1038e179c2d281b709e648ec4258821010602d42bc86f72a061b7417d8746816b00840e587690b8602d42d284f32476211c8e485c10b6208240e381b7083e0c5c1d7912b09960afc07384072926002c20780d7097102d634f86a9252208aa041c5a5004248ec426886700f20c7415185c909ba58645ce80fd0d3e58b41154079810601e42d286830042041414e8eff01ce072c11f80e91eae02fc07683b90096137c05a81a481d3020c03c85a50d060084082829d1dfe039c27f84f3057e0ee4061c47d08ad02fe03c85a50d060084082829d1dfe039c0e5823f0b9a04f40af80750706074a041c079004216943418105053a3bfc07381cb047e173405f8177030606141de82a30106030c09e815f00ea074c1b792f68187072c120913680f300842d28683020a0a742118078817f1694082829d0b9a008404081ce810717542d28021224e212c54f85cd017d01e627185a50d060084082829d1dfe039c8938849103a17342c3822101f203d403c80b501da03ac07483b9009610b427082bf08de020c06181790302118a07ac0f90d06103c20682bf0772169438280f513ba1a7c96140f9845603e427185a50d060084082829d1dfe039c0d8912710922074423903b239241fc42585cd0b0e176c1108dbb00f203ac07483b9085a0afc04180c302f2060423185a108de167494f86fb0ab503e601085a50d06041414e91430456138c8938847081e10343be874d01eb1694ad5802081cb117c08794ee8177036414a40b787ae15e202cc0fd29250136032809680431694152802100b208ac05b829d009a357c0ea404d804202dc026816100b21a0c11581a51be6173403f8373286a07341de40b7816e0ef405d81050d06117c02c822b036e1bec1ba87ed0bf20a8c376821c816f02ec082868308be013405b82a306fe40fc42588210af601641158465262502ee08286830042016411583b909ea509c1ca884c80b3008402c80bb053902d634f86b9016902ee390916d2b8e1a7c05ac223077101663a58021020a367c1dc84f5025a1a7c56f404d80b20a8c02681b7076616445df821c80b3013408286830b0a40fc425882100b208ac37d837f0e21028e04483ae80b3172402681050d06367c04283b8809b008414e804d00b2006402640678272210202cc2a30b921c143908e7f2b8e0ee2026c02104561bec0268387100e0ef2026c02102c216140df81b715460ef45e782a3207e214c402804d06e602240fc8177032a019c15f808300b256d2041c6830bbe487a033c40104d50136151903f10962a7c41080210a0e4a9427e86dd057e06942208740808b012c20684de8043020c0df804d070e0eac2d28021008a1a0c09e80670106029411981b3053901360228683004204f403380830b4a03dc2719427109620841de804d03ba2cba026c0450d06008409e806701060294119829d0b4a00640d94045804204f403380830b4a03dc2719427109241940db810901460ef48e1804d008a00640d28723025609b49de40a3804204f40338083016a0afc05180b78b22067a05ac021070e06fc09e80670106169407b84e3284e211c81d91c908a2103c1dc93a7016d028e1c381bf0b4a06dc05180b5016f0eac11540b58e960692051c487021201341c380a51a5a0f2c12c80a303ce551c05b8299144a091405d40a3831a399c1f98372810716942c28021017a036415f80a304560394341810501060a740bb80b518ea06941de818d0b220dcc081804c81cb028c11585a50042036415f80cf01aa019c09e81b70212) (ReplayFast.packedGroup 6 0x2e1c0e7403383ca002a018c2f9012900be2558c34800b00bc0028f32805f010c3e290b9004a00c401d8ed91e0a09dc77882d11ea60b3c3fb8e7c800b010c3e6880f0f961dc401b803b1db200cc7a480311e9e17ec0028f55066200fc1db8e9d02a600ba002c03b1db200cc7a4804100861f34407862d0bf60ffc29587c5217200c47828d0d1a1e0d5c23d802f1e460c640024043806e00ec76c80331e92194c18c832f064e3a743b58f32806f00ec76c80331e9201046f58f4f04f23bc43278c9f0a6e3d447aa804700a100ce018803b00063d3c01d8ed9280a010c6f58033006e3d443138257008f1f1485c80311e0a19ec1c98f40806f3d3ca028deb00763b6401282b91c7a00dc73e82cf04f23bc2021c03b1db20cc41978f550f5a3a7201dc02500623c1415a82b71c7a3d4401d8f4f19c23d242fd80cc8077009415a8e3d1bd600dc73e803b1e660094167827f1de100ee01282b71ea20ad471e80311e0a00ec7a48f4f086e3a7410a808c807700940188f05056e3d4433682b51c7a015432090d72a920cdc74e905f1e4500c60188e3d004a0b2c15682cd027a39f47a88f53022a19ac6f58f4f0bf60e9c4138f48806f039c08a815880630aac012402f9e0a0e5c791402581ea00dc03a8099005e009413e8ef1024e00246cc8062804b00bc0958037013200ec03a80250236010c6cc8787008e0082017c12b006e026401d8025005e010c0108031099e011e1a28337043500c60178043004200dc0958099007610dc74a803101ea3b9c02e8247004a3bf46cc845d1c6e028410a80471e1616bc18f81670c0609641a28f1b22020c942b087ef1e220f9c3ba4047825600dc04c803b086e3a5467e8cff066e0d5c30183331e35010e012812d1df900be0958037013200ec21b802501ea09f47728e9300863bd46cc8e35042a00bc1c98eec808703d40958037013200ec21b8e93004a3b9434484cf02160c641a283371a9a3be47748eef0c4614b41cb86d10dca432c192403b806e03d401d827d050e3baa01dc03701ea3b9c13f8f0c806f009401d80dd006e04ac6aa95410652320478c86c31ec100ee09585fb0076011c17780cf006e010c07a812b010e555c30382ef0782051c317948b0cbe048c06582630241011e01d8d99008e00dc021812b0c5e33fc67e8f0d2a823c4c06283c50cbe192c9ae80cb210a078404940cb810e0f14308813526b9031601d812b0c5e00dc01280f50a124fdc0988be6807704ac01b80c50bf6009477e8e37014204ac15e83a707323c447898491007650f4a458f18807700ec0128efd01421f7c3f1909f0f120ff40658629042a3c6caa38e94818b04ac062948b01ea0bbc0768123824609ec77b86c11de1048e4c68f3881db00dc01280f502760b82062c12b006e009415e95a9066e045a01bc02501ea04ac6f080ed1bc6377c177827b1bce10dc6ec81231b3237240508037042a03143c190b910720e4c6f441239bc603d409580ed0c6a37bc35f90c31be10476acb8020804b03d401280ed055e029408e8de3056237bc16c86bf1be1047601280f501da0abc052811d1dce0ac477a82d90d7e3bda08ec27d004a04ac07a80ed055e029408d82d91e3238dc1588f170cd617ec21588271e21046e091800881db0bfc04cc09904f209f4769409981ea5a547734025804a04ac04c80ed2a82046c7698f13023a17ec1d38f11008218b432987cd101e0ff42478491056638da08ec319065e04840f48e94823704ac01280992a8209d476c86c10d863b7ca458edc81db011c7218ed6815b02b4a1d409981ea04ac04c95411de1026609580f51dce0264a4586c11ded026607a8ee700c71b0c77a404781ea011c77382811da1011e13d82771da5009607a80ed008e009467c8cfd04f63412023c12b0bf60f12012c12b055e011cad480ed0c6a098c0a18063024a0094aa0811c80c704ac04c80630235050e0958047055e0e6408e80252c7a09440e1812b2b52098c31a80f526ba10a40d54125832a06e40fc411ba6ba4fda081d085013103b60959541025656a419b8437008e53c4b1e82af023a00940e180ec81eb04ac6ab80b78256193c12780f519fe33f4769811b1e1a0a146f180650206037415e83690c5e010c130838b026a04940678097078a02da092c02b024a0c549c88020826b010c0df82f70126033a081c0f502563b4c08d8f0d050a378c0818f1305aa0b5c78c811d05663202081c64f180a040a08dc0f502363c3c1aa814e8237046c09540f5825603d408dcca301b903d6095864f05aa03d4052811d0207040c1cc40f585de093c06a83eb05ae097c15980ad02560b5417681350c0a18c4319849505ee03d460283290d861b047b040f585ae008409582d50236050c07a866f0f2605bc2b6854522da0f942ac83c7060103d609582d50236050ca8f80f482871174a9880ea81eb4d3416a811b09c607f41a680f5049104d6841812a8237046c0af412b9e2a04d40bc8ef3028604d40958f1502f23bcc1aa811682f309d476d415382de07a419c8ce28287050c7a1814f84be03d6010839101e9050e1aa812a826b04d40a182b1022d050e0a181350c2a0b5c08b414382a604ac78a8135029e050c7978f5d21ae3d647928f4b06420bbc17686c31e9e051c71f84c102eb125c396415382563c5409a814f02863cbc7ae834304b6)))) (q (q (ReplayFast.packedGroup 6 0x164438484410c060dec3738003002e133432e84c71a663ec40948fec803f000c00f90d70ff1007e22085d9011e007a00dc0030bb2006c18e840308b6551c3fc401b80360324006840f0006138c22084870dba007c01680db00aa042c23d82e90c0656bc43f803510ce4614366866b2c5e209c7db401faa0a000a00dc00308824d3c26440178bb211043848017003612cc00f845b01461c2400d84b3060a005c21686d7099216d428b8441048604342ec86f51b8618c49f78c3120e2007615586948037005c216840f0e12110400d831d06ca41e4001801d01d20b1a00ec7090dae005c00d831d20f2000c01183730abe1574399840f0bb2036c252807900160d1a00dc7090e66005c00e8003015e006c3b289d904be0c12057c441015e00741638003002e10b4074840e815f1c2400b86d7080602f203cc5c5073e339a00ec0170e121764220801d00f212fc201907880f3007403c87090c7e005c36b85d901c611fc240826105f2069483c80af275a0bda03cc5d9088216e427884be803b1c243998017094a006c00e90788037036c06980e30b7a16dc0b984010eda01e200bc7090bb2110400b85c102e6425c1ce800318b6541200bc00d00361c242ec8441019616ec39387250e66007c84b81710c06005c22780d9088e0b040e8860d0c7e1aec7664017801a032c39386030e12425c0b880130e4a1ccc00d80e30c7a106c00b84a106f6048480340cda1ae0b1a065c4c90e1203b438480cb09121d22065c00d0c06132438487650c26370c83c860d019633bc1978d2e80371c2436b801b019a03b437a40ef80160092076c0e307b20692066c70900361ccc2af855d0c7e000c0658173073a425a065c44113b245cc163807d888e04f200dc6d7088212cc84b801b002601f431893ef0c7e113c00180d905561a5416b80ca80fb003430184b30042132422086f5057614d422780d90226002c03e8df28197025c9f840c982320692062cead1d960cbc7ca407d80fa0eb42ee40bd8c7a1bd2051d0790005023e9d682108087023c02140a19fd6360488e869c812b17d404a409385560ad4001408d827a0b1a023c0d5043d010e044802a8077097c010403783760dcc0c68b53011e028a006c109001a00dc2cb81c9007500de084800d0ea6010c0338036801b010c390800d0342336412f8253091217040238ae504da448c18d86870709011e0068043007640fc42490652386097c9ce81a104a6336408287210ba214ac084856d0e0a1d7ca90870b1cfe04f4268873910ba09b2006c03b207e21248328105008600dc0848021008e0ec4033800d0ad9019e8b686b50e0a06fc390838724ee0ea42998d8906d6096c1c6400d808645b434f87212b8e1c1401d903f109200841d8884720ca011c08481050bbe2134433884b1042174429587630ec21a9c2798e7f02f603bc36586c5027a03c43448067031205f43ba808d0e5a21c408c813901b2003438682c71cbe0e441438df520f23732046c4f32392147c1fc915122561a2c38e84270bfd019e01d903f109241942bd85d10212019c29881751065011e01d857b006e174407183870191010e04684130076024c082808d006e00840218047034a06fc1c3927701421b741c48740814340fc42490651082569c0bb8373194206340b083c08087042404981050bbe00ec02181770bb211040498105011a00dc01d81a50e82090c36e852f07e212fc25b80d902c20e1c0fa95411ebd02662d692a2812704242a58753011a098c01b803b0ba2147c2bf8093004208140df838724ee069404c87510f760e249e687411f26090c7af8dbf20221bbc1c2845f04660e4c17a829b08a603cc7de40998df61d4c1d1816d17a6039c23786dd0e8211041d4872b034e139c36a40938826023601d85d1021202342a585970df6062c3718834811b00ec2bf85d10212041481f88491096419441091c30ada156442b86fb00c7008498a851480bf04f401240378076174401b81090d4205fc81f884920ca017c14888570042104c031405f806e042401d86a1207e2124832805f00c7470c2ca405f8e4200dc084817f00761a8481f88472392080c0ed8737044e147c209802122da49dcae3806b0d3e1ad44bd826d05262b74352945302f618848a8912b027a03bc078871d0e3e109c0d5828f017a4d0a01dc03b021200dc350817f0d9e051401088590d1e1cdc2eb8721107a2134433929107b2571c34f81190e8e17b4839403b821200ec35791eb0212165c1d880210ea6056a02ec4350041011e0a088590ee500ee01d8021028a06b201dc1ad23d60414084801900be051401d4043a07e212443785cd042e02f41354041883e08c201bc1cb006e041411f80250b9a137409e403b8762008201bc041006e1d4408481cb086a00843a987690b620c3401d4041821200dc3a8843500420f240a481cb07061bec02085f90ed1010608486dd0de25aac357403f847e009201dc3b10b2d00de0e58219047e0424012803b006e04f427185090a0613dc169872b03d61b5201bc10905d204f401b803b09c6142428184f70e56030c36a403b85d204f401b8203021200ec010825f0826165c0c183770f4a21bc8c8872b0912131c001403b827a01ec1748037021224dc36a803b0e2e152a01dc1b1281a525c3c787a30a92434201bd12710a61e542e6850b00f6) (q (ReplayFast.packedGroup 6 0x10ac1f1841906ca00dc9f3806900e208f464b85610a463b1a034c4190856014c9f382d10592045c0b7806903460ce40768f3480d30d642748f5e802701a400384190856004c01b93e680d304f40098037016d00be05482bc802700dc0a58155058e001c0098639057a121406f842b0832069414b93f105ae13a2009c037000e0d9420c83e30856052c0aa82c701be0af411e93f104be0084808839105f60d541ad8d8f1b1a15e2003c037000e01a40a5815509320af412f814b02aa0b1c0178053002618e420a80df027e0544a2885d7010e1c8c19a81a70b7e452c03740878e72069468c815680d3001c01b8161011a021c0178417083601c4256860900d20302043c087000e058401b804f08aa12ac251849901820b2c2238d9f034e36f40d2808a811b02342088454811b11540178071000e058401b84ad01820944034c2cb00d1021e003800b006e01240f181ef005e01c4008863d253603041658049006e001c00581e303de004431e802f25360304038861f02c201a6048844680233aa41a980e8800f001c01b8011005e01a422a8c35243218f406280e906a60d4409e82c7028e0d549f84069802200bc04386fc8023138c1f8801109561bf436e92df1096503c05d858909c64ad443f86670cd210f4228842103e50046027803708aa023400882ad012900462c48011000e138c01b83f1012e013c06082bd0d120ba403486dd0d9a17ec43588651d5a206441080e9087a0d4c2aa836f2281025e01780dd01820534256943a812b012402780370932029422a810128a101be07483bb0681004601b8011005e01bc008802f006e025c22a4007800e00dc029802f012a025e2568299018102560038053005e00dc22a806f819e0232003c053005e00dc04a807108aa12b425180c104a20b2416582cd088e178c1e89461034e01bc95c816b012e15cc00393e680e300dc24c8070812b02540a68024812b014c0178037011900be31c802e811739cc74681151c4d0226066807c810f18f42358c350de2005a038c2c701ba013c0564069a5be3cea02ac101022100de86b8069003f007c01b8095047e03f43208055010e106c00f80950ade01c429a811880e3190402a80870836007c04a856f049a01c437f8703079d01c600f8095047e00dc06c807109020cb2038c05509e2007c13180870206190420d80f9012a08fc01b80d9049a0d9c1ee808b044a01c404482b702aa3642044c0890eb1022e02a801f012a02e411f4087806e007c04a823f027a03f420780d900aa093407b8087044a02e4240808a817309341ed4095806e017a044c4f1197d010eaa3833f244500de00f80b9004200dc154800b01da045c19b94c0806f03bc00fc641049a007c0828419011200dc0f19549032a010c2008094806f093400f810501120f0401b82b508022d4c0834037849a041401b85d9003e04141e0841902c2030c08382b710e5041e0b080248187007c08283c10bb20bbc20c80b900423cbc19f8043090212f415882b70186064a058c43f0a8e111204ac4810891007e04a85bf020a190402a801f049a1c241a29547062207d40fd81bd037610040b0840f089102563208055003e093405880d9056a12b40838311012a1002058c1050bb2190402a801f09e2041c05881bd03f6551c2364107a9e211b2058c263049a0c4401584810b8a02c4105810702c207d4052954702c9041e20780f7056e3642082c64100aa0412061c50b09ee07cc08380c28087190402a801f024a010a084c1a51fd504168f5841a812b06f43208055003e098c2788105062e0252021c64100aa007c126802b037a0424021841b01f245c2084c1f72a9207f2082c2ef00fe17ec70340b983420cfc05c40f9a9e2552488140f58a1613dc0f940f186e608fa006c00d05b503b6006820c81d3003430140e3801a1542068c00d08ed03360068778819700343f540c9801a1d72063c00d0e2902f60068a828177003432240af801a183a051c00d0bb9026e00685a8811f00345ad407d801a162a03cc09b07223a1c72a81151c1900d607c841d07260e447d7402d8bfa03da00ec1610009005e2208017003a024c2248243052a435c00182cd1af61a3200ec4410dfa00340118603002e110407184cd05de0de412f829b004200d403c863108f6430c00e802c80f300347f083ad07ed00d623e80d10d6e0b6429b91cf018500b67e680c720023f22011c0170882036405d813d0199007625081208037002c0024017801a006c38486dd0c06005c15790d708120de4386887f10ce176422095050d2218fc27180e3034a0a5c00e8023081d00768c2869f13b9005e00680170c061c2436e84e3006a0de400e87330e1a21fc43391850d3e1a3200ec00d0c060de438486dd0036138c220870d10fe219c8c2869f00f210b401685fb003901e600685170966008430183ad08ed00d62208034802f110400b803581b2023200bc709002e138c0068603025e0dbc36e8ebd034a1c3443f88670e264612016c5d90882111c36f931e8047003444090f30b1217c432283ad0075007e1b985910835006e00685d90882000c00d809918b6007c00b84e304ca568c86b8c3101b20ad4301800d00460bac3228e051675008e7f483211f89006e00d80030bb21104ab390d7099a12fc23e807c803f148c00f855f0ac61594684800d003e) (ReplayFast.packedGroup 6 0x182a036c0011d2d01ae00080e080d30004053406580021dea030c0011389015e0008790806b00040364029800202ba013c0010ee5008e011800108a6072c053800b08f208e45b081b30d720472011c1cb002e006a00fc0010471005e00085030a16029a009c5c1002500361e0803e80071a6427240018882000c0068093052a00d406082cd0001003622086fd0882000c01180570bb2047c00b831b001a12dc0d28242801b1104001802300ae047c00b8027070a194432a800d01a6149400f86c906760db2013c4410bb2005c001847f004e0caa011c11f002e008c324802921760e12014c4410bb2047c00187470052058a011c0030882003406980170a4a176408f802300de12dc23f809908fa0e14325864f00c217ec17780f5002e0c642208003090e28a47b88f8d1fb50186a78887b07bd009e00f84b68007009c049800280b70e3c044402182b60082029c38f0bbd01461ea8020809f129c010404d83420082024d1110041011e98c8020808746e4010403da3320082018c489004100be3938020805b0c4c0104007860e0082001c02f000e17ec0178007002e098c011802701de12c41f680db095e034c1b983b50dfa42ec01e8537005a193c00194f1093a01c439983630af1000e0178007004e12c41f686fd007a008c077837305de005c1318311080206f400180a0800f005c01182ef0632009c07784b107da036c0698007090e386c7ee8fe506e608c431283171f1a00ac7b987a9062214ec0b0402f804e12c41f68023005e0bbcaa08108805f01ac00b4027804e11d401780071b2a00c4321803d8dde005a018c63108d900be013825b002d009e003811f0882005c26084090b3631ac13186e9089a009c0d24023807a00bc011811f0882176406c80070b3636543a284bf25de130423f86ef0dd20e140d28703027a25ec02382c7079a00c4015403d805e17ec207403983de08fa01ac037013900be220802e80670dcc1e0842e80630cfc02189a7007d00be06c813d001b003425d402d8c96197a009c43101f6136a006c037058d0006016813d000e0004284850309ee142c05381eb03e5000eaab82368003001c016800d059600bc0098001006e000a009c02f005a003416580070c66004c08e400393ba1c0c001865f002a0a82017c1a5005a00341658001000e00dc6db8db91f223e94813900f006a3ef451387df211a09dc811900306ae40a4028803d00723d5c764844b1cd50036016813d000e0034019801c801b00b409e8007005e00dc003802d027a00040068031000a002c0f781d88063179c31983a728264fdc12085230376405a006c00105ce001c019803100020034016813d04a20a6400e83db06ce0fac1a48224806700b409e8007005d00c6000802d027a001c01b82a1005f142427b850b08c207ca000c02d027a001c01b82cf059200042848461000603ca000c02d0592093c006813d000e0004032804d074e004c0198020800300b41648007000200840098633000e00b416480010042420c009d00d07263eea000c02d0026024c01682cf000e004c000804908c20b249ce848d0572093c006813d02d2013c86d8523063a00c41468687005d013e016801305924e7415c863d20a10126016807f0279004e0168007006e0b240608013006e00b416480610181004e167801302790036016813d000e00dc0278049001a0b3c16480c100261424203846101e5004e0008ca31d160454734400d80a60124027802d027a0ba4003803707e201a402d800100f601fc1fd840708160034009807901821a24366886b10ca43cc41093b9017602f42ba837f2b9601ca03cc069005a18cc01b813d00b6001c02480010cbe192c03f83e907f6013c12f82cb004213a403c824b1b7208ec1074013938a1e44053801300e706340744069805a04f4003803700920a8402dc5090a06142c20380a6805b001c01b806f00b6012401693f080b701bc02d826f000e00dc9f8805700c3110400a405b806e01bc02d86c927e2001c034843b00e6021c15e82e500c202ca043c06f000e015c15982de80e7098416280df29ae0e1c4ce405b800e01a401b843b049e09843808037000e01bc034843b049e098402b805b08820a7c39c80150db60d5411e406f800e01a432f800700d201cca0280370c2201ba039c5fb000e01a432f83a7096a00dc003806900df193c03740718a52149c015826104e201be11b849c8063193c018402d809e012415e82d5005901a631c863300ad00ce1618488805f013ca1d80ab2a11004e29783332481001e01980070856106401b802f002605849f34033806e004c003842b083200bc9f881ff00e201a4166806f0066114a038c2cb021e114c037c4ab095a0302034c0070856106401b802f002607fc1f182e72092094414c803308a6101c015836700e500ce6cf81a4805f004c00383e3006e093c01782cf05a20b240198069001635c42e084e100dd01a61f1822d07d6170420384e108a500ce01b800706ca10641f1842b002605840348ded050a00ca034c1611db500ce0758f34805f00dc003842b00260bbc7b98037000e1064215801305de126422980331fd63adc19780ef00e203a431c91eb051606940178d9f02c100ce0298013000e10ac20c803700d2058401993fd047a093c16882cf05921014037c00308a501a60298013000e))) (q (ReplayFast.packedGroup 6 0xa442f7884b104203f42f381ed038e481c8b687050b621a7c186803d00a203a418e861b22ba19fa002c001017a002c17e8005052245b434f804d1b3e0a4a002c001017a27c4423903b00160bf4012805c8003002c00080050ea20664008802115fe0074016802b02ee1b740748387000e0d3a008c001000a1d44037800f06e60f04007801b0db200542f788471092472440e80110f1a005c00a813d0076011400c80e700461a7c08e4019806e00ec02782dd0d3e355c02080328023005c02b4005801e0122000c0350002009c3a889f1109600440028afe802327c44258a9f002a004400c801d02ee007c058855500ea07d41b788888003009c3a889f11096003c0028aff00961b64001813f13e2212c54f8821002a004c3399483003e1a7c344841f00021382013c00f0036016c01a87510332019c0134035801e00d2013c78d00621b6200dc40d0005002e0218027001607cc0388047011e038c01f801a801701c402c8721001621344338db30071009e0078219004d010e38b80590086023a00dc8630071000600d8000808f011c000406187a6000202dc30f000101660d98000803f3d1c00f405789de000202ac0cb003d014e3ee800080a34b0c00f404d9eee007a025cca5003d0116262801e808741d4000403fa516000201cd619000100ce957801e805b264c00f402ba9da007a014d12b003d0096a43800080474de400f401da5a6007a00cc3f3003d005e238801e802b172c00f401385da0002008c4fb003d003627f801e80130f0c00040038002005c001813d004500162eb859123d603a400f800109f60dd4adf4003820204f4001815d000a0032001c10108ae0044121813d000600246cc848300da035424e824f0389002600080f7002a0bb400440118202011435c81a48007000417680030ea20404022869f00510036001875101aa033c0e083ef0056004c04f40038006003c09e40038046012c001800f043200fc1b98033004a01e431981330031000e00782190006040400f82c702ba03dc11f800d0072078c27d80110e725402004ce51003d000e01b801f001e086400e8003001a0022011c5fb004500760078219047e00740258032803b0074011c01f000213ec1768fe0803b003c31a801d026e0c8c9fb401d801e015200cd0c30089003e00b80008017084c00f4005803e13fc002400389f60012000c01f0176000c000809b001601f4b3e81c71b3e08bc011869f2612031a005c01f0002026c05d84ff0006086439095c700be01ec00e40038176007c00c800f0002026c11f800b000658b434f8f770085000e00f80e701fe000c0634019803e02ec007800101361c8400c8f2b194a571c063400f803e000404d80c9017613fc109884b104200b41b980f1063a45b40518f2b0d3e4a1c074800f018e4b0c3fa402d8176000404d87210e0a17940169291038e1a7c01e80439b3e031a01ec01f0426211c8e484ff1a2e44ac073841f0a7215e2016c01f0176000404d87210192058411f80191e5600b4063929100ce1a7c07492c329a900b60df83c10bca012c20680d723aa566c03b83e10b72020a014c01f09fe172c83685ee8047007c05d84ff0b963572000c01f0e9600b438d80bb0b96000403e805b00a620c2000c023014606ec01680bb0062031c000804b06e6178c064959b08be16c42de85c3058215e4136876d0e89000600f802d017600c406385cb0046028c2f4884d10ce00f403e8479021e08cc014800126e500f600f802d0176172cb2485e88063007c2e5847128f100b600f80bb0426212c410874b0df616140314023803e008c0e5800b017608fc27f85872776211c42591c920762a7c0168031007a1c6c6cd80c70ed203942e0840d253e10e2018c01f01ce03fc2a680c6805b007c05d84ff0b0e4eec4258a9f083e211c8e480bf018e10e402540298176007c2e5874b05e627d40d289528047007c011807d03961d2c05d85cb09fe161c9dd8857000a211c83f8029006200b410080e72b8900b6018804d0b62170401681a7034a0142014c07b004f04f401f402388f2017438d874b01a2031c00f949301ce1534414889324d5007e0148023003e009c02b803584660162013c01f00d201940e58035004e0e0407e90490ed216c418680e92b760184872831d07b24e7a01ac01f008601a402e80fd0b3e00d422f840d0b82115a021c069070202d200fc0690086072c00f823f00d601cc0ef406b8086007c0e5823f2992009c08e869f00e6435491d404380ca007c02b806b00c240fc4258821010a009c03f804303ba03a2042d03f108e005ca068e1f296a1a7c073813d009d01ae032802123d60c3a024c1bb0466012200bc2eb002e142c1bf802fa84e2134433884b104216142a986cb0e221c34344869f0dee1b74274874080373a0404c4017802e00bc03485031b3e01ec00d804787de45b403380190d3e03a48dd8574805f1c840348503003a571c03d4017802e0bac212808e802f00bc00b805d0ea2058400e807b2b8e023c0d295b0804701a4011801700ae011c00c806100d6212c410808500861a04074408580ca01fe1d6806701d1011e00b80272a9e009c032801700420184035884b10421d5c0d980e9008e007a000c00108a901ee000845280f3000404240778002116200ac001002901ce000807680e30004114406f8002) (q (ReplayFast.packedGroup 2 0xc04780090e3600141c180130006023c007805300c2038c040801a8003000411f800f00bd000e007800500060e0c2c687210026001c948400389c6000c03840078d3e1b2c431886b10ca47248798819104217c43888555087200a400d81f2800b000402a80bd002a002c17e800f000a006c149805d0062) (ReplayFast.packedGroup 0 0xa00040068383002600ba000c00100ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40550 : (runProg 6 (evenMask 217) (s40550,get4 s40550 0) p40550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h20 h22 h30 h56 h60 h64 h78 h84 h87 h91 h95 h112 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u60 (R u56 (R u20 Z2646 20) 56) 60)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s40550 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,Z7756,(R u1 Z3 1)⟩,⟨Z618,(R Z4757 u78 78),Z618,Z618⟩,⟨Z1756,(R Z5612 u112 112),Z1756,Z1756⟩,⟨(R u113 Z2506 113),Z6812,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3863,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1000 20),(R Z4915 u78 78),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u109 Z1925 109),Z5962,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2719 113),(R (R Z7067 u16 16) u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4138 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1276 u27 27),(R (R Z5068 u78 78) u112 112),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2064,(R Z6250 u16 16),Z2064,Z2064⟩,⟨(R u107 (R u91 Z3041 91) 107),(R Z7322 u16 16),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨Z470,Z4466,Z470,Z470⟩,⟨(R u60 Z1432 60),Z5259,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u43 Z2246 43),(R Z6490 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3353,(R Z7448 u52 52),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3672,(R Z7835 u52 52),(R u65 Z28 65)⟩,⟨(R Z748 u16 16),(R Z4800 u22 22),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1789 43),Z5710,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,Z6872,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z200 1),Z3984,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1078,(R Z4957 u22 22),Z1078,Z1078⟩,⟨Z1969,Z6006,Z1969,Z1969⟩,⟨(R u56 Z2789 56),(R Z7185 u16 16),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z365,(R (R Z4172 u78 78) u112 112),Z365,Z365⟩,⟨(R u30 Z1314 30),(R Z5121 u78 78),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6298,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R Z7345 u16 16) u95 95),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z505,Z4554,Z505,Z505⟩,⟨(R (R Z1513 u94 94) u95 95),Z5291,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u45 Z2309 45),(R Z6602 u95 95),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3420,(R Z7530 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z827 u78 78) u112 112),Z4851,(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨(R Z1861 u52 52),Z5742,(R Z1861 u52 52),(R Z1861 u52 52)⟩,⟨(R u113 Z2558 113),(R Z6928 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z258,Z4045,Z258,Z258⟩,⟨Z1144,Z5005,Z1144,Z1144⟩,⟨Z1995,Z6074,Z1995,Z1995⟩,⟨(R u56 Z2850 56),(R Z7252 u52 52),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z389,Z4252,Z389,Z389⟩,⟨Z1343,(R Z5157 u78 78),Z1343,Z1343⟩,⟨Z2204,Z6364,Z2204,Z2204⟩,⟨(R u126 (R Z3206 u94 94) 126),(R (R Z7371 u16 16) u95 95),(R u126 (R Z3206 u94 94) 126),(R u126 (R Z3206 u94 94) 126)⟩⟩,⟨⟨(R u107 Z551 107),Z4620,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1575,(R Z5458 u22 22),Z1575,Z1575⟩,⟨(R u109 Z2326 109),(R (R Z6688 u52 52) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3465,Z7633,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z931 u84 84),Z4876,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1883,(R Z5782 u112 112),Z1883,Z1883⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7015 u64 64) u95 95),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z297 u78 78),Z4081,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1197 87),(R Z5031 u112 112),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2048,Z6188,Z2048,Z2048⟩,⟨(R u60 Z2960 60),(R Z7305 u16 16),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z405,(R Z4368 u22 22),Z405,Z405⟩,⟨(R u91 Z1401 91),(R Z5212 u22 22),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u107 Z2228 107),Z6426,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3261 u95 95),(R Z7392 u16 16),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨Z599,(R Z4706 u112 112),Z599,Z599⟩,⟨(R (R Z1674 u94 94) u95 95),(R (R Z5489 u22 22) u112 112),(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6766 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3522,(R Z7673 u52 52),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,Z7763,(R u1 Z9 1)⟩,⟨(R u109 Z657 109),(R Z4761 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1771,Z5625,Z1771,Z1771⟩,⟨(R u113 Z2510 113),(R Z6828 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z176,Z3875,Z176,Z176⟩,⟨(R (R u20 Z1013 20) u52 52),Z4924,(R (R u20 Z1013 20) u52 52),(R (R u20 Z1013 20) u52 52)⟩,⟨Z1947,Z5974,Z1947,Z1947⟩,⟨Z2734,(R (R Z7151 u64 64) u95 95),Z2734,Z2734⟩⟩,⟨⟨(R u87 Z343 87),(R Z4148 u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u91 Z1283 91),(R (R Z5092 u22 22) u78 78),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u56 Z2068 56),(R (R Z6264 u16 16) u95 95),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u60 Z3056 60),(R (R Z7331 u16 16) u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z477,Z4514,Z477,Z477⟩,⟨(R u91 Z1445 91),(R Z5263 u112 112),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6514 u52 52),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3378,Z7468,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R Z7842 u64 64),(R u65 Z32 65)⟩,⟨Z772,(R Z4807 u22 22),Z772,Z772⟩,⟨(R u107 Z1815 107),Z5718,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2530 49),(R Z6885 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4005,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1122,(R Z4965 u22 22),Z1122,Z1122⟩,⟨Z1976,(R Z6012 u52 52),Z1976,Z1976⟩,⟨(R u56 Z2795 56),Z7192,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z375 u16 16),Z4209,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u30 Z1319 30),(R Z5139 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6320 u95 95),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 Z3143 109),(R Z7350 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z509,Z4560,Z509,Z509⟩,⟨(R Z1517 u94 94),Z5302,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2313 109),(R Z6618 u95 95),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3436,(R (R Z7560 u52 52) u64 64),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4858,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1866,Z5755,Z1866,Z1866⟩,⟨(R u113 Z2602 113),(R Z6963 u95 95),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4049 u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u87 Z1175 87),Z5012,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2020,Z6102,Z2020,Z2020⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7282 u64 64),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z393,(R Z4328 u22 22),Z393,Z393⟩,⟨Z1353,(R Z5164 u78 78),Z1353,Z1353⟩,⟨(R u43 Z2213 43),(R Z6384 u52 52),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7377 u16 16),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z4632 u112 112),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R (R Z1594 u23 23) u27 27),(R Z5465 u22 22),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u45 Z2330 45),(R Z6715 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3491,Z7646,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3830,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z936,Z4888,Z936,Z936⟩,⟨Z1887,(R Z5802 u112 112),Z1887,Z1887⟩,⟨Z2681,(R Z7022 u52 52),Z2681,Z2681⟩⟩,⟨⟨Z302,Z4088,Z302,Z302⟩,⟨Z1201,Z5041,Z1201,Z1201⟩,⟨(R u56 Z2052 56),(R Z6204 u95 95),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u126 Z2979 126),(R Z7309 u16 16),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z429,Z4428,Z429,Z429⟩,⟨(R u91 Z1410 91),(R Z5216 u22 22),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u107 Z2233 107),Z6442,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),(R Z7406 u52 52),(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩,⟨⟨Z605,(R Z4736 u22 22),Z605,Z605⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5502 u22 22) u112 112),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2456 u64 64),(R (R Z6771 u16 16) u95 95),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3555,(R Z7680 u52 52),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R (R (R Z7811 u52 52) u64 64) u95 95),(R u65 Z20 65)⟩,⟨(R u109 Z664 109),(R Z4769 u22 22),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1775,Z5632,Z1775,Z1775⟩,⟨(R u113 Z2514 113),(R Z6843 u52 52),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z185,Z3883,Z185,Z185⟩,⟨(R (R Z1065 u22 22) u23 23),Z4929,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1956,Z5984,Z1956,Z1956⟩,⟨(R u126 Z2769 126),(R Z7173 u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z348,(R Z4156 u78 78),Z348,Z348⟩,⟨(R u91 Z1292 91),(R (R Z5096 u22 22) u78 78),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2082,(R (R Z6274 u16 16) u52 52),Z2082,Z2082⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),(R Z7336 u16 16),(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨Z484,Z4524,Z484,Z484⟩,⟨(R u30 Z1467 30),Z5270,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2272 107),(R Z6538 u95 95),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3394,(R Z7478 u64 64),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z776 u95 95),Z4828,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u107 Z1828 107),Z5725,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2550 113),(R Z6912 u52 52),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4010,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1128,Z4983,Z1128,Z1128⟩,⟨Z1985,(R Z6028 u64 64),Z1985,Z1985⟩,⟨(R u87 Z2829 87),(R Z7201 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z380,Z4216,Z380,Z380⟩,⟨(R u30 Z1325 30),(R (R Z5143 u78 78) u112 112),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2177,(R Z6332 u52 52),Z2177,Z2177⟩,⟨(R u109 Z3151 109),(R Z7355 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u43 Z519 43),Z4568,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u30 Z1525 30),(R Z5434 u22 22),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u109 Z2317 109),(R Z6652 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3452,(R Z7592 u52 52),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4862,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1874,Z5762,Z1874,Z1874⟩,⟨(R u113 Z2612 113),(R Z6981 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z277,Z4056,Z277,Z277⟩,⟨(R u87 Z1181 87),(R Z5016 u112 112),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2032,Z6118,Z2032,Z2032⟩,⟨(R u49 Z2902 49),(R Z7293 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z397,(R Z4344 u22 22),Z397,Z397⟩,⟨(R Z1358 u94 94),(R Z5171 u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2218 43),(R Z6398 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z3234 u64 64),(R Z7384 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4656 u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u30 Z1636 30),(R Z5472 u22 22),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 Z2336 45),(R Z6726 u52 52),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3498,(R Z7651 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3847,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z981 87),(R Z4904 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u45 Z1892 45),(R Z5818 u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2693 49),(R Z7029 u52 52),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z318,(R Z4104 u112 112),Z318,Z318⟩,⟨(R u56 Z1221 56),(R (R Z5058 u22 22) u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2056,Z6218,Z2056,Z2056⟩,⟨(R u126 Z2991 126),(R Z7314 u16 16),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4432,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1424 20),Z5237,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u107 Z2237 107),Z6456,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3322,Z7428,Z3322,Z3322⟩⟩,⟨⟨Z609,Z4743,Z609,Z609⟩,⟨Z1731,Z5601,Z1731,Z1731⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6776 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3591,(R (R Z7711 u64 64) u95 95),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3658,(R (R Z7826 u52 52) u64 64),(R u65 Z24 65)⟩,⟨Z724,Z4777,Z724,Z724⟩,⟨Z1780,Z5642,Z1780,Z1780⟩,⟨(R u113 Z2518 113),Z6863,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3946,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u87 Z1071 87),Z4936,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1964,(R Z5998 u95 95),Z1964,Z1964⟩,⟨Z2779,(R Z7178 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z357,(R Z4164 u78 78),Z357,Z357⟩,⟨Z1307,(R Z5117 u78 78),Z1307,Z1307⟩,⟨(R (R Z2099 u112 112) u120 120),(R (R Z6290 u16 16) u64 64),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨(R u45 Z3119 45),(R Z7340 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z495,(R Z4534 u112 112),Z495,Z495⟩,⟨Z1477,Z5279,Z1477,Z1477⟩,⟨(R u45 Z2300 45),(R Z6552 u52 52),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3412,(R Z7488 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z820,(R Z4833 u112 112),Z820,Z820⟩,⟨Z1841,Z5732,Z1841,Z1841⟩,⟨(R u113 Z2554 113),(R Z6921 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4028,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1137,Z4990,Z1137,Z1137⟩,⟨Z1991,Z6056,Z1991,Z1991⟩,⟨(R u87 Z2833 87),Z7238,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z385,Z4230,Z385,Z385⟩,⟨Z1336,(R Z5150 u78 78),Z1336,Z1336⟩,⟨Z2199,(R Z6348 u64 64),Z2199,Z2199⟩,⟨(R u126 Z3195 126),(R Z7359 u16 16),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4572 u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R u30 Z1542 30) u62 62),(R (R Z5438 u22 22) u112 112),(R (R u30 Z1542 30) u62 62),(R (R u30 Z1542 30) u62 62)⟩,⟨(R u109 Z2322 109),(R Z6672 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3460,(R Z7617 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z926,Z4869,Z926,Z926⟩,⟨Z1878,(R Z5769 u112 112),Z1878,Z1878⟩,⟨(R u113 Z2617 113),Z6995,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z289,Z4077,Z289,Z289⟩,⟨(R u87 Z1190 87),(R Z5024 u112 112),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2043,Z6174,Z2043,Z2043⟩,⟨(R u113 Z2937 113),(R Z7301 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z401,(R (R Z4350 u22 22) u112 112),Z401,Z401⟩,⟨(R u91 Z1390 91),(R Z5182 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u43 Z2224 43),Z6406,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3238,(R (R Z7388 u16 16) u52 52),Z3238,Z3238⟩⟩,⟨⟨(R Z591 u16 16),Z4689,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1670,(R Z5482 u22 22),Z1670,Z1670⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z6748 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3510,(R (R Z7666 u64 64) u95 95),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3859,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u20 Z992 20),(R Z4911 u78 78),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u45 Z1905 45),(R Z5838 u112 112),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2712 113),(R Z7056 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4122 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1241,(R Z5064 u78 78),Z1241,Z1241⟩,⟨Z2060,(R Z6238 u16 16),Z2060,Z2060⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7318 u16 16),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨Z460,Z4444,Z460,Z460⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5241,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u107 Z2241 107),Z6470,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3327,Z7438,Z3327,Z3327⟩⟩,⟨⟨Z614,Z4750,Z614,Z614⟩,⟨Z1748,Z5608,Z1748,Z1748⟩,⟨(R u49 Z2495 49),(R Z6792 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3610,(R Z7749 u52 52),Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R Z7758 u64 64),(R u1 Z4 1)⟩,⟨(R u45 Z622 45),(R Z4758 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1768,Z5616,Z1768,Z1768⟩,⟨(R u113 Z2507 113),Z6819,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z163,Z3864,Z163,Z163⟩,⟨(R u20 Z1001 20),(R (R Z4916 u78 78) u112 112),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u109 Z1931 109),(R Z5966 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),Z7112,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4140 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1278 u27 27),(R Z5072 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u56 Z2065 56),(R Z6252 u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u107 Z3042 107),(R (R Z7324 u16 16) u95 95),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z471,Z4467,Z471,Z471⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5260,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u43 Z2247 43),(R Z6492 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3372,Z7451,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,(R (R Z7836 u52 52) u64 64),(R u65 Z29 65)⟩,⟨(R Z749 u16 16),(R Z4802 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1792 43),Z5711,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2527 49),(R Z6873 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z201 1),(R Z3992 u22 22),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1082 87),(R Z4959 u22 22),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1970,Z6007,Z1970,Z1970⟩,⟨(R u56 Z2790 56),(R Z7186 u16 16),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z366,(R Z4186 u78 78),Z366,Z366⟩,⟨Z1316,(R (R Z5122 u78 78) u112 112),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6304,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7347 u16 16),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z506 u78 78),Z4555,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1514 u94 94) u95 95),Z5292,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u45 Z2310 45),(R Z6604 u95 95),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3432,(R Z7552 u52 52),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z829 u78 78) u112 112),Z4852,(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨(R Z1862 u52 52),(R Z5746 u112 112),(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨Z2574,(R Z6930 u16 16),Z2574,Z2574⟩⟩,⟨⟨Z262,Z4046,Z262,Z262⟩,⟨(R Z1145 u94 94),Z5006,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2006,Z6090,Z2006,Z2006⟩,⟨(R u56 Z2856 56),Z7255,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z390,(R Z4317 u22 22),Z390,Z390⟩,⟨Z1347,(R Z5158 u78 78),Z1347,Z1347⟩,⟨Z2205,Z6374,Z2205,Z2205⟩,⟨(R u126 (R Z3207 u94 94) 126),(R (R (R Z7372 u16 16) u52 52) u95 95),(R u126 (R Z3207 u94 94) 126),(R u126 (R Z3207 u94 94) 126)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4624,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1576,(R (R Z5459 u22 22) u112 112),Z1576,Z1576⟩,⟨(R u109 Z2327 109),Z6694,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3467,Z7637,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3826,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z932 u84 84),(R Z4878 u112 112),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1884,Z5789,Z1884,Z1884⟩,⟨(R (R Z2678 u84 84) u124 124),Z7016,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z298 u78 78),Z4082,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R u87 Z1198 87) u95 95),Z5035,(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z2049,Z6190,Z2049,Z2049⟩,⟨(R u60 Z2962 60),(R (R Z7306 u16 16) u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4425,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u91 Z1407 91) u95 95),(R Z5213 u22 22),(R (R u91 Z1407 91) u95 95),(R (R u91 Z1407 91) u95 95)⟩,⟨(R u107 Z2229 107),(R Z6430 u52 52),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3262 u95 95),(R (R Z7394 u16 16) u64 64),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨Z602,(R Z4708 u112 112),Z602,Z602⟩,⟨(R (R Z1675 u94 94) u95 95),(R Z5493 u22 22),(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6767 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3524,(R Z7677 u64 64),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R Z7768 u64 64),(R u1 Z12 1)⟩,⟨(R u109 Z659 109),(R Z4762 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1772,Z5626,Z1772,Z1772⟩,⟨(R u113 Z2511 113),Z6833,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z178,Z3880,Z178,Z178⟩,⟨Z1042,Z4926,Z1042,Z1042⟩,⟨Z1950,Z5976,Z1950,Z1950⟩,⟨(R u56 Z2737 56),(R Z7158 u52 52),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z344,(R Z4150 u78 78),Z344,Z344⟩,⟨(R u91 Z1284 91),(R (R Z5093 u22 22) u78 78),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u56 Z2069 56),(R Z6266 u16 16),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R Z7332 u16 16),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨Z478,Z4516,Z478,Z478⟩,⟨Z1451,Z5267,Z1451,Z1451⟩,⟨(R u43 Z2251 43),Z6522,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3380,(R Z7474 u52 52),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,(R Z7843 u52 52),(R u65 Z34 65)⟩,⟨(R Z773 u95 95),(R (R Z4808 u22 22) u112 112),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R u107 Z1818 107),Z5719,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2531 49),Z6889,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4006,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1124,Z4980,Z1124,Z1124⟩,⟨Z1981,Z6014,Z1981,Z1981⟩,⟨Z2804,Z7196,Z2804,Z2804⟩⟩,⟨⟨(R Z377 u16 16),Z4210,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u30 Z1320 30),(R Z5140 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2155,Z6322,Z2155,Z2155⟩,⟨(R u109 Z3145 109),(R Z7351 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z510 u78 78),Z4564,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1518 u95 95),(R Z5306 u112 112),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u109 Z2314 109),(R Z6622 u95 95),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3437,Z7572,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4859,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1867,(R Z5756 u112 112),Z1867,Z1867⟩,⟨(R u113 Z2603 113),(R Z6966 u52 52),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4050 u78 78),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u87 Z1177 87),Z5013,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2021,(R Z6106 u16 16),Z2021,Z2021⟩,⟨(R (R u56 (R Z2865 u52 52) 56) u64 64),(R Z7285 u52 52),(R (R u56 (R Z2865 u52 52) 56) u64 64),(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩⟩,⟨⟨Z394,(R Z4329 u22 22),Z394,Z394⟩,⟨(R Z1354 u94 94),(R Z5165 u78 78),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u43 Z2214 43),Z6386,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3211,(R (R Z7378 u16 16) u52 52),Z3211,Z3211⟩⟩,⟨⟨Z565,Z4645,Z565,Z565⟩,⟨Z1625,(R Z5466 u22 22),Z1625,Z1625⟩,⟨(R u45 Z2331 45),Z6719,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3493,(R Z7647 u52 52),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3831,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z962 u23 23) u27 27),(R Z4889 u112 112),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1888,Z5806,Z1888,Z1888⟩,⟨(R u49 Z2682 49),(R Z7026 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z305,Z4096,Z305,Z305⟩,⟨(R u20 Z1218 20),(R Z5042 u112 112),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2053,Z6206,Z2053,Z2053⟩,⟨Z2982,(R Z7310 u16 16),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z434 65),Z4429,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u91 Z1411 91) u95 95),(R (R Z5217 u22 22) u112 112),(R (R u91 Z1411 91) u95 95),(R (R u91 Z1411 91) u95 95)⟩,⟨(R u107 Z2234 107),(R Z6446 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3317,(R Z7410 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z606,Z4738,Z606,Z606⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5598,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2457 u16 16),(R Z6773 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3557,(R (R Z7681 u52 52) u64 64),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3652,(R (R Z7814 u64 64) u95 95),(R u65 Z21 65)⟩,⟨(R Z665 u78 78),Z4771,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1777,(R Z5633 u112 112),Z1777,Z1777⟩,⟨(R u113 Z2515 113),(R Z6847 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3884,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1067 u22 22),Z4930,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1959,Z5986,Z1959,Z1959⟩,⟨Z2770,(R Z7174 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z353,(R Z4158 u78 78),Z353,Z353⟩,⟨(R u91 Z1293 91),(R (R (R Z5097 u22 22) u78 78) u112 112),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2088,(R (R Z6276 u16 16) u52 52),Z2088,Z2088⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),(R Z7337 u16 16),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨Z485,Z4528,Z485,Z485⟩,⟨(R u30 Z1468 30),Z5271,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2277 107),(R Z6540 u95 95),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3395,(R Z7480 u52 52),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3712,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z808,Z4830,Z808,Z808⟩,⟨(R u107 Z1830 107),Z5726,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2551 113),(R Z6917 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4012,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,Z4984,Z1131,Z1131⟩,⟨Z1986,Z6034,Z1986,Z1986⟩,⟨Z2830,(R Z7226 u64 64),Z2830,Z2830⟩⟩,⟨⟨Z381,Z4220,Z381,Z381⟩,⟨(R u30 Z1326 30),(R Z5147 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2178,Z6334,Z2178,Z2178⟩,⟨(R u126 Z3185 126),(R Z7356 u16 16),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4569 u112 112),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u30 Z1531 30),(R Z5435 u22 22),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u109 Z2319 109),(R Z6654 u52 52),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3454,(R (R Z7607 u52 52) u95 95),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4863 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1875,(R Z5763 u112 112),Z1875,Z1875⟩,⟨(R u113 Z2613 113),(R Z6987 u52 52),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z283,Z4069,Z283,Z283⟩,⟨(R u87 Z1184 87),Z5020,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2034,Z6130,Z2034,Z2034⟩,⟨(R u113 Z2921 113),(R Z7295 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z398,(R Z4346 u22 22),Z398,Z398⟩,⟨(R Z1359 u94 94),(R Z5172 u78 78),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2221 43),(R Z6400 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z3235 u64 64),(R Z7385 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4672,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5475 u22 22),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2338 45),(R Z6732 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3500,(R Z7660 u95 95),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z139,Z3848,Z139,Z139⟩,⟨(R u91 Z982 91),(R (R Z4906 u22 22) u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u45 Z1898 45),(R Z5823 u112 112),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2694 49),(R (R Z7030 u52 52) u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z323 u23 23),Z4117,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1229 87),(R Z5060 u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u56 Z2057 56),Z6222,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2992,(R (R Z7315 u16 16) u52 52),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z449 65),Z4434,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1425,Z5238,Z1425,Z1425⟩,⟨(R u107 Z2238 107),(R Z6462 u95 95),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3324,(R Z7429 u52 52),Z3324,Z3324⟩⟩,⟨⟨Z610,Z4744,Z610,Z610⟩,⟨Z1742,Z5602,Z1742,Z1742⟩,⟨(R u49 Z2491 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3598,(R Z7718 u52 52),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3660,(R Z7831 u64 64),(R u65 Z25 65)⟩,⟨Z741,Z4778,Z741,Z741⟩,⟨Z1781,(R Z5646 u112 112),Z1781,Z1781⟩,⟨(R u113 Z2519 113),(R Z6869 u52 52),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3976,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u87 Z1072 87),(R Z4953 u22 22),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1965,(R Z6000 u95 95),Z1965,Z1965⟩,⟨(R u126 Z2780 126),(R (R Z7180 u16 16) u95 95),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z359,(R Z4166 u78 78),Z359,Z359⟩,⟨(R u30 Z1308 30),(R Z5118 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R (R Z2100 u112 112) u120 120),(R (R Z6292 u16 16) u64 64),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨(R u45 Z3121 45),(R Z7341 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z499,(R Z4536 u112 112),Z499,Z499⟩,⟨Z1492,Z5284,Z1492,Z1492⟩,⟨(R u45 Z2301 45),Z6554,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3415,(R Z7507 u52 52),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z824 u78 78),Z4837,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1850,(R Z5733 u112 112),Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R Z6925 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z244,(R Z4029 u112 112),Z244,Z244⟩,⟨Z1140,Z5002,Z1140,Z1140⟩,⟨Z1992,Z6062,Z1992,Z1992⟩,⟨(R Z2834 u120 120),Z7242,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z386,Z4232,Z386,Z386⟩,⟨Z1337,(R Z5151 u78 78),Z1337,Z1337⟩,⟨Z2201,Z6350,Z2201,Z2201⟩,⟨(R u126 Z3196 126),(R Z7360 u16 16),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4588,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R u30 (R Z1543 u22 22) 30) u62 62),(R Z5442 u22 22),(R (R u30 (R Z1543 u22 22) 30) u62 62),(R (R u30 (R Z1543 u22 22) 30) u62 62)⟩,⟨(R u109 Z2323 109),(R Z6677 u52 52),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3462,(R Z7618 u52 52),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z927,Z4870,Z927,Z927⟩,⟨Z1879,Z5773,Z1879,Z1879⟩,⟨Z2626,(R Z6996 u52 52),Z2626,Z2626⟩⟩,⟨⟨Z292,Z4078,Z292,Z292⟩,⟨(R u87 Z1193 87),Z5028,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2044,Z6178,Z2044,Z2044⟩,⟨Z2942,(R (R Z7302 u16 16) u52 52),Z2942,Z2942⟩⟩,⟨⟨Z402,(R (R Z4351 u22 22) u112 112),Z402,Z402⟩,⟨(R u91 Z1394 91),(R (R Z5186 u78 78) u112 112),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨(R u43 Z2225 43),Z6410,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3239,(R (R Z7389 u16 16) u52 52),Z3239,Z3239⟩⟩,⟨⟨Z593,Z4690,Z593,Z593⟩,⟨Z1671,(R (R Z5483 u22 22) u112 112),Z1671,Z1671⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6758,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3517,Z7667,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3860,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z994 20),(R Z4912 u78 78),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1913,Z5842,Z1913,Z1913⟩,⟨(R u113 Z2713 113),(R Z7057 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z333,(R Z4124 u78 78),Z333,Z333⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5065 u78 78),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u56 Z2061 56),(R Z6242 u16 16),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R Z7319 u16 16) u64 64),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨Z465,Z4448,Z465,Z465⟩,⟨(R u60 Z1429 60),(R Z5242 u112 112),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u43 Z2243 43),(R Z6476 u52 52),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3328,Z7442,Z3328,Z3328⟩⟩,⟨⟨Z615,(R Z4751 u78 78),Z615,Z615⟩,⟨Z1749,Z5609,Z1749,Z1749⟩,⟨(R u49 Z2496 49),Z6800,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3612,Z7750,Z3612,Z3612⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R Z7760 u52 52),(R u1 Z5 1)⟩,⟨(R u45 Z628 45),(R Z4759 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1769,(R Z5620 u112 112),Z1769,Z1769⟩,⟨(R u113 Z2508 113),Z6823,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z172,Z3866,Z172,Z172⟩,⟨(R u20 Z1003 20),(R Z4920 u78 78),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1939,Z5970,Z1939,Z1939⟩,⟨(R u113 Z2726 113),(R Z7113 u52 52),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z341,(R Z4145 u78 78),Z341,Z341⟩,⟨Z1279,(R (R Z5089 u22 22) u78 78),Z1279,Z1279⟩,⟨(R u56 Z2066 56),(R Z6254 u16 16),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z7326 u16 16),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨Z472,Z4468,Z472,Z472⟩,⟨(R u91 Z1440 91),Z5261,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6494,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3375,(R Z7452 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3682,(R Z7839 u64 64),(R u65 Z30 65)⟩,⟨Z751,(R Z4803 u22 22),Z751,Z751⟩,⟨(R u43 Z1793 43),(R Z5712 u112 112),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2528 49),(R Z6875 u52 52),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3998,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1083 87),(R Z4960 u22 22),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1973,Z6008,Z1973,Z1973⟩,⟨(R u56 Z2792 56),(R (R Z7187 u16 16) u64 64),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z369,(R Z4188 u78 78),Z369,Z369⟩,⟨Z1317,(R Z5126 u78 78),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6312,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7348 u16 16) u52 52),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z507 u78 78),Z4556,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1515 u94 94) u95 95),(R Z5293 u112 112),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u45 Z2311 45),(R (R Z6610 u52 52) u95 95),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3433,(R Z7556 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4853,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1863 u52 52),Z5753,(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨Z2575,(R (R Z6931 u16 16) u64 64),Z2575,Z2575⟩⟩,⟨⟨(R Z268 u22 22),Z4047,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1146 u94 94),(R Z5007 u112 112),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2017,Z6094,Z2017,Z2017⟩,⟨(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R Z7271 u64 64) u95 95),(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R u56 (R Z2861 u52 52) 56) u64 64)⟩⟩,⟨⟨Z391,(R Z4319 u22 22),Z391,Z391⟩,⟨Z1348,(R Z5159 u78 78),Z1348,Z1348⟩,⟨Z2206,Z6378,Z2206,Z2206⟩,⟨(R u126 (R Z3208 u94 94) 126),(R (R Z7375 u16 16) u95 95),(R u126 (R Z3208 u94 94) 126),(R u126 (R Z3208 u94 94) 126)⟩⟩,⟨⟨(R u107 Z556 107),Z4626,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1582,(R Z5463 u22 22),Z1582,Z1582⟩,⟨(R u109 Z2328 109),(R Z6708 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3488,(R Z7638 u52 52),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3828,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z933 u84 84),Z4882,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1885,(R Z5791 u112 112),Z1885,Z1885⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7017 u52 52),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z299 u78 78),Z4083,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R u87 Z1199 87) u95 95),Z5036,(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨Z2050,Z6194,Z2050,Z2050⟩,⟨(R Z2971 u62 62),(R Z7307 u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u1 Z411 1),Z4426,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u91 Z1408 91) u95 95),(R Z5214 u22 22),(R (R u91 Z1408 91) u95 95),(R (R u91 Z1408 91) u95 95)⟩,⟨(R u107 Z2230 107),Z6434,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3263 u95 95),(R Z7395 u16 16),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z603,(R Z4733 u78 78),Z603,Z603⟩,⟨Z1678,(R (R Z5494 u22 22) u112 112),Z1678,Z1678⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6768 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3525,(R Z7678 u52 52),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R (R Z7803 u52 52) u95 95),(R u1 Z18 1)⟩,⟨(R u109 Z660 109),(R (R Z4763 u78 78) u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1773,(R Z5627 u112 112),Z1773,Z1773⟩,⟨(R u113 Z2512 113),(R Z6838 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z180,Z3881,Z180,Z180⟩,⟨(R (R Z1063 u22 22) u23 23),Z4927,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1953,Z5978,Z1953,Z1953⟩,⟨(R (R Z2759 u22 22) u62 62),(R (R Z7166 u52 52) u64 64),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4152 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1286,(R (R Z5094 u22 22) u78 78),Z1286,Z1286⟩,⟨Z2076,(R Z6270 u16 16),Z2076,Z2076⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R Z7333 u16 16),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨Z480,Z4518,Z480,Z480⟩,⟨(R (R Z1465 u84 84) u124 124),Z5268,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6530 u64 64),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3385,Z7475,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3688,(R (R Z7845 u52 52) u64 64),Z35⟩,⟨(R Z774 u95 95),(R Z4812 u22 22),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u107 Z1819 107),(R Z5720 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2532 49),Z6895,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4007,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1125,Z4981,Z1125,Z1125⟩,⟨Z1982,Z6022,Z1982,Z1982⟩,⟨Z2827,(R Z7197 u52 52),Z2827,Z2827⟩⟩,⟨⟨(R Z378 u16 16),Z4212,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1321,(R Z5141 u78 78),Z1321,Z1321⟩,⟨Z2175,Z6326,Z2175,Z2175⟩,⟨(R u109 Z3147 109),(R (R Z7352 u16 16) u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z511 u78 78),Z4565,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u30 Z1520 30),(R Z5432 u22 22),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u109 Z2315 109),(R Z6624 u95 95),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3439,(R Z7573 u52 52),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4860,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1869,Z5760,Z1869,Z1869⟩,⟨(R u113 Z2604 113),Z6976,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4051 u78 78),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u87 Z1178 87),Z5014,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2022,(R Z6108 u16 16),Z2022,Z2022⟩,⟨(R (R u56 (R Z2866 u52 52) 56) u64 64),(R (R Z7286 u52 52) u64 64),(R (R u56 (R Z2866 u52 52) 56) u64 64),(R (R u56 (R Z2866 u52 52) 56) u64 64)⟩⟩,⟨⟨Z395,(R Z4330 u22 22),Z395,Z395⟩,⟨(R Z1355 u94 94),(R Z5166 u78 78),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2216 43),Z6390,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3224,(R (R Z7382 u16 16) u64 64),Z3224,Z3224⟩⟩,⟨⟨Z573,Z4648,Z573,Z573⟩,⟨(R u30 Z1626 30),(R Z5467 u22 22),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u45 Z2333 45),Z6720,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3495,Z7648,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 (R u87 Z979 87) 91),Z4893,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1889,(R Z5810 u112 112),Z1889,Z1889⟩,⟨(R u49 Z2688 49),(R Z7027 u52 52),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z309,Z4098,Z309,Z309⟩,⟨(R u56 (R u20 Z1219 20) 56),Z5046,(R u56 (R u20 Z1219 20) 56),(R u56 (R u20 Z1219 20) 56)⟩,⟨Z2054,Z6210,Z2054,Z2054⟩,⟨(R u126 Z2989 126),(R (R Z7312 u16 16) u95 95),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4430,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u91 Z1412 91) u95 95),(R Z5221 u22 22),(R (R u91 Z1412 91) u95 95),(R (R u91 Z1412 91) u95 95)⟩,⟨(R u107 Z2235 107),Z6450,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3318,(R Z7422 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z607,Z4740,Z607,Z607⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5599,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6774 u16 16) u52 52),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3559,(R Z7692 u52 52),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3654,(R (R Z7816 u64 64) u95 95),(R u65 Z22 65)⟩,⟨(R u30 Z688 30),Z4773,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1778,Z5637,Z1778,Z1778⟩,⟨(R u113 Z2516 113),(R Z6857 u95 95),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z189,Z3885,Z189,Z189⟩,⟨(R Z1068 u23 23),Z4931,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1961,Z5990,Z1961,Z1961⟩,⟨(R u126 Z2777 126),(R Z7176 u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z354,(R Z4160 u78 78),Z354,Z354⟩,⟨(R u91 Z1296 91),(R (R Z5101 u22 22) u78 78),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R (R Z2096 u112 112) u120 120),(R Z6278 u16 16),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z3105,(R (R Z7338 u16 16) u52 52),Z3105,Z3105⟩⟩,⟨⟨Z488,Z4530,Z488,Z488⟩,⟨(R u30 Z1470 30),(R Z5272 u112 112),(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R (R Z2294 u112 112) u124 124),Z6542,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3399,(R Z7481 u52 52),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z809,Z4831,Z809,Z809⟩,⟨Z1833,(R Z5727 u112 112),Z1833,Z1833⟩,⟨(R u113 Z2552 113),(R Z6918 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4024,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1133,Z4985,Z1133,Z1133⟩,⟨Z1988,Z6046,Z1988,Z1988⟩,⟨(R u87 Z2831 87),Z7228,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z383,Z4221,Z383,Z383⟩,⟨Z1327,(R Z5148 u78 78),Z1327,Z1327⟩,⟨Z2195,Z6338,Z2195,Z2195⟩,⟨(R u126 Z3186 126),(R (R Z7357 u16 16) u52 52),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4570 u112 112),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u30 (R Z1540 u22 22) 30),(R Z5436 u22 22),(R u30 (R Z1540 u22 22) 30),(R u30 (R Z1540 u22 22) 30)⟩,⟨(R u109 Z2320 109),Z6662,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3455,(R (R Z7611 u64 64) u95 95),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z883,Z4867,Z883,Z883⟩,⟨Z1876,Z5767,Z1876,Z1876⟩,⟨(R u113 Z2614 113),(R Z6991 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z285,Z4071,Z285,Z285⟩,⟨(R u87 Z1186 87),Z5022,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2038,Z6158,Z2038,Z2038⟩,⟨(R u113 Z2924 113),(R Z7296 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z399,(R Z4348 u22 22),Z399,Z399⟩,⟨(R u91 Z1388 91),(R (R Z5173 u78 78) u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u43 Z2222 43),Z6402,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3236 u64 64),(R Z7386 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4674 u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1668,(R (R Z5476 u22 22) u112 112),Z1668,Z1668⟩,⟨(R u109 Z2360 109),Z6736,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3501,(R (R Z7662 u52 52) u95 95),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨(R u20 Z990 20),(R Z4908 u78 78),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u45 Z1899 45),Z5827,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2700 49),(R Z7035 u64 64),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u87 Z329 87),Z4119,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1230 87),(R Z5062 u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2058,Z6226,Z2058,Z2058⟩,⟨(R Z2996 u124 124),(R Z7316 u16 16),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z455,Z4436,Z455,Z455⟩,⟨(R u60 Z1426 60),Z5239,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 Z2239 107),(R Z6464 u95 95),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3325,(R Z7433 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z612,Z4745,Z612,Z612⟩,⟨Z1745,(R Z5603 u112 112),Z1745,Z1745⟩,⟨(R u49 Z2492 49),Z6787,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3601,(R Z7732 u64 64),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R Z7833 u52 52),(R u65 Z26 65)⟩,⟨(R Z746 u16 16),(R Z4779 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1782,Z5708,Z1782,Z1782⟩,⟨(R u113 Z2520 113),Z6870,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z193 u84 84),(R Z3980 u78 78),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1076,(R Z4955 u22 22),Z1076,Z1076⟩,⟨Z1966,Z6002,Z1966,Z1966⟩,⟨(R Z2783 u120 120),(R Z7182 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z360,(R Z4168 u78 78),Z360,Z360⟩,⟨(R u30 Z1312 30),(R Z5119 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R (R Z2101 u112 112) u120 120),Z6294,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨(R u45 Z3124 45),(R (R Z7342 u16 16) u64 64),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z500,Z4552,Z500,Z500⟩,⟨Z1509,Z5286,Z1509,Z1509⟩,⟨(R u45 Z2306 45),Z6558,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3417,(R Z7511 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z825 u78 78) u112 112),Z4849,(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨(R Z1858 u52 52),Z5737,(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨(R u113 Z2556 113),(R Z6926 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,(R Z4031 u112 112),Z247,Z247⟩,⟨(R Z1142 u94 94),Z5003,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1993,(R Z6070 u95 95),Z1993,Z1993⟩,⟨(R u56 Z2843 56),(R Z7247 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z387,(R Z4234 u112 112),Z387,Z387⟩,⟨Z1341,(R (R Z5152 u78 78) u112 112),Z1341,Z1341⟩,⟨Z2202,Z6356,Z2202,Z2202⟩,⟨(R u126 Z3198 126),(R (R Z7361 u16 16) u64 64),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u107 Z547 107),Z4596,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R u30 (R Z1544 u22 22) 30) u62 62),(R Z5454 u22 22),(R (R u30 (R Z1544 u22 22) 30) u62 62),(R (R u30 (R Z1544 u22 22) 30) u62 62)⟩,⟨(R u109 Z2324 109),(R Z6682 u52 52),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3463,(R Z7622 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z929,(R Z4871 u112 112),Z929,Z929⟩,⟨Z1880,(R Z5774 u112 112),Z1880,Z1880⟩,⟨(R (R Z2675 u120 120) u124 124),Z6997,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z294 u78 78),Z4079,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R u87 Z1195 87) u95 95),Z5029,(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨Z2046,Z6182,Z2046,Z2046⟩,⟨Z2946,(R Z7303 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z403,(R (R Z4352 u22 22) u112 112),Z403,Z403⟩,⟨(R u91 Z1395 91),(R Z5209 u22 22),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u107 Z2226 107),(R Z6418 u95 95),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3242,(R (R Z7390 u16 16) u52 52),Z3242,Z3242⟩⟩,⟨⟨Z594,Z4691,Z594,Z594⟩,⟨(R (R Z1672 u94 94) u95 95),(R Z5487 u22 22),(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6764 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3519,(R Z7668 u52 52),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z159,Z3861,Z159,Z159⟩,⟨(R u20 Z995 20),(R Z4913 u78 78),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u109 Z1918 109),(R Z5856 u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2714 113),(R Z7062 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z4130 u22 22) u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1254,(R Z5066 u78 78),Z1254,Z1254⟩,⟨Z2062,(R Z6246 u16 16),Z2062,Z2062⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7320 u16 16),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨Z466,(R Z4452 u112 112),Z466,Z466⟩,⟨(R u20 Z1430 20),Z5246,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u43 Z2244 43),Z6480,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3337,(R Z7443 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z616,(R (R Z4753 u22 22) u78 78),Z616,Z616⟩,⟨Z1754,Z5610,Z1754,Z1754⟩,⟨(R u49 Z2499 49),(R Z6801 u52 52),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3613,(R Z7754 u52 52),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R (R Z7762 u52 52) u64 64),(R u1 Z8 1)⟩,⟨(R u45 Z634 45),(R Z4760 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1770,Z5624,Z1770,Z1770⟩,⟨(R u113 Z2509 113),(R Z6824 u52 52),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z174,Z3868,Z174,Z174⟩,⟨(R u20 Z1006 20),(R Z4922 u22 22),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1943,Z5972,Z1943,Z1943⟩,⟨Z2731,(R Z7127 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u87 Z342 87),(R Z4146 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u91 Z1281 91),(R (R Z5091 u22 22) u78 78),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2067,(R (R Z6262 u16 16) u95 95),Z2067,Z2067⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R Z7327 u16 16) u52 52),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨Z475,Z4513,Z475,Z475⟩,⟨(R u91 Z1442 91),Z5262,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u43 Z2249 43),(R Z6502 u95 95),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3376,(R (R Z7467 u64 64) u95 95),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3683,(R Z7841 u64 64),(R u65 Z31 65)⟩,⟨Z752,(R Z4805 u22 22),Z752,Z752⟩,⟨(R u43 Z1801 43),Z5716,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2529 49),(R (R Z6877 u52 52) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4000,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1093,(R (R Z4961 u22 22) u112 112),Z1093,Z1093⟩,⟨Z1975,(R Z6010 u52 52),Z1975,Z1975⟩,⟨(R u56 Z2793 56),Z7191,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z372,Z4204,Z372,Z372⟩,⟨(R u30 Z1318 30),(R Z5138 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6318 u95 95),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7349 u16 16),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R Z508 u78 78),Z4558,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1516 u94 94) u95 95),(R Z5298 u112 112),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u45 Z2312 45),(R (R Z6612 u52 52) u95 95),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3434,(R Z7558 u52 52),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4854 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1864,Z5754,Z1864,Z1864⟩,⟨(R u49 Z2588 49),(R Z6954 u52 52),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z269,Z4048,Z269,Z269⟩,⟨(R Z1147 u94 94),Z5011,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2018,(R Z6100 u64 64),Z2018,Z2018⟩,⟨(R (R u56 (R Z2862 u52 52) 56) u64 64),(R Z7277 u64 64),(R (R u56 (R Z2862 u52 52) 56) u64 64),(R (R u56 (R Z2862 u52 52) 56) u64 64)⟩⟩,⟨⟨Z392,(R Z4320 u22 22),Z392,Z392⟩,⟨Z1349,(R (R Z5160 u78 78) u112 112),Z1349,Z1349⟩,⟨(R u43 Z2212 43),(R Z6382 u52 52),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 (R Z3209 u94 94) 126),(R (R (R Z7376 u16 16) u64 64) u95 95),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4628,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1588,(R Z5464 u22 22),Z1588,Z1588⟩,⟨Z2329,Z6713,Z2329,Z2329⟩,⟨Z3489,(R Z7644 u95 95),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z934,(R Z4884 u112 112),Z934,Z934⟩,⟨Z1886,(R Z5797 u112 112),Z1886,Z1886⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z7021 u64 64),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z300,Z4084,Z300,Z300⟩,⟨(R (R u87 Z1200 87) u95 95),(R Z5037 u112 112),(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨Z2051,(R Z6202 u95 95),Z2051,Z2051⟩,⟨(R u126 Z2978 126),(R Z7308 u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4427,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u91 Z1409 91) u95 95),(R Z5215 u22 22),(R (R u91 Z1409 91) u95 95),(R (R u91 Z1409 91) u95 95)⟩,⟨(R u107 Z2232 107),Z6438,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3294 126),(R (R Z7396 u16 16) u64 64),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z604,Z4734,Z604,Z604⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5498 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6769 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3553,(R Z7679 u52 52),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R (R Z7807 u64 64) u95 95),(R u65 Z19 65)⟩,⟨(R u109 Z663 109),(R Z4767 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1774,Z5631,Z1774,Z1774⟩,⟨(R u113 Z2513 113),Z6842,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z182,Z3882,Z182,Z182⟩,⟨(R (R Z1064 u22 22) u23 23),Z4928,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1955,Z5982,Z1955,Z1955⟩,⟨(R u126 Z2768 126),(R Z7171 u64 64),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u87 Z346 87),(R Z4154 u78 78),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1287,(R (R Z5095 u22 22) u78 78),Z1287,Z1287⟩,⟨Z2079,(R Z6272 u16 16),Z2079,Z2079⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7335 u16 16) u95 95),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z483,Z4520,Z483,Z483⟩,⟨Z1466,Z5269,Z1466,Z1466⟩,⟨(R u107 Z2270 107),(R Z6532 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3392,Z7477,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3707,(R (R Z7847 u52 52) u64 64),(R u1 Z36 1)⟩,⟨(R Z775 u95 95),Z4827,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u107 Z1827 107),Z5724,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2549 113),(R Z6896 u52 52),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4008,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1127,Z4982,Z1127,Z1127⟩,⟨Z1984,(R Z6026 u64 64),Z1984,Z1984⟩,⟨(R u87 Z2828 87),Z7200,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z379 u16 16),Z4214,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u30 Z1324 30),(R Z5142 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2176,(R Z6330 u52 52),Z2176,Z2176⟩,⟨(R u109 Z3150 109),(R (R Z7354 u16 16) u95 95),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z512,Z4566,Z512,Z512⟩,⟨(R u30 Z1522 30),(R Z5433 u22 22),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u109 Z2316 109),(R Z6634 u52 52),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3451,(R Z7587 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4861,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1873,Z5761,Z1873,Z1873⟩,⟨(R u113 Z2605 113),(R Z6977 u52 52),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z276,(R Z4052 u78 78),Z276,Z276⟩,⟨(R u87 Z1180 87),Z5015,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2028,Z6114,Z2028,Z2028⟩,⟨(R u49 Z2898 49),(R Z7292 u64 64),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z396,(R Z4332 u22 22),Z396,Z396⟩,⟨(R Z1356 u94 94),(R (R Z5167 u78 78) u112 112),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2217 43),Z6394,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z3232 u64 64),(R (R Z7383 u16 16) u52 52),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z579,Z4652,Z579,Z579⟩,⟨(R u30 Z1627 30),(R (R Z5468 u22 22) u112 112),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 Z2334 45),Z6725,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3496,Z7649,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3845,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z4897 u112 112),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1890,Z5817,Z1890,Z1890⟩,⟨(R u49 Z2692 49),(R Z7028 u52 52),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z315,Z4100,Z315,Z315⟩,⟨(R u56 (R u20 Z1220 20) 56),(R Z5050 u112 112),(R u56 (R u20 Z1220 20) 56),(R u56 (R u20 Z1220 20) 56)⟩,⟨(R u56 Z2055 56),(R Z6214 u52 52),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u126 Z2990 126),(R Z7313 u16 16),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4431,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,Z5236,Z1413,Z1413⟩,⟨(R u107 Z2236 107),Z6454,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3321,(R Z7426 u95 95),Z3321,Z3321⟩⟩,⟨⟨Z608,Z4741,Z608,Z608⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5600,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6775 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3560,Z7695,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,Z7819,(R u65 Z23 65)⟩,⟨(R Z693 u16 16),Z4774,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1779,(R Z5638 u112 112),Z1779,Z1779⟩,⟨(R u113 Z2517 113),(R (R Z6862 u64 64) u95 95),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3886,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u87 Z1070 87),(R Z4932 u112 112),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1962,Z5992,Z1962,Z1962⟩,⟨(R u126 Z2778 126),(R Z7177 u16 16),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z356,(R Z4162 u78 78),Z356,Z356⟩,⟨Z1305,(R Z5116 u78 78),Z1305,Z1305⟩,⟨(R Z2098 u120 120),(R Z6282 u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u45 Z3117 45),(R Z7339 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z489,Z4532,Z489,Z489⟩,⟨(R u30 Z1471 30),Z5276,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2299 45),(R Z6550 u52 52),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3401,(R (R Z7482 u52 52) u64 64),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z811,Z4832,Z811,Z811⟩,⟨Z1837,Z5731,Z1837,Z1837⟩,⟨(R u113 Z2553 113),(R Z6920 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4026,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1134,(R Z4986 u112 112),Z1134,Z1134⟩,⟨Z1990,Z6050,Z1990,Z1990⟩,⟨(R u87 Z2832 87),(R Z7233 u52 52),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z384,Z4228,Z384,Z384⟩,⟨Z1335,(R Z5149 u78 78),Z1335,Z1335⟩,⟨Z2197,(R Z6346 u64 64),Z2197,Z2197⟩,⟨(R u126 Z3189 126),(R Z7358 u16 16),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4571 u112 112),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R u30 (R Z1541 u22 22) 30) u62 62),(R Z5437 u22 22),(R (R u30 (R Z1541 u22 22) 30) u62 62),(R (R u30 (R Z1541 u22 22) 30) u62 62)⟩,⟨(R u109 Z2321 109),(R Z6670 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3458,(R Z7613 u52 52),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z87,Z3773,Z87,Z87⟩,⟨(R Z908 u22 22),Z4868,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1877,Z5768,Z1877,Z1877⟩,⟨(R u113 Z2616 113),Z6994,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z286,Z4072,Z286,Z286⟩,⟨(R u87 Z1187 87),Z5023,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2041,(R Z6170 u16 16),Z2041,Z2041⟩,⟨(R u113 Z2928 113),(R Z7297 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z400,(R (R Z4349 u22 22) u112 112),Z400,Z400⟩,⟨(R u91 Z1389 91),(R (R Z5178 u78 78) u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u43 Z2223 43),Z6404,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3237,(R (R Z7387 u16 16) u64 64),Z3237,Z3237⟩⟩,⟨⟨(R Z590 u16 16),(R Z4676 u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1669,(R Z5480 u22 22),Z1669,Z1669⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6742,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3503,(R Z7663 u95 95),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u20 Z151 20),Z3858,(R u20 Z151 20),(R u20 Z151 20)⟩,⟨(R u20 Z991 20),(R Z4910 u78 78),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u45 Z1904 45),(R Z5831 u112 112),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2708 113),(R Z7055 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z330,Z4120,Z330,Z330⟩,⟨(R u87 Z1235 87),(R Z5063 u78 78),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u56 Z2059 56),(R Z6232 u64 64),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z2999,(R Z7317 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z459,Z4440,Z459,Z459⟩,⟨(R u20 Z1427 20),Z5240,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u107 Z2240 107),Z6466,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3326,Z7434,Z3326,Z3326⟩⟩,⟨⟨Z613,(R Z4746 u112 112),Z613,Z613⟩,⟨Z1746,Z5607,Z1746,Z1746⟩,⟨(R u49 Z2494 49),(R Z6788 u52 52),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3602,Z7748,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3665,(R Z7834 u52 52),(R u65 Z27 65)⟩,⟨(R Z747 u16 16),Z4783,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1784,Z5709,Z1784,Z1784⟩,⟨(R u113 Z2521 113),Z6871,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3982,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1077,(R Z4956 u22 22),Z1077,Z1077⟩,⟨Z1967,Z6005,Z1967,Z1967⟩,⟨Z2787,(R (R Z7183 u16 16) u52 52),Z2787,Z2787⟩⟩,⟨⟨Z363,(R (R Z4170 u78 78) u112 112),Z363,Z363⟩,⟨(R u30 Z1313 30),(R Z5120 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6296,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u45 Z3125 45),(R Z7343 u16 16),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z501,Z4553,Z501,Z501⟩,⟨Z1510,(R Z5287 u112 112),Z1510,Z1510⟩,⟨(R u45 Z2307 45),(R Z6568 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3418,(R Z7526 u52 52),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z826 u78 78) u112 112),Z4850,(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨(R Z1860 u52 52),(R Z5738 u112 112),(R Z1860 u52 52),(R Z1860 u52 52)⟩,⟨(R u113 Z2557 113),(R (R Z6927 u16 16) u52 52),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z249,(R Z4032 u112 112),Z249,Z249⟩,⟨(R Z1143 u94 94),Z5004,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1994,(R Z6072 u95 95),Z1994,Z1994⟩,⟨(R u56 Z2844 56),Z7251,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z388,(R Z4236 u112 112),Z388,Z388⟩,⟨Z1342,(R Z5156 u78 78),Z1342,Z1342⟩,⟨Z2203,Z6358,Z2203,Z2203⟩,⟨(R u126 Z3205 126),(R (R Z7370 u16 16) u95 95),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z4604 u112 112),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R (R u30 (R Z1545 u22 22) 30) u62 62),(R Z5456 u22 22),(R (R u30 (R Z1545 u22 22) 30) u62 62),(R (R u30 (R Z1545 u22 22) 30) u62 62)⟩,⟨(R u109 Z2325 109),(R (R Z6686 u52 52) u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3464,(R Z7629 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3816,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z930 u84 84),Z4875,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1882,Z5778,Z1882,Z1882⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z7011 u52 52) u95 95),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z295 u78 78),Z4080,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R u87 Z1196 87) u95 95),Z5030,(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨Z2047,Z6186,Z2047,Z2047⟩,⟨(R u60 Z2949 60),(R Z7304 u16 16),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z404,(R Z4365 u22 22),Z404,Z404⟩,⟨(R u91 Z1400 91),(R Z5211 u22 22),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u107 Z2227 107),Z6422,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3260 u95 95),(R (R (R Z7391 u16 16) u52 52) u64 64),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨Z597,Z4692,Z597,Z597⟩,⟨(R (R Z1673 u94 94) u95 95),(R Z5488 u22 22),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6765 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3521,(R Z7672 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3862,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z997 20),(R Z4914 u78 78),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u109 Z1924 109),Z5954,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2718 113),(R (R Z7063 u16 16) u52 52),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z335,(R (R Z4132 u22 22) u78 78),Z335,Z335⟩,⟨(R Z1275 u27 27),(R Z5067 u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u56 Z2063 56),(R Z6248 u16 16),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u107 Z3037 107),(R Z7321 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z469,Z4465,Z469,Z469⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5258,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6486,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3339,Z7447,Z3339,Z3339⟩⟩,⟨⟨Z617,(R Z4755 u78 78),Z617,Z617⟩,⟨Z1755,Z5611,Z1755,Z1755⟩,⟨(R u49 Z2505 49),(R Z6805 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3614,Z7755,Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40550 ok40550)
