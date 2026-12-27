import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s20613 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918844280247222300) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 8781532959386884407304) (lf 1351717) (lf 1351717)) (lf 131405666967751) (lf 16443416757)) (node (node (lf 110511187370119) (lf 123157516910646) (lf 110511187370119) (lf 110511187370119)) (node (lf 8929043885775664726162) (lf 765699907515662356) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1777815) (lf 3309861)) (node (node (lf 79724190736521) (lf 1004407179904008204) (lf 79724190736521) (lf 79724190736521)) (node (lf 8389091357) (lf 7010528450110397169700) (lf 8389091357) (lf 8389091357)) (lf 778271) (lf 878307490654584856)) (node (node (lf 10330573011789929414664) (lf 1071972721200316458) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 15503843527) (lf 15638257865) (lf 7527136352371890192400))) (node (node (node (lf 1597587) (lf 1135030259721961500) (lf 1597587) (lf 1597587)) (node (lf 15637815461) (lf 855771899526365196) (lf 15637815461) (lf 15637815461)) (lf 53331750395977) (lf 16980599027)) (node (node (lf 11476770955) (lf 112163071557696) (lf 11476770955) (lf 11476770955)) (node (lf 3557072917) (lf 801722101290909716) (lf 3557072917) (lf 3557072917)) (lf 5973286937) (lf 3506497)) (node (node (lf 114910844559497) (lf 116009215361044) (lf 114910844559497) (lf 114910844559497)) (node (lf 35738356211743) (lf 8707908128071660404772) (lf 35738356211743) (lf 35738356211743)) (lf 942147) (lf 878304192522305566)) (node (node (lf 10671579283) (lf 1062965522482430002) (lf 10671579283) (lf 10671579283)) (lf 8560226109437932765320) (lf 9224444023324234301610) (lf 10200776728))) (node (node (node (lf 13221568645) (lf 9298086841542593069086) (lf 13221568645) (lf 13221568645)) (node (lf 2885984269) (lf 7010528436916257636364) (lf 2885984269) (lf 2885984269)) (lf 114912724066449) (lf 16980385985)) (node (node (lf 79174300680324) (lf 9298167931624653324364) (lf 79174300680324) (lf 79174300680324)) (node (lf 105015642841255) (lf 1071947981517602854) (lf 105015642841255) (lf 105015642841255)) (lf 1810635) (lf 3408225)) (node (node (lf 46732801187861) (lf 116011228725310) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581121) (lf 7674728333653995716650) (lf 1581121) (lf 1581121)) (lf 7852597349) (lf 1135014320964337722)) (node (node (lf 88521357582479) (lf 7231754255613330292744) (lf 88521357582479) (lf 88521357582479)) (lf 59928551661581) (lf 16040935654) (lf 123155503644696))) (node (node (node (lf 10134610055) (lf 8265060178308352278580) (lf 10134610055) (lf 10134610055)) (node (lf 7449403407) (lf 7674728317161321299980) (lf 7449403407) (lf 7449403407)) (lf 102762089264516544363790356) (lf 3375377)) (node (node (lf 113810124955787) (lf 950373879711924232) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015911276699) (lf 134152231059572) (lf 105015911276699) (lf 105015911276699)) (lf 6510321741) (lf 3178869)) (node (node (lf 1237015) (lf 1062965521542905892) (lf 1237015) (lf 1237015)) (node (lf 97926681115943859833552900) (lf 1071971072335528016) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443547813) (lf 15033983072)) (node (node (lf 106113677861009) (lf 792724803009429512) (lf 106113677861009) (lf 106113677861009)) (lf 130306155323533) (lf 9224480056519836713138) (lf 954863182198259740)))) (node (node (node (node (lf 1106053) (lf 13422362652) (lf 1106053) (lf 1106053)) (node (lf 1026919682161262724) (lf 9002947931467330224136) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 8781650092566125297806) (lf 9298262528114529304756)) (node (node (lf 10268778629) (lf 9298023806540972556346) (lf 10268778629) (lf 10268778629)) (node (lf 3825639475) (lf 1062937482922655764) (lf 3825639475) (lf 3825639475)) (lf 1827015) (lf 3260711)) (node (node (lf 97316511015049) (lf 1062965519932293132) (lf 97316511015049) (lf 97316511015049)) (node (lf 1024065) (lf 855780697230000164) (lf 1024065) (lf 1024065)) (lf 1843297) (lf 107214597963804)) (node (node (lf 88520954929289) (lf 14161412152) (lf 88520954929289) (lf 88520954929289)) (lf 1646665) (lf 15638241481) (lf 8265042144118633463824))) (node (node (node (lf 1409359877) (lf 9297969747952281223198) (lf 1409359877) (lf 1409359877)) (node (lf 127555161342116) (lf 1062937482385784844) (lf 127555161342116) (lf 127555161342116)) (lf 5436448785) (lf 16846250171)) (node (node (lf 13624270987) (lf 9298113881832055013440) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573477) (lf 765702107344224292) (lf 134702322573477) (lf 134702322573477)) (lf 14564368537) (lf 3195205)) (node (node (lf 7674638247921714299016) (lf 116010289102868) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4228341791) (lf 8707800042780114944038) (lf 4228341791) (lf 4228341791)) (lf 1990885) (lf 819754099167117364)) (node (node (lf 12550627467) (lf 1062972120357503038) (lf 12550627467) (lf 12550627467)) (lf 5302231115) (lf 893005) (lf 98966247473176))) (node (node (node (lf 11074183301) (lf 123155906297886) (lf 11074183301) (lf 11074183301)) (node (lf 303117) (lf 8781415867995595816972) (lf 303117) (lf 303117)) (lf 941365585509941392) (lf 3187075)) (node (node (lf 112159649513604) (lf 138552290541646) (lf 112159649513604) (lf 112159649513604)) (node (lf 1107989974220161174) (lf 855777398426681386) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1827019) (lf 3514795)) (node (node (lf 83418980840616371656237060) (lf 122609506451536) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12953575601) (lf 97868346490930) (lf 12953575601) (lf 12953575601)) (lf 7315693637) (lf 954870336271843392)) (node (node (lf 105014031999119) (lf 720657313366704136) (lf 105014031999119) (lf 105014031999119)) (lf 100344827939109294114897932) (lf 7449976937) (lf 1008893184392282140))) (node (node (node (lf 13356032135) (lf 123157382692916) (lf 13356032135) (lf 13356032135)) (node (lf 92484965266054652776169490) (lf 9002947933666353479692) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 8117540287063797563540) (lf 3277077)) (node (node (lf 927820697673220230) (lf 1071972718918615048) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 102816351084699) (lf 129753110380600) (lf 102816351084699) (lf 102816351084699)) (lf 8389369941) (lf 3252619)) (node (node (lf 10268893331) (lf 116010289250342) (lf 10268893331) (lf 10268893331)) (node (lf 117111478853765) (lf 1099008063262589036) (lf 117111478853765) (lf 117111478853765)) (lf 7047274535) (lf 900799095143366672)) (node (node (lf 1008894837821472912) (lf 7231889363602151653384) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 130306960629901) (lf 13724936101522781667380) (lf 918836583665713180)))) (node (node (node (node (lf 1597573) (lf 1135019264605519900) (lf 1597573) (lf 1597573)) (node (lf 15503646887) (lf 720657313635139596) (lf 15503646887) (lf 15503646887)) (lf 53331750412365) (lf 16577880247)) (node (node (lf 13490069641) (lf 138550948364346) (lf 13490069641) (lf 13490069641)) (node (lf 3557187621) (lf 6567779561946705330196) (lf 3557187621) (lf 3557187621)) (lf 1630359) (lf 3195187)) (node (node (lf 88520417976457) (lf 116009215311886) (lf 88520417976457) (lf 88520417976457)) (node (lf 8389042205) (lf 1062946280089419812) (lf 8389042205) (lf 8389042205)) (lf 1585320401457348688) (lf 109964249595932)) (node (node (lf 7969714099905612644488) (lf 122609506582608) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 57729796874249) (lf 16846266603) (lf 8265069165716397735952))) (node (node (node (lf 2483134469) (lf 7084387480700872769566) (lf 2483134469) (lf 2483134469)) (node (lf 127555161325704) (lf 792723703766220812) (lf 127555161325704) (lf 127555161325704)) (lf 6510223377) (lf 16980599029)) (node (node (lf 1155085) (lf 8265060189303468556360) (lf 1155085) (lf 1155085)) (node (lf 134152566751396) (lf 936838893184614436) (lf 134152566751396) (lf 134152566751396)) (lf 1777865) (lf 3342661)) (node (node (lf 10403094675) (lf 1098994317488193556) (lf 10403094675) (lf 10403094675)) (node (lf 106115691372703) (lf 936845490925469738) (lf 106115691372703) (lf 106115691372703)) (lf 1990887) (lf 878304194132918326)) (node (node (lf 1302559) (lf 1062965524495695952) (lf 1302559) (lf 1302559)) (lf 15772278987) (lf 138554371817700) (lf 7379535382582227583000))) (node (node (node (lf 1105927) (lf 9297996781644673400884) (lf 1105927) (lf 1105927)) (node (lf 4228210727) (lf 936845488912203788) (lf 4228210727) (lf 4228210727)) (lf 696403) (lf 3318163)) (node (node (lf 43432789811215) (lf 950336496316022792) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737953542169) (lf 1062942981286101034) (lf 35737953542169) (lf 35737953542169)) (lf 2056403) (lf 3211625)) (node (node (lf 99516071190661) (lf 130856044986478) (lf 99516071190661) (lf 99516071190661)) (node (lf 565315) (lf 1062953977476120638) (lf 565315) (lf 565315)) (lf 6778560549) (lf 954873085252239432)) (node (node (lf 8191210140627843072142) (lf 96767761776648) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 130305886871749) (lf 202317522370640) (lf 918833285130780700))) (node (node (node (lf 9739988966106397196292) (lf 7822284278442500816950) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102816619602099) (lf 96767761825806) (lf 102816619602099) (lf 102816619602099)) (lf 729159) (lf 3375389)) (node (node (lf 1187857) (lf 950349690724188172) (lf 1187857) (lf 1187857)) (node (lf 1126004372998078618) (lf 1062957274937262148) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15101305045) (lf 3416479)) (node (node (lf 10671546515) (lf 950357389318963242) (lf 10671546515) (lf 10671546515)) (node (lf 7822338331541218279556) (lf 1062963868517138488) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638257863) (lf 9663905808)) (node (node (lf 303139) (lf 1044931879700856840) (lf 303139) (lf 303139)) (lf 8707854109071898132620) (lf 16443662517) (lf 1135009369000722460)))) (node (node (node (node (lf 1204363) (lf 13825064988) (lf 1204363) (lf 1204363)) (node (lf 15637733541) (lf 747685508469276684) (lf 15637733541) (lf 15637733541)) (lf 44535523123217) (lf 2007273)) (node (node (lf 1006739467) (lf 8265042170506912530496) (lf 1006739467) (lf 1006739467)) (node (lf 3825639461) (lf 792727002838024212) (lf 3825639461) (lf 3825639461)) (lf 5973385289) (lf 3211577)) (node (node (lf 114909770817677) (lf 116010289053710) (lf 114909770817677) (lf 114909770817677)) (node (lf 35738356244535) (lf 9002812838871671652388) (lf 35738356244535) (lf 35738356244535)) (lf 15101206689) (lf 123158389325852)) (node (node (lf 972865490711117960) (lf 129757338796140) (lf 972865490711117960) (lf 972865490711117960)) (lf 114912455598217) (lf 16040943819) (lf 810731499300290584))) (node (node (node (lf 4630814725) (lf 7822284265248361283614) (lf 4630814725) (lf 4630814725)) (node (lf 128654337392778) (lf 8707601870102859120652) (lf 128654337392778) (lf 128654337392778)) (lf 123709085573321) (lf 16980484317)) (node (node (lf 5167620109) (lf 9298167929425630068808) (lf 5167620109) (lf 5167620109)) (node (lf 34638441930803) (lf 1098968479770247204) (lf 34638441930803) (lf 34638441930803)) (lf 761883) (lf 3391829)) (node (node (lf 1220629) (lf 116009886548010) (lf 1220629) (lf 1220629)) (node (lf 864796144299327646) (lf 1098975077511102506) (lf 864796144299327646) (lf 864796144299327646)) (lf 1925283) (lf 13087719478)) (node (node (lf 10551960982613777367054) (lf 1099008065611399276) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1679437) (lf 138554371768524) (lf 8265042148516679974936))) (node (node (node (lf 9597689991) (lf 8265006135112823734324) (lf 9597689991) (lf 9597689991)) (node (lf 7449600043) (lf 1098975075497836556) (lf 7449600043) (lf 7449600043)) (lf 1728659) (lf 3293449)) (node (node (lf 113809185431691) (lf 950352988990685192) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228341811) (lf 114361021759568) (lf 4228341811) (lf 4228341811)) (lf 2056347) (lf 3285391)) (node (node (lf 954846693886673028) (lf 116010289233956) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1613893) (lf 1062957276011003972) (lf 1613893) (lf 1613893)) (lf 16443613413) (lf 1008922877850550356)) (node (node (lf 123705863954585) (lf 1098966279136378888) (lf 123705863954585) (lf 123705863954585)) (lf 130306155323589) (lf 7852679219) (lf 837769590141796380))) (node (node (node (lf 9740205143287027277828) (lf 9298077847537477845046) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 133603213615283) (lf 1062946278613024782) (lf 133603213615283) (lf 133603213615283)) (lf 1777875) (lf 3522847)) (node (node (lf 44531361882121) (lf 116010289037324) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362559517) (lf 1071986464424575084) (lf 4362559517) (lf 4362559517)) (lf 16980353237) (lf 878307490117713936)) (node (node (lf 12282159239) (lf 950367284923760682) (lf 12282159239) (lf 12282159239)) (node (lf 5302198343) (lf 8781713142954398154832) (lf 5302198343) (lf 5302198343)) (lf 15503777959) (lf 100065222246416)) (node (node (lf 1351843) (lf 936823494652919816) (lf 1351843) (lf 1351843)) (lf 100948774286038799349235726) (lf 16980549845) (lf 954868679756480540))))) (node (node (node (node (node (lf 155655) (lf 927851479636181020) (lf 155655) (lf 155655)) (node (lf 10773348927598900822020) (lf 8560226073697495678984) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 114912858267791) (lf 139104664461493)) (node (node (lf 13490004103) (lf 138550679928886) (lf 13490004103) (lf 13490004103)) (node (lf 8929061900174174208146) (lf 96767761874964) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1728711) (lf 3326245)) (node (node (lf 88520417992845) (lf 950367282910494732) (lf 88520417992845) (lf 88520417992845)) (node (lf 532533) (lf 7674611236765148987428) (lf 532533) (lf 532533)) (lf 1843423) (lf 13087473688)) (node (node (lf 10330573028832560988180) (lf 1071979318270083114) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 13893165191) (lf 1908967) (lf 8265006115321614434320))) (node (node (node (lf 7158066364012550996100) (lf 15033171996) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637717129) (lf 882793497290637324) (lf 15637717129) (lf 15637717129)) (lf 5436448841) (lf 16980599019)) (node (node (lf 13624254603) (lf 8265069192104676802624) (lf 13624254603) (lf 13624254603)) (node (lf 7852171301) (lf 9002812830075578630164) (lf 7852171301) (lf 7852171301)) (lf 15101272277) (lf 3522881)) (node (node (lf 114910844690577) (lf 950349691261059092) (lf 114910844690577) (lf 114910844690577)) (node (lf 4362592287) (lf 8781695104366632828964) (lf 4362592287) (lf 4362592287)) (lf 106994141370981130044981282) (lf 878307491057238046)) (node (node (lf 10671579275) (lf 116011630624824) (lf 10671579275) (lf 10671579275)) (lf 8560262138234951729288) (lf 1941613) (lf 8264852997332330070040))) (node (node (node (lf 10000375941) (lf 9298113863140357341214) (lf 10000375941) (lf 10000375941)) (node (lf 352269) (lf 7674611223571009454092) (lf 352269) (lf 352269)) (lf 123709085556881) (lf 1843393)) (node (node (lf 918813498284261508) (lf 116562057658446) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 100617327796375) (lf 96768433061930) (lf 100617327796375) (lf 100617327796375)) (lf 2056413) (lf 3440993)) (node (node (lf 83417800140907063963435012) (lf 122608298491966) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362592313) (lf 8560226092389193351210) (lf 4362592313) (lf 4362592313)) (lf 7047258181) (lf 13087752250)) (node (node (lf 105014166282383) (lf 7674476113383164837896) (lf 105014166282383) (lf 105014166282383)) (lf 100344237589254090412032012) (lf 131407344877774) (lf 138548666662936))) (node (node (node (lf 11208351879) (lf 9298077846437966217268) (lf 11208351879) (lf 11208351879)) (node (lf 7449600015) (lf 8560226075896518934540) (lf 7449600015) (lf 7449600015)) (lf 102762974726248130400632852) (lf 3522833)) (node (node (lf 113810124955783) (lf 1004417075240370184) (lf 113810124955783) (lf 113810124955783)) (node (lf 138001528610995) (lf 97867272749106) (lf 138001528610995) (lf 138001528610995)) (lf 8389402717) (lf 3195253)) (node (node (lf 2080579607) (lf 1062972118612672548) (lf 2080579607) (lf 2080579607)) (node (lf 117111747322053) (lf 1062977067220303976) (lf 117111747322053) (lf 117111747322053)) (lf 15369543845) (lf 16913031292)) (node (node (lf 123705863905425) (lf 7674593206973476683784) (lf 123705863905425) (lf 123705863905425)) (lf 130306960629957) (lf 2007157) (lf 1008906378532012060)))) (node (node (node (node (lf 1138821) (lf 927853678659469340) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 8707908112678497615880) (lf 1368103) (lf 1368103)) (lf 8781650092566125265038) (lf 2023667)) (node (node (lf 110511187370117) (lf 105565599039546) (lf 110511187370117) (lf 110511187370117)) (node (lf 31339638579237) (lf 1098966279941685268) (lf 31339638579237) (lf 31339638579237)) (lf 2023647) (lf 3309863)) (node (node (lf 97317584773263) (lf 1062972117002059788) (lf 97317584773263) (lf 97317584773263)) (node (lf 8389140509) (lf 882802294994272292) (lf 8389140509) (lf 8389140509)) (lf 12986944728738600517712) (lf 102265520603164)) (node (node (lf 88520954912905) (lf 122608298623038) (lf 88520954912905) (lf 88520954912905)) (lf 57729796874309) (lf 1908937) (lf 9298059812248247402512))) (node (node (node (lf 2483101701) (lf 98966650126366) (lf 2483101701) (lf 2483101701)) (node (lf 1044931881714614408) (lf 1071944681640542220) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 6510223433) (lf 1135045111048913082)) (node (node (lf 11476885643) (lf 116561118134336) (lf 11476885643) (lf 11476885643)) (node (lf 134702322573461) (lf 96768030408740) (lf 134702322573461) (lf 134702322573461)) (lf 15101272265) (lf 3227973)) (node (node (lf 7674638256168252850312) (lf 950367283447365652) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228309023) (lf 96768432209962) (lf 4228309023) (lf 4228309023)) (lf 1876163) (lf 878307492533633076)) (node (node (lf 837756402512576650) (lf 1071979319612260414) (lf 837756402512576650) (lf 837756402512576650)) (lf 13893214411) (lf 139104127639757) (lf 7379517368183718068248))) (node (node (node (lf 13221666949) (lf 138549069316126) (lf 13221666949) (lf 13221666949)) (node (lf 892965) (lf 96766418944012) (lf 892965) (lf 892965)) (lf 1008921229322190992) (lf 3195139)) (node (node (lf 112159850864772) (lf 123159530176596) (lf 112159850864772) (lf 112159850864772)) (node (lf 1107986125593821334) (lf 882798996190953514) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 2056415) (lf 3539297)) (node (node (lf 99516071190675) (lf 127557510103144) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953575585) (lf 1062947380406353970) (lf 12953575585) (lf 12953575585)) (lf 7315693605) (lf 1008913531800387648)) (node (node (lf 8191075032088930599054) (lf 7231790284410349322248) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 114912724082885) (lf 7449976913) (lf 10603446300))) (node (node (node (lf 7305658333200028598407) (lf 138550545711156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92487031319406406334308386) (lf 8707908114877520871436) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 9003002018649834406036) (lf 3293461)) (node (node (lf 927828394321764490) (lf 950340894631034892) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 138001260109995) (lf 134151156957240) (lf 138001260109995) (lf 138001260109995)) (lf 6241820701) (lf 3449251)) (node (node (lf 10671562903) (lf 1062965521677123622) (lf 10671562903) (lf 10671562903)) (node (lf 125908377247941) (lf 1099009162774216814) (lf 125908377247941) (lf 125908377247941)) (lf 7449927719) (lf 918813493921284112)) (node (node (lf 1008911880453079192) (lf 7674611221371986198536) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 8707854109071898132676) (lf 112434676543674628493180980) (lf 927843783054671900)))) (node (node (node (node (lf 1138823) (lf 13690830876) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 792714907673067532) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 5436465229) (lf 16577781943)) (node (node (lf 13490135177) (lf 7527172407557188288576) (lf 13490135177) (lf 13490135177)) (node (lf 3557187605) (lf 738671706507608084) (lf 3557187605) (lf 3557187605)) (lf 2023575) (lf 3277107)) (node (node (lf 97316510998665) (lf 122606285078542) (lf 97316510998665) (lf 97316510998665)) (node (lf 1024029) (lf 1071953479344177188) (lf 1024029) (lf 1024029)) (lf 1585320401457315920) (lf 112163272884252)) (node (node (lf 972865490711134356) (lf 127557510234216) (lf 972865490711134356) (lf 972865490711134356)) (lf 114912455614661) (lf 15906726091) (lf 116557896908816))) (node (node (node (lf 4630618117) (lf 8264979101420431556638) (lf 4630618117) (lf 4630618117)) (node (lf 129205167022219) (lf 7010501415318493364236) (lf 129205167022219) (lf 129205167022219)) (lf 114912858317001) (lf 16980599021)) (node (node (lf 1946296333) (lf 112163608428616) (lf 1946296333) (lf 1946296333)) (node (lf 134152566751380) (lf 1044925284241702948) (lf 134152566751380) (lf 134152566751380)) (lf 14564270233) (lf 3391821)) (node (node (lf 12013707411) (lf 116009483894820) (lf 12013707411) (lf 12013707411)) (node (lf 105015911309471) (lf 1044931881982558250) (lf 105015911309471) (lf 105015911309471)) (lf 1892547) (lf 878307492667850806)) (node (node (lf 10551960965571011592206) (lf 1062972121565462608) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 13893197963) (lf 130307833233612) (lf 7822284261949826400280))) (node (node (node (lf 1006706695) (lf 7379562419573154644020) (lf 1006706695) (lf 1006706695)) (node (lf 2886000655) (lf 1044931879969292300) (lf 2886000655) (lf 2886000655)) (lf 1745107) (lf 3350935)) (node (node (lf 5301739535) (lf 1004379691844468744) (lf 5301739535) (lf 5301739535)) (node (lf 11511056563710617616408) (lf 1071950180540858410) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 1728667) (lf 3260777)) (node (node (lf 117110136316053) (lf 130856850292846) (lf 117110136316053) (lf 117110136316053)) (node (lf 1614019) (lf 1071961176730878014) (lf 1614019) (lf 1614019)) (lf 15906709733) (lf 13423370312)) (node (node (lf 8191210140077751713934) (lf 882793497022201864) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 112713566560397) (lf 202317522337872) (lf 1008905279020367900))) (node (node (node (lf 9740205138888510980100) (lf 8265006136212335362102) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 100617462112403) (lf 1062937482520002574) (lf 100617462112403) (lf 100617462112403)) (lf 729111) (lf 3391773)) (node (node (lf 9346855575561) (lf 1004392886252634124) (lf 9346855575561) (lf 9346855575561)) (node (lf 1126004372998013082) (lf 1071964474192019524) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 15101305037) (lf 3383707)) (node (node (lf 12282159251) (lf 116009885696042) (lf 12282159251) (lf 12282159251)) (node (lf 8412634141899923931268) (lf 8707800059272789360708) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257831) (lf 86871082516496)) (node (node (lf 319523) (lf 1062946278210371592) (lf 319523) (lf 319523)) (lf 8707854107422429315212) (lf 139104664576213) (lf 12482723868)))) (node (node (node (node (lf 1335435) (lf 1008922871206674460) (lf 1335435) (lf 1335435)) (node (lf 11879637129) (lf 765699906978791436) (lf 11879637129) (lf 11879637129)) (lf 6510223439) (lf 2007257)) (node (node (lf 2885787659) (lf 109964048269376) (lf 2885787659) (lf 2885787659)) (node (lf 3825639445) (lf 936845489449074708) (lf 3825639445) (lf 3825639445)) (lf 5973385241) (lf 3277113)) (node (node (lf 114910844559501) (lf 1004407180038225934) (lf 114910844559501) (lf 114910844559501)) (node (lf 4362592315) (lf 1062939679261130788) (lf 4362592315) (lf 4362592315)) (lf 8302034753247350751392) (lf 138551552344092)) (node (node (lf 1269787) (lf 130856045117550) (lf 1269787) (lf 1269787)) (lf 128106595131529) (lf 16040943787) (lf 819738698689249304))) (node (node (node (lf 9463472261) (lf 105563719991326) (lf 9463472261) (lf 9463472261)) (node (lf 1053944578863022218) (lf 8781388846397831544844) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 114912858284177) (lf 1139548161054703836)) (node (node (lf 81000833945388945089052676) (lf 138551887888456) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339772796967) (lf 765703206855852070) (lf 31339772796967) (lf 31339772796967)) (lf 614427) (lf 3359063)) (node (node (lf 29139004497941) (lf 14161412256) (lf 29139004497941) (lf 29139004497941)) (node (lf 105565935583390) (lf 1062942977796014122) (lf 105565935583390) (lf 105565935583390)) (lf 1990851) (lf 900827140340645946)) (node (node (lf 88521357615255) (lf 720652915320127496) (lf 88521357615255) (lf 88521357615255)) (lf 59928820162629) (lf 1957999) (lf 8265069170114444247064))) (node (node (node (lf 10134560903) (lf 105565196386356) (lf 10134560903) (lf 10134560903)) (node (lf 7449436175) (lf 7674647252368028483596) (lf 7449436175) (lf 7449436175)) (lf 1744981) (lf 3326217)) (node (node (lf 87420906365063) (lf 116010289004552) (lf 87420906365063) (lf 87420906365063)) (node (lf 4228341803) (lf 127555161292904) (lf 4228341803) (lf 4228341803)) (lf 9224371956932425629850) (lf 3457393)) (node (node (lf 954862087250813074) (lf 122607359000612) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 46734412161093) (lf 1071964475265761348) (lf 46734412161093) (lf 46734412161093)) (lf 15906676933) (lf 14228414548)) (node (node (lf 106113677910161) (lf 792723703497785352) (lf 106113677910161) (lf 106113677910161)) (lf 114912724033677) (lf 16846332147) (lf 864791188308672540))) (node (node (node (lf 84122371432583) (lf 8265069186607118663734) (lf 84122371432583) (lf 84122371432583)) (node (lf 133602810945683) (lf 1098975075632054286) (lf 133602810945683) (lf 133602810945683)) (lf 1827033) (lf 3178789)) (node (node (lf 1225023080250851340) (lf 122607358803980) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 483381) (lf 1099008062188847212) (lf 483381) (lf 483381)) (lf 16980353229) (lf 13087408144)) (node (node (lf 6715326495144419672198) (lf 950373881993625642) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 13893181639) (lf 9076870068535266164902) (lf 8264979093723850162192)) (node (node (lf 1368227) (lf 7674701293364533772296) (lf 1368227) (lf 1368227)) (lf 100949364644900102929465358) (lf 16980549813) (lf 1008911876090232860))))) (node (node (node (node (node (lf 155659) (lf 954873077803057180) (lf 155659) (lf 155659)) (node (lf 12148056197) (lf 8707800026287440527368) (lf 12148056197) (lf 12148056197)) (lf 8781650092566125297862) (lf 139104664330421)) (node (node (lf 84122371432581) (lf 7600923351756606799930) (lf 84122371432581) (lf 84122371432581)) (node (lf 8929061901273685835922) (lf 87970862792724) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 2023635) (lf 3162407)) (node (node (lf 97316511015053) (lf 950373879980359692) (lf 97316511015053) (lf 97316511015053)) (node (lf 4362510365) (lf 8707628904894762926116) (lf 4362510365) (lf 4362510365)) (lf 1827023) (lf 107214463729692)) (node (node (lf 84628054252196339615170568) (lf 1098994318964588586) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 15503777927) (lf 15638257865) (lf 105562780467216))) (node (node (node (lf 1089541) (lf 16912449564) (lf 1089541) (lf 1089541)) (node (lf 15637815433) (lf 936836692819181580) (lf 15637815433) (lf 15637815433)) (lf 44535388905489) (lf 16980598971)) (node (node (lf 10403045515) (lf 113262583201856) (lf 10403045515) (lf 10403045515)) (node (lf 7852171285) (lf 1098959680723943444) (lf 7852171285) (lf 7852171285)) (lf 14564368585) (lf 3547567)) (node (node (lf 6493974569610265067656) (lf 950350790772703252) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4228341815) (lf 8781713118765142343716) (lf 4228341815) (lf 4228341815)) (lf 1892581) (lf 954870333990141982)) (node (node (lf 12550660251) (lf 127557509644344) (lf 12550660251) (lf 12550660251)) (lf 8560262142083443769480) (lf 8389501005) (lf 7084360455804573614104))) (node (node (node (lf 11074117765) (lf 116558836432926) (lf 11074117765) (lf 11074117765)) (node (lf 892971) (lf 8560054939110678544396) (lf 892971) (lf 892971)) (lf 123709085524113) (lf 16913268928)) (node (node (lf 918813498284261508) (lf 9298167932724164952142) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 855784546461073558) (lf 801734202898137130) (lf 855784546461073558) (lf 855784546461073558)) (lf 1810587) (lf 3473761)) (node (node (lf 83418980840614172431630340) (lf 116011631378500) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 175926223028280) (lf 8707800044979138199594) (lf 175926223028280) (lf 175926223028280)) (lf 7047258149) (lf 900827140743299136)) (node (node (lf 87421577519247) (lf 792711608869699592) (lf 87421577519247) (lf 87421577519247)) (lf 100344827885064449117683724) (lf 16040935630) (lf 918821190502694940))) (node (node (node (lf 13355835527) (lf 116560312827956) (lf 13355835527) (lf 13355835527)) (node (lf 12953460881) (lf 8707800028486463782924) (lf 12953460881) (lf 12953460881)) (lf 134704470204565) (lf 3178773)) (node (node (lf 711647915559436422) (lf 1044951121154342920) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105015911211163) (lf 1062947379332612146) (lf 105015911211163) (lf 105015911211163)) (lf 6510321693) (lf 3277173)) (node (node (lf 3691192343) (lf 1071979317867429924) (lf 3691192343) (lf 3691192343)) (node (lf 125907840344261) (lf 1071984266475061352) (lf 125907840344261) (lf 125907840344261)) (lf 1892455) (lf 810727101253779472)) (node (node (lf 123708011454617) (lf 792727002032717832) (lf 123708011454617) (lf 123708011454617)) (lf 121509793800333) (lf 68727329169461) (lf 12214255644)))) (node (node (node (node (lf 1204357) (lf 954875276826345500) (lf 1204357) (lf 1204357)) (node (lf 10847144912192639614982) (lf 720654015100207116) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 8781650092016033906830) (lf 2023655)) (node (node (lf 10268844169) (lf 116560715481146) (lf 10268844169) (lf 10268844169)) (node (lf 31339638579221) (lf 6272631656766815633428) (lf 31339638579221) (lf 31339638579221)) (lf 1826967) (lf 3326247)) (node (node (lf 114909770817679) (lf 1071979316256817164) (lf 114909770817679) (lf 114909770817679)) (node (lf 434205) (lf 936845490522816548) (lf 434205) (lf 434205)) (lf 12986944728738600517712) (lf 107214866432028)) (node (node (lf 119307817394325) (lf 116011631509572) (lf 119307817394325) (lf 119307817394325)) (lf 44535120437257) (lf 1925227) (lf 7600977371862391160848))) (node (node (node (lf 4630585349) (lf 7084369466302363254814) (lf 4630585349) (lf 4630585349)) (node (lf 127554490237064) (lf 1098966279404814348) (lf 127554490237064) (lf 127554490237064)) (lf 53331750363153) (lf 2072701)) (node (node (lf 13624500363) (lf 138551351017536) (lf 13624500363) (lf 13624500363)) (node (lf 134702322458773) (lf 90170691354660) (lf 134702322458773) (lf 134702322458773)) (lf 1843417) (lf 3260741)) (node (node (lf 7674638256168252833928) (lf 1044951121959649300) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106115691405495) (lf 855780697632653354) (lf 106115691405495) (lf 106115691405495)) (lf 1876131) (lf 1135014320561684532)) (node (node (lf 1946329101) (lf 950373883738456132) (lf 1946329101) (lf 1946329101)) (lf 15772262603) (lf 139104127590605) (lf 7527091320773662916632))) (node (node (node (lf 13221798021) (lf 7084387492795500675124) (lf 13221798021) (lf 13221798021)) (node (lf 7315169293) (lf 855780695619387404) (lf 7315169293) (lf 7315169293)) (lf 1008921229322158224) (lf 3219847)) (node (node (lf 1171471) (lf 138552693194836) (lf 1171471) (lf 1171471)) (node (lf 1107989974220062870) (lf 936842191719497770) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1826971) (lf 3342691)) (node (node (lf 117108257235091) (lf 129756533358700) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460897) (lf 129754184122424) (lf 12953460897) (lf 12953460897)) (lf 7852564549) (lf 12886237248)) (node (node (lf 8191210140627843104918) (lf 7674512142180183867400) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 130306155323595) (lf 7449944145) (lf 837768490630152220))) (node (node (node (lf 1122313) (lf 7084387493895012302902) (lf 1122313) (lf 1122313)) (node (lf 92487031301390908245950482) (lf 8781713105571002810380) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 9002984002601856041108) (lf 3408153)) (node (node (lf 927828394321764486) (lf 116009215295500) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 855786745484361882) (lf 1062953976402378814) (lf 855786745484361882) (lf 855786745484361882)) (lf 6241755165) (lf 3187075)) (node (node (lf 10268893319) (lf 116010289283114) (lf 10268893319) (lf 10268893319)) (node (lf 117111747289221) (lf 1098976173398360114) (lf 117111747289221) (lf 117111747289221)) (lf 16040927463) (lf 927820693310242832)) (node (node (lf 1008911880453079184) (lf 882802293115224072) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 8117504253868195217548) (lf 13724936101521842143284) (lf 954865381221548060)))) (node (node (node (node (lf 1204359) (lf 954876376337989660) (lf 1204359) (lf 1204359)) (node (lf 11879637157) (lf 7674512144379207122956) (lf 11879637157) (lf 11879637157)) (lf 53331750412361) (lf 2023669)) (node (node (lf 7379382255801213173892) (lf 7600959383852160712768) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7852171315) (lf 8707601874500905631764) (lf 7852171315) (lf 7852171315)) (lf 9076798002143725928598) (lf 3326259)) (node (node (lf 114908697043081) (lf 950352989393338382) (lf 114908697043081) (lf 114908697043081)) (node (lf 11658900736126495391772) (lf 1098975077108449316) (lf 11658900736126495391772) (lf 11658900736126495391772)) (lf 15101304993) (lf 116559171977244)) (node (node (lf 972861642219094152) (lf 127558315540584) (lf 972861642219094152) (lf 972861642219094152)) (lf 119311039013061) (lf 15906726059) (lf 9298167898639304491024))) (node (node (node (lf 2483200005) (lf 102265185058846) (lf 2483200005) (lf 2483200005)) (node (lf 102266058326154) (lf 7674584201973245181964) (lf 102266058326154) (lf 102266058326154)) (lf 123709085573325) (lf 16980549869)) (node (node (lf 42333143965709) (lf 8265069196502723313736) (lf 42333143965709) (lf 42333143965709)) (node (lf 134152566636692) (lf 1062939682751217700) (lf 134152566636692) (lf 134152566636692)) (lf 1777817) (lf 3359055)) (node (node (lf 12013756563) (lf 122606553661476) (lf 12013756563) (lf 12013756563)) (node (lf 864796144299327646) (lf 1062946280492073002) (lf 864796144299327646) (lf 864796144299327646)) (lf 1990891) (lf 900827140072210486)) (node (node (lf 10551960982613777399830) (lf 1062977069569114216) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 15772246155) (lf 138554371817676) (lf 105563317338136))) (node (node (node (lf 2617319431) (lf 7600923348458071916596) (lf 2617319431) (lf 2617319431)) (node (lf 7449436199) (lf 1062946278478807052) (lf 7449436199) (lf 7449436199)) (lf 1728707) (lf 3178761)) (node (node (lf 5301854223) (lf 116009215262728) (lf 5301854223) (lf 5301854223)) (node (lf 1405158271937331252) (lf 1098971778305130538) (lf 1405158271937331252) (lf 1405158271937331252)) (lf 2056395) (lf 3309929)) (node (node (lf 117110136283269) (lf 134154579869812) (lf 117110136283269) (lf 117110136283269)) (node (lf 1630403) (lf 936856486444400708) (lf 1630403) (lf 1630403)) (lf 15638241477) (lf 13691805772)) (node (node (lf 88521357598865) (lf 936836692550746120) (lf 88521357598865) (lf 88521357598865)) (lf 130305886871693) (lf 202317388120144) (lf 1135006070465789980))) (node (node (node (lf 9740205143286557491204) (lf 105565330604086) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 133602945179827) (lf 882802293517877262) (lf 133602945179827) (lf 133602945179827)) (lf 581655) (lf 3359007)) (node (node (lf 44531361898509) (lf 950350790235832332) (lf 44531361898509) (lf 44531361898509)) (node (lf 1126002723126591642) (lf 1062963872007028816) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 16980386013) (lf 107212047613968)) (node (node (lf 10671546503) (lf 950363986388828202) (lf 10671546503) (lf 10671546503)) (node (lf 8412670170696942895236) (lf 8707908145663846449220) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040911047) (lf 7084360451406527102992)) (node (node (lf 352291) (lf 1071953477465128968) (lf 352291) (lf 352291)) (lf 8707854109071898083468) (lf 139104664576181) (lf 918839882200645660)))) (node (node (node (node (lf 1597579) (lf 1135023662652096540) (lf 1597579) (lf 1597579)) (node (lf 15637815463) (lf 96767761809420) (lf 15637815463) (lf 15637815463)) (lf 53331750412305) (lf 1908953)) (node (node (lf 9597722763) (lf 7600977398250670227520) (lf 9597722763) (lf 9597722763)) (node (lf 7852204085) (lf 1062946279015677972) (lf 7852204085) (lf 7852204085)) (lf 6510288969) (lf 3195197)) (node (node (lf 97317584773257) (lf 1062965520066510862) (lf 97317584773257) (lf 97317584773257)) (node (lf 35738356244511) (lf 1098968476816965668) (lf 35738356244511) (lf 35738356244511)) (lf 843877) (lf 1335324)) (node (node (lf 2080612379) (lf 130856850423918) (lf 2080612379) (lf 2080612379)) (lf 8560262142083443769540) (lf 16846250155) (lf 864774695634042904))) (node (node (node (lf 10000343173) (lf 9298059819944828796958) (lf 10000343173) (lf 10000343173)) (node (lf 1053944578863022218) (lf 7674593209172499939340) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 123709085573265) (lf 2072801)) (node (node (lf 112709673787531) (lf 8265069198701746569292) (lf 112709673787531) (lf 112709673787531)) (node (lf 65424767508531) (lf 96768164626470) (lf 65424767508531) (lf 65424767508531)) (lf 1827037) (lf 3318163)) (node (node (lf 46731190542357) (lf 14966718624) (lf 46731190542357) (lf 46731190542357)) (node (lf 105565935550622) (lf 7231979454286396899370) (lf 105565935550622) (lf 105565935550622)) (lf 8929278100447367282850) (lf 954870335869190202)) (node (node (lf 88521357615247) (lf 792710509358055432) (lf 88521357615247) (lf 88521357615247)) (lf 44535388872717) (lf 909391) (lf 9298113859841822457880))) (node (node (node (lf 11208302727) (lf 7527172400960118521908) (lf 11208302727) (lf 11208302727)) (node (lf 4228177935) (lf 7231979437793722482700) (lf 4228177935) (lf 4228177935)) (lf 64327403610181) (lf 3195149)) (node (node (lf 113809185431687) (lf 122607358771208) (lf 113809185431687) (lf 113809185431687)) (node (lf 3959840811) (lf 129754184548460) (lf 3959840811) (lf 3959840811)) (lf 1810525) (lf 3482023)) (node (node (lf 954862087049461892) (lf 950373881590972452) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 97926681079912863791333380) (lf 1044949474571255888) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906676901) (lf 14228676692)) (node (node (lf 123705863954577) (lf 7231862342004387381256) (lf 123705863954577) (lf 123705863954577)) (lf 130306960662733) (lf 16443662515) (lf 900819985864507420))) (node (node (node (lf 9731907719) (lf 116560447045686) (lf 9731907719) (lf 9731907719)) (node (lf 6863008549520194945170) (lf 8781587005880947834894) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1777863) (lf 3195173)) (node (node (lf 1225023080250851336) (lf 950357387305697292) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 483357) (lf 792727003911766052) (lf 483357) (lf 483357)) (lf 794719) (lf 107212584484888)) (node (node (lf 1253401) (lf 1044951123436044330) (lf 1253401) (lf 1253401)) (lf 15503794375) (lf 1908841) (lf 102264245534736)) (node (node (lf 1400995) (lf 7674728314962298044424) (lf 1400995) (lf 1400995)) (lf 100949364644900102929432590) (lf 16443547861) (lf 1135012667535654940))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008916274136809500) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 8781587002582412951560) (lf 15369412773) (lf 15369412773)) (lf 8191291231262545068174) (lf 134705544077493)) (node (node (lf 9731907717) (lf 8265006138411358617658) (lf 9731907717) (lf 9731907717)) (node (lf 1482805) (lf 882793497827508244) (lf 1482805) (lf 1482805)) (lf 1728663) (lf 3211559)) (node (node (lf 114908697059469) (lf 1004417075508805644) (lf 114908697059469) (lf 114908697059469)) (node (lf 532509) (lf 8781415881189735350308) (lf 532509) (lf 532509)) (lf 1826975) (lf 100066497314844)) (node (node (lf 10330573028832560988168) (lf 116010423550002) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 8486430125394151096454) (lf 1908965) (lf 7527172381168909221904))) (node (node (node (lf 872488965) (lf 8264952079822667284510) (lf 872488965) (lf 872488965)) (node (lf 96768164659336) (lf 1044923083876270092) (lf 96768164659336) (lf 96768164659336)) (lf 6510223437) (lf 16846315707)) (node (node (lf 11476787339) (lf 8265096213702441074752) (lf 11476787339) (lf 11476787339)) (node (lf 99517816152213) (lf 8707800032884510294036) (lf 99517816152213) (lf 99517816152213)) (lf 1777877) (lf 3178821)) (node (node (lf 7674566190327676371080) (lf 950352989795991572) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 34638576148511) (lf 882802295128490022) (lf 34638576148511) (lf 34638576148511)) (lf 1925349) (lf 13087522846)) (node (node (lf 12550627475) (lf 129756532932664) (lf 12550627475) (lf 12550627475)) (lf 8560262142083443753096) (lf 1024109) (lf 9297969744653746339864))) (node (node (node (lf 13221601413) (lf 9298167906335885885470) (lf 13221601413) (lf 13221601413)) (node (lf 7315218445) (lf 8707628891700623392780) (lf 7315218445) (lf 7315218445)) (lf 1008921229322191048) (lf 3162371)) (node (node (lf 112159850864778) (lf 123159127523406) (lf 112159850864778) (lf 112159850864778)) (node (lf 1107989974220161190) (lf 93469226237994) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1827027) (lf 3490145)) (node (node (lf 83418980840616371454885892) (lf 116012436684880) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106115691323553) (lf 8707908131370195288106) (lf 106115691323553) (lf 106115691323553)) (lf 7852630117) (lf 918841539252813888)) (node (node (lf 105014032031887) (lf 7674485120582419595272) (lf 105014032031887) (lf 105014032031887)) (lf 100344827939109294114947084) (lf 16040902862) (lf 954849988058529820))) (node (node (node (lf 11208417415) (lf 9298167918430513791028) (lf 11208417415) (lf 11208417415)) (node (lf 12886352016) (lf 8781587004781436207116) (lf 12886352016) (lf 12886352016)) (lf 9003002018649834406084) (lf 3195157)) (node (node (lf 7600770206283894702214) (lf 1062965519663857672) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 138001528610987) (lf 107762877497400) (lf 138001528610987) (lf 138001528610987)) (lf 6241820749) (lf 3309941)) (node (node (lf 3691241495) (lf 950352991003951142) (lf 3691241495) (lf 3691241495)) (node (lf 112713432342661) (lf 1071986465498316908) (lf 112713432342661) (lf 112713432342661)) (lf 7449944167) (lf 864770297587531792)) (node (node (lf 864779649745617040) (lf 7010528434717234380808) (lf 864779649745617040) (lf 864779649745617040)) (lf 130305886822541) (lf 13724936101522781798452) (lf 864793387331960860)))) (node (node (node (node (lf 1335429) (lf 1008918473160097820) (lf 1335429) (lf 1335429)) (node (lf 12282290311) (lf 792711609138135052) (lf 12282290311) (lf 12282290311)) (lf 1712209) (lf 2023607)) (node (node (lf 110511187435657) (lf 123157785346106) (lf 110511187435657) (lf 110511187435657)) (node (lf 64325255864371) (lf 792723704303091732) (lf 64325255864371) (lf 64325255864371)) (lf 2023623) (lf 3162419)) (node (node (lf 114910844559503) (lf 1098994316951322636) (lf 114910844559503) (lf 114910844559503)) (node (lf 1024053) (lf 1044931881579905060) (lf 1024053) (lf 1024053)) (lf 1585320401457348696) (lf 107215269134364)) (node (node (lf 720660063086346376) (lf 116012436815952) (lf 720660063086346376) (lf 720660063086346376)) (lf 57729259970569) (lf 16040960235) (lf 8265060158517142978576))) (node (node (node (lf 1409392645) (lf 100066161770526) (lf 1409392645) (lf 1409392645)) (node (lf 127555161342088) (lf 6272631652368769122316) (lf 127555161342088) (lf 127555161342088)) (lf 5436416017) (lf 8389566573)) (node (node (lf 7453250302387237781643) (lf 7600977402648716738632) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 99517749035156) (lf 882795697656070180) (lf 99517749035156) (lf 99517749035156)) (lf 15101272217) (lf 3293509)) (node (node (lf 3422724115) (lf 1062965520469164052) (lf 3422724115) (lf 3422724115)) (node (lf 106115691405471) (lf 882802295396925482) (lf 106115691405471) (lf 106115691405471)) (lf 1925351) (lf 12080930868)) (node (node (lf 10478164980977407000588) (lf 1062965523690389572) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 13758980235) (lf 1135037413930598604) (lf 100065759117336))) (node (node (node (lf 7231862348606289805445) (lf 8264979113515059462196) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 892941) (lf 882802293383659532) (lf 892941) (lf 892941)) (lf 1008921229187940496) (lf 3285391)) (node (node (lf 2080514063) (lf 138553498501216) (lf 2080514063) (lf 2080514063)) (node (lf 35737953558553) (lf 1044928582776586282) (lf 35737953558553) (lf 35737953558553)) (lf 1728715) (lf 3178857)) (node (node (lf 117110136283283) (lf 129757338665068) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115624206496) (lf 1044939578966605886) (lf 106115624206496) (lf 106115624206496)) (lf 7852564517) (lf 13087801408)) (node (node (lf 8191210140627843104910) (lf 765699906710355976) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 114912724082829) (lf 7315726417) (lf 864790088797028380))) (node (node (node (lf 40133852274697) (lf 102266795671606) (lf 40133852274697) (lf 40133852274697)) (node (lf 92487031319405306755432466) (lf 792714907807285262) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 9003002017000365523092) (lf 3424537)) (node (node (lf 927828394254614662) (lf 122606285062156) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1126004372998078634) (lf 1071961175657136190) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 8389369885) (lf 3219847)) (node (node (lf 12282175639) (lf 122607359049770) (lf 12282175639) (lf 12282175639)) (node (lf 8412670172896167502018) (lf 8707800049377184710706) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577798375) (lf 1008885487810871312)) (node (node (lf 1008911880453030032) (lf 936845488643768328) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 8707800064226900869260) (lf 16980549875) (lf 1008908577555300380)))) (node (node (node (node (lf 1597575) (lf 1008919572671741980) (lf 1597575) (lf 1597575)) (node (lf 11208532105) (lf 738678309214519308) (lf 11208532105) (lf 11208532105)) (lf 5436465225) (lf 2023657)) (node (node (lf 1138699) (lf 7822320312737077985344) (lf 1138699) (lf 1138699)) (node (lf 64324987412501) (lf 9002749779680795328532) (lf 64324987412501) (lf 64324987412501)) (lf 6510288981) (lf 3178809)) (node (node (lf 97317584773261) (lf 1004396184921784334) (lf 97317584773261) (lf 97317584773261)) (node (lf 1564735) (lf 801730897383931940) (lf 1564735) (lf 1564735)) (lf 15101272225) (lf 116561319460892)) (node (node (lf 972865490711134344) (lf 129756533489772) (lf 972865490711134344) (lf 972865490711134344)) (lf 128107132035269) (lf 16846282987) (lf 138548129792016))) (node (node (node (lf 4630683653) (lf 7527136360068471586846) (lf 4630683653) (lf 4630683653)) (node (lf 128655344099490) (lf 8560027917512914272268) (lf 128655344099490) (lf 128655344099490)) (lf 114912858316945) (lf 16980549853)) (node (node (lf 5167521805) (lf 116561655005256) (lf 5167521805) (lf 5167521805)) (node (lf 1499191) (lf 1071946882005975076) (lf 1499191) (lf 1499191)) (lf 761931) (lf 3457359)) (node (node (lf 7748434236364146507923) (lf 116009618112550) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565935583414) (lf 1071953479746830378) (lf 105565935583414) (lf 105565935583414)) (lf 1925315) (lf 954870335600754742)) (node (node (lf 10551960982613777399822) (lf 1071986467847127148) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 8634004080183119200394) (lf 1135037413930598604) (lf 7600959361861928157208))) (node (node (node (lf 2617368583) (lf 7822284277342989189172) (lf 2617368583) (lf 2617368583)) (node (lf 4228210703) (lf 1071953477733564428) (lf 4228210703) (lf 4228210703)) (lf 1990867) (lf 3211529)) (node (node (lf 87420906365067) (lf 950350789967396872) (lf 87420906365067) (lf 87420906365067)) (node (lf 1531963) (lf 107763951992900) (lf 1531963) (lf 1531963)) (lf 1663131) (lf 3342697)) (node (node (lf 810731505810817156) (lf 950352990869733412) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1663171) (lf 1044942877501489220) (lf 1663171) (lf 1663171)) (lf 15638241445) (lf 13826023502)) (node (node (lf 106113677910169) (lf 1062937482117349384) (lf 106113677910169) (lf 106113677910169)) (lf 121510062301381) (lf 1990771) (lf 12080021532))) (node (node (node (lf 9740205143287027277830) (lf 9298059833138968330294) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 102816485367955) (lf 936845489046421518) (lf 102816485367955) (lf 102816485367955)) (lf 103367511432038938879508502) (lf 3473695)) (node (node (lf 44531361898505) (lf 950352989259120652) (lf 44531361898505) (lf 44531361898505)) (node (lf 532539) (lf 1062977066146562152) (lf 532539) (lf 532539)) (lf 14832804045) (lf 878304191582781456)) (node (node (lf 12282224791) (lf 1004407181917274154) (lf 12282224791) (lf 12282224791)) (node (lf 8412670172895966150788) (lf 8707908152260916215888) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040911015) (lf 9297969740255699828752)) (node (node (lf 417827) (lf 7674647250169005228040) (lf 417827) (lf 417827)) (lf 100949364644900102929465414) (lf 134706483601589) (lf 927847081589604380)))) (node (node (node (node (lf 1335443) (lf 14227767324) (lf 1335443) (lf 1335443)) (node (lf 11879620745) (lf 87970325921804) (lf 11879620745) (lf 11879620745)) (lf 5436465169) (lf 135256306680024)) (node (node (lf 10403029131) (lf 8265060184905422045248) (lf 10403029131) (lf 10403029131)) (node (lf 31339638464533) (lf 1071953478270435348) (lf 31339638464533) (lf 31339638464533)) (lf 6510288921) (lf 3350935)) (node (node (lf 114909770817673) (lf 1071979316391034894) (lf 114909770817673) (lf 114909770817673)) (node (lf 4362592311) (lf 8707800041680603316260) (lf 4362592311) (lf 4362592311)) (lf 942183) (lf 1597468)) (node (node (lf 3959676955) (lf 134154580000884) (lf 3959676955) (lf 3959676955)) (lf 7969930299079227113608) (lf 15772246187) (lf 954846689523630104))) (node (node (node (lf 11074084997) (lf 8265069173412979130398) (lf 11074084997) (lf 11074084997)) (node (lf 352293) (lf 792727002301153292) (lf 352293) (lf 352293)) (lf 123709085556937) (lf 2072769)) (node (node (lf 112709673787525) (lf 116561923440716) (lf 112709673787525) (lf 112709673787525)) (node (lf 34638441930791) (lf 1062940782262845478) (lf 34638441930791) (lf 34638441930791)) (lf 1810643) (lf 3375457)) (node (node (lf 46732801155093) (lf 14161281080) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015844192414) (lf 8560145027595900534826) (lf 105015844192414) (lf 105015844192414)) (lf 7315726437) (lf 1135009371618508858)) (node (node (lf 105014166282395) (lf 7010393326728413020168) (lf 105014166282395) (lf 105014166282395)) (lf 59928820162573) (lf 131407344877774) (lf 116558433779736))) (node (node (node (lf 13355786375) (lf 9298059832039456702516) (lf 13355786375) (lf 13355786375)) (node (lf 7449600039) (lf 8560145011103226118156) (lf 7449600039) (lf 7449600039)) (lf 64327135043605) (lf 3244301)) (node (node (lf 113810124972175) (lf 116007603994632) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015911276715) (lf 130853696176238) (lf 105015911276715) (lf 105015911276715)) (lf 6510321749) (lf 3506545)) (node (node (lf 954862087250813060) (lf 1004417077119418404) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 97926681115941660810297348) (lf 1062963873080770640) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443547845) (lf 1135030264486920288)) (node (node (lf 123708011454623) (lf 7674584199774221926408) (lf 123708011454623) (lf 123708011454623)) (lf 121510062301325) (lf 16846315699) (lf 918834384642424860))) (node (node (node (lf 10268778631) (lf 9298167919530025418806) (lf 10268778631) (lf 10268778631)) (node (lf 8929061901273753084066) (lf 738678309751390228) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 2023641) (lf 3260709)) (node (node (lf 1225023080250834952) (lf 116007872430092) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1024059) (lf 765702100364902436) (lf 1024059) (lf 1024059)) (lf 778319) (lf 878304192119652376)) (node (node (lf 31337759285257) (lf 1062965521945559082) (lf 31337759285257) (lf 31337759285257)) (lf 13490512007) (lf 1621353597059760200) (lf 7379562399781945344016)) (node (node (lf 1466531) (lf 8707745983091911983112) (lf 1466531) (lf 1466531)) (lf 114912858300559) (lf 16443547829) (lf 12885426204))))))
set_option maxRecDepth 524288 in
private def p20613 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f9e22984f708d52f96229846a88cf0d8c2334be3886e0eac1f64be195be2b0c12a8abc97bf154c2d846c988a6119a363c6c90d8d28062c78a0097bb0dfc24a4bdb8a02033c0dc4bd984e20bb25ebc27105e12f5625a8192978f12d45e34bd38346035c0e546a18d8e1b243504bd18c1e05dc5e7c27105912f36199817717092f2e24f850e97930dec1d24b99896a2f2235cc451092e118c5cc8b828cdb1ae4378866c9793075c0b58192978f05bc0c946738de219ca1dac1a9076a136a2dcc5030b712f0e0508674977f166c2e045798c1a15e25dec043019128062a985b293fb041406049df93fa16c234ec0ab09b5032e00289df047e27ac50089c303fe00144ef80a104961a72063c0c70016032a355c5770b361aac1094bb78b2a08da5dac5770b812ece03084949413183c503c4b10b16187a502c0a70471280e26d8b7f07a60322357c6bd0d5d2806002824913bd27f629285c093f703244fcc3d507d2136a4f1c37d07492756099804302ad271e2b4857e8c93028432448e3871215fa470c37f00451ba61a8845f06bd1b9625284948af315e424a46d38b1e16c2366c1a9034e008a323c5350b81001e3238006800b00144f7469d812e2812349c1a705e11a462cd8b8c8d1f07cc15d826a8d0b15742d8437786a60f9c1bb466b86a2153422f83608ccf0f8c1e884da8ca31bb434745eb89aa0fc20a3c5eb028e1944373465d86a60dda329c0690929193e35686d90dc919360fc8bb68c971bb434245238a46194c36645218b22164c26d43a78b1e170216ac179059903be0fc85610bba08240068280800b27e437489cd0536085400240978b2a08e2002c9e3000a025c07789ea8393193c34940ef83f227ec12f825d1765025e00289fb04a2278a002c2d5140a001412289ea800b001450482d50ac2278c0f986e9139a27e40fc865d041208841548a0313ee04bc15d80ef012e029c05089c71386015c01783a70d0e19343258691000e148413640ef939a27dc09781f311c2238c11c82350a6e167c2cd82d705ca281c13486910c9a1a1c1d3826100a2271c01181370922072420280ee8cbb2814022824f13850b564f180051412158431a8bbc800b278c16a80050442280a002c0050c5a18bc502855d177900162a086e9139a15a4002857f071219742f686e50c9e1ab42f186670d3219ac4fe469986a601342b183728cd71ba44e683890cba15041a88359006e0d8433585a9140919ae2ae8a010b65199e37489cd0772199c4fe8351006e0d82333c6e911c20d4c02685630d320dd232ec45b08be27f418ac353009a158c1ba400593f2150415f89fb177e27dc37489cd03f21b44326865d0cce1a7437185ed0bce116c22f85d713fa0d4c026856306ee0014502824f048a17244e189eb140e028416f823c800b0ee415b83e7138606b4002831505ae090c14289eb003219262ca823a800b06b401789f906820b3c0a18005017603c413342d593c607cc37489cd0442280c2a0856905aa116c22f89fd06a601342b18375071215fc36786d30c92193c342869b074e015c4ea89c685ab278c1108a030ad227e42a085e30dd22734470866b13fa0d4c026856305aa15fc1c4837506e61a6627b84a708d50b562a081f30d9e1b4436986490c9a193c34286670dc61a6c1d385ed05aa0004001830b028d19ae37489cd006e0d641a88221140615040f9866b0c921a141d38057138e275434c864d0d521b8c1af8bc30bd927564fc82d506822ed44ea4bc38c5a2f0c3178a04978b129c2364bc38aba16c4500c58f0b2a2802335c3510a821a9c37083610bda0ee42d2862d0b6a2812328c6510cd52f062ca85b2977f27e415d81f30bb21ba44e6812f04da1a4432686870d1e192434b822114060e9c16a805713aa0d044e38bb58216099a374c1f900922ed4502855d041208541108287054e0ab44f18a0313ee28242a086e90c5a2ef62d8858f0b2a281c12a89ea97771a1c3778690976b2eec5da46e98bb207dc37489f8976b093c4e18049042a278c5de89eb176a030408b89d4976b02745da4bbd83f22df412789c3014208e25ddc9f9050e0a9c15689f7141218bc0fb85d90a8e1ba610a822113c6280c15d85e70dc21924342868f074e000c13646ab802608e21fac48105990fbe1fa84c107dd197e32f86e90d552ee62cf80ad04752ede2b085dd050600341044bb584a6271a5d9c9c7140e029c33ac59b047116e627884a30a3516d62da85270b7103b6379867481d703ac00980ec815302a426d4bb18a0612ac222851a94032ec412a8a07071628025d8c9eb071627a25d7c503086a0eac20345c78a0a171a5d6cb1107762c325d5c0a101812ea62cd85c2974f167411c45998b3216fa5d2c6290c4e14f25d1cb8903a62e860d18022874f15a410643a1874e11f41d045998b32165c26d4b9f8762136c2cb840c973b12cc0ca4b9b8966065a5ccc6c1172f1bc435c4b95834602ba5c9c4e5035e14345c8c6730de21b025c7c3b308192e362b685c0971714141bd83ab0866101a2e3c37b08151716312863a847b166c11e42ef8b8e14bc2e24199896a065a0c7c1990902063a176c2ef09b20bb25c4c1710342074a5c3c5ab0b5a14f23f7c30705ee1fba5c2c1a503992e0e27e849709be143a5c0c16703692dfe04f80a309b52df629c8527009208225bdc1330501) (ReplayFast.packedGroup 6 0x68461f4cdf8342136a66ec3a90405336e2ef8280988f05d46234cd98b7a230a66bc4ab088a0e9266ac5350b65334e669823f049228fa669ca3104862bf2668ca5904862ce2667c049199b1584104457186560c9441a456f8ae215bc24a47b9892e126c24c87b899971574104418382ca060a664c35b08c1331e1788b8f05d9331621883fc996f024c0b78b9a97b732dc1ce415f82ce2f6a0adc15f001a056a27ec13d09f915ce2b982129987002c04a4cc1808a030265fc33117a132f62ca8684997708641584cb9814208e265bc0410cb932d61ab84da996703540d94cb182c20b22657c66301f932b626f850c97b70cac5ed4cab8b3e02b411c4ca9865206da5ebc1a517ad303e1388bd705660ac40988c0e994f011410445898b0a162429e4c7781a231dc1014ca581a206ca60dc19f0652306a651c6b10d0532862ad8372993f068c07081ca993b0e1c24a4b919722143a64dc09d0181326621d8c9786f6101264ac60b0bc1324e24981929923135c1f84c498abe0dd2210c4df092e10841ad8c48991f03740114c4b9896118a646c3750ab60fc2645c08d031d32260468196990f149429385c0990b11f424881949907161c29e4c818756103263fc4b5032931f62b1865c98f7124c0cb4c798d6e1b1261ac16b032d30b62088c34864f0c9c0cf8c2c98ef12ec0d94c7586f6112a1e1c0b5078531ce023837298e3027406244e989d204fc2f2846298df13541f94bdd80c22f72636cc1909b51bce1f080c489db178c37943c389da19cc35981af09760f0a635c043018131a61d6853c8c232e1c1d683ea84eb184413a85e098cf2dfc0624c6585d6136a631c1a503a531060b98c4098c3029c33a4c5f86f6101a53ec5bd01a629f262ec04106e1316e24081d298b3161c2ac861e98af15642d84c55875a136a376c1790dd9314e0b1819d0365314607686bf0a1d313e35f80ed0365313604884b10b16309a625cb970d82143a624c461172e1b042864c4782e2008a622c1d11887072c0d28336950f0d6c5434c4184e604da61fc171026d30f634c82b4987715541b942d5841e0b5261cc0a1019130de0268563041130d61d483f6986709c41624c318122162c5cf83a4985f14243224bef8756101a5dbc4b10b162e8e1d18b9f891e187a5c9c3cd09b51bc62c583a08ddf183c30f405f80be12521b5c36b0d911bb60b98022829b12a40a646e38b1e16ca27ec4fd17dd1b662838ba28daf13f45c946b989be1ae2355c505173d144e0fe8bb68a0307f435541b78a0206da288c4fd0a2509b60fb826c84d707dc135426f83ee09ba134c1f704d10d761a8835c86bf0d441af436186a20d821fcc4ff07f1118e228846287fb13f428841b38a0206ca0dcc50103710fee27f83fc87ef13fc1fb420389fe0fea0f8c1f104051af637786e28d531bbc354467d8dde19f2359c6f10d651a7e34f86d68d631a7c35846598d7a196234dc6d90d3519a636c8668800f1bb4003420d8ad207ce0f9820c8a1713f42854c2d82ce06d628081b49857127c286c4fd0a190a0e16f82370a6a08d400c828288cf129427b846697e305ac0e64bc38a062fc2335c0370cd528160fe8a04975307f45e1464d85521932077c2a901dd2e9e2bb8ba8971f07f45d349f78a0a2e3a11ec1fd047908260fc820886df0d4c1b7437586a60dd22f0c4570bc104de22c8136842707ec109423583fa08d228dc5030a3511be229846e88d3114c234446d88a611b21dbc357076d0dc61a9837086e70d4c1b944078a0a101a1c3c355070d08de0fe8236847707f411d423983fa08e2204c50508111016282840488171414205440d8a0a1032065c0cb13ed0a0e0ff8282850b07fc142428183fe0a0213ec1ff04f909fe0ff827e96f707fc5bd4c2982de06620e8c50703a1072e28381ca970b141c5c241cd8a0e07320e7c507039d307e2558c1e980b0ccc602464983fa19225dcc1fd17712e262838b8883a7141c0e94c2786f610ec1d24c2587560fc2611c441073d05360c98197029a02125e9c50717a5308622f899e983f140c279843f0a352f2e27e8bca81af035c06d80228a1f13f42874c1d833a1a9260dc50102c606d260cc6230c4214f260bc4c509b218ea60ac11907d52fa6283837b08762fa2235c4a908d5304e05f802288c3114423046dd894e1b72608c1f90561303e02481588cf313940ce85010cf111ae302846a8ceb07f433a4b8183520ebc26d46f388a204e423146a58a022e02331c6a50cc51ad637986b4981b15b42df4bd78c4a2f5a5f9c03b0181025e0fe80968dbb114c5f9446788a6119a36dc6dd0db52fce2fc8bf288d7114c27c846a981705ac28381d50396065c0c980d702960212604c4fb0c75301e0aa814f004530162838177034a074a601c491091e0b22600c4f90c752ffe1d584da858f054401142c5858a124c1634bfd8952064a5e6c4c3098a0bc235dc50717990216042807b004511de37986bb08ed1a8e35286a28d6f1b7435b418780de061a5c0c32b170111ae0a9846a8a171274215850a97f72dfc0114bf980de06025fac50717e92fde245849317eb0cbc5c24bf389f211aa5e5c4e5179519e65e581630d9606d4352867897e313cc221851a97df139424f8bcb03061bae361866f8dd619ba5f6c60d0c1614f25f5c04302ae00640644bc588a62f125f4c0df080d)) (q (ReplayFast.packedGroup 6 0x16f466e4bc9895610e45e44d47962208fc59a4d3d8476149c1044d3986aa115424a4d298b52174267fc383088d04de13b813699ef11e42438190999f296422f8a12826f05a409b4b0b9616092c5ac4c9388fe324a664c16d00d51e460ff81fb05951c5e1bf806a86330c7418c47158852109c20987908e0f1c5438b802280f31c24383802280ef01dc0008078991305bc6444c5f856a0abc2ee8284905f10ec62f44e789ce332218cc319105d1a3e20d8d3c851f0a3c3474b8982e22e2249ac55f12690ece1d98d38990702846944bd7814e08d24a1c33317ad13a624d84e88dcb05ac37244a38946250a5b7c2ad199d102e2058409070633da285c50b08561b1436d85d492a709c4103820512a51b960eb8bf4882b114c37243f7882a0de41fb4b05834a141c31284fb09b526ae0d281ca810b07540b5819717a602124d4c40d088d13c625184f10d91262e2e0840c93070d4c1aa84b3074525de5b78b0492cb08041258a3885cb0b9426d4963894e11a24adc4b508aa0d54307816f09291d1e3a3835b0e91254e162820f04221b345d282f0929f03641d98406928713c4234493588ca0dd248dc5831905165e2b685970a79244e2d385d0921b0dd41f542ab84ae0aaa485c95b047e25ba480c95b049626621bbc0470ab60dda12dc25704b60aae6ba895b047e092c4b78d7b1331096e155825b1ae235322b8c5370471096e153825b055a15c42898d588ae3122c26582a7055a178410381f9099a141c1788d590b2a025c00e853d1ab6084419e42ab84ae24f212dc257099a132c17a8d4b0916123416485711315095e28284cd09960aac12d831705e6260c48082ef04ad240628285071215096e12d82ab1202352c1a385050a0e244c485c26501d524062828507123603ac085894284b70aac48089771a8e096a480c2ab1aa923be486824912c90aae15588ef1a92351c2ca8237099633fc13c8239003a2404050834d1ad12406110890091df0aac1a6894f126a093c477804504ca2eaa479c2a705e10aae6a482ab11e62ea46a989431356254a480c59503fa122424582150aba15ec29e48f38556352426584cd12020bc44798d470b2a08e400e827903fa12242458d690aba088429e82150af523ce47982a91ab10aae6a48d5d022e0aac480c983046e24042ca824f13510aae6ae811d022e35240fe84cd09960bc413c8d4d054e0aac479859504720074485822d0aa6160c29e490b891611ec10e861e91e7258c479824b1215354e28285071aa535266a483491acd35261a48d651a920ac249ac94f049624d26bec1ff03fa0bd26bdc0a1012d358600780c89a9335846a44d798c6a187a6b6cd6d03e135de05082349acf141c10a8d67067935a66b488ee84df17641374d7591f609244ad4d718a06141c6b881ec9a9b140c246850708f635324b1c24912c535ce110861e9ae302340f54d6f8d0219640384d6d8cb21a026b5c52f0b65258e12789629ab3132c25e863b1ab135a612489349ab3140c32245718a0e15c46ac88749acf122c24682cd059635946a549ab84c6244a4c1c5071ab220ec6ac888a923f014c039491781e6014c038425784ae245c131898284af096412b891e84b7096c4d54d658a0e0b7c19d4d638bb2179a6b0c5031abf18d43224d5d8a06141c0f64d5b899a132c245848d0a0e0bc4165833c90770ca441d4d598a0e0c8c18d88349aaf01540f94d498996140c25e8d490c8935561a48d4b8a0e352c19e4d53820a03aa6a5cd4b0675039e04e80e6981b166c6064d51814e08f26a7c19d09ca06ba6a6c19503d5352e26684cb1a9534c63008d30995b125c6564d4b84e20bd26a4c5fb0c751a3634f868c9a8f14141774b8997120d2c0e5465f8562119415740bb80660d7432f80ba9a8b16545024d4380520e3433580731a831ac432d4aa19a822a841508b169a830a4c1488a92895f12bc0f18bc2840716f420d82029a7f177414048af884e22ba69ec413082e22c2457c41b085622ba69dc4a709f217e43644d3981c22e52636c4fb18d90e6e1cd855500820dd2698c4b502a62f9c698846c974712c45d14d37826202940114d35893a1442699c1770662076c0e845878b0e187a347c5d90d1d34c6307816f0c3e0654697c0410aaa0e6c1b94d2d8b2a34ae2ae85b29a5301140644d278222047c1f64d258db61b12691c4f909f61972690cb0f047e2cca68fca5304922c3a5b7c243047e28d2582ca4304922c0a523c2b502660a1251cca39048609245824a39948e08fc51c4a5b94b6093c5b74d1d820a046c2034d1b801600640ac4d19801200540ac4d17803a00440644d158356136a584cb2d047e2c22689cb0904962d42688c6630d95343e05a80fe9a1b286c11f8a169a172dfc6354d098b3608da683c203096e1432682c4e1084e1432115c1fb03f208aa681c04908dd3406024804d08d1170e29985370b8533fe17682f1035208e267ec1a503d133ee26184c505e533e62bc821299ef0ecc01143b78b260eda67ac4a507493386021804708d1035e67080d7174333840e881cf02ea2e82679c08700fa008a678c045199533be04e80e899db127c2874ceb89aa0faa674c32f034a0bc2673c1a5039d30760768c1c99cb120424883a289fb058c27e4ce3870603742034ce1834205c40e645e58bca1ae2625c4df1895328e651835c987f) (q (ReplayFast.packedGroup 6 0x2bdc1c78af09c3f090c5674e1d849e090c5684e1b818e386656182431439051e22f8037025e176414b81469c2f2b741238ac29c2b02340cc4d03809a340a709c1ef03da05ac6314419988e12521fdc37908320fea13ac62104e9118609e84609c2312c41cf4e0f834a136a632c2e918c9118e27584629c1b129c3644e0b8c02352a704c4eb027a06ba603c58b1bf92f966038be49c0f13e426d4d9d89f63672702c08903290f0e1ac8139078534fe17682f3034e34fa701c0fb07f93806247839e9bff135c262844106ce02fc1f64dfd89620e925a0c1ff03f60b12549c5431525147e28f81f293d72d041c789ea97ab024c5cd414b82d2052c5ea4dfb84e20cb461982b11bf308541a74df79772165434e823a9beb03cc0c04b53943a03cc4e84b4f969e2d4c2e48b509b4b05b402f4bfb8a4a36925e8c16917f50ffe0e383fe86670ccc5e84df3894e0dd26f8c117020a072a699c0df1a6537be0d181ca9b0b031c27d8b7e99530cbc19882848d6f1adc1528d84962f0a8c58b4c95852a2c722f8c53d174a17c413c8c948a8300a42a0838f08be0d7c654857e9b37183c1644d5b89e6366a02cc05903a12f3e3078bce810305b40408b9a9887121c23c81949633356c2378be507ce12946394a8b96322a1414e8a8a96330a6c1528aea8aab15541ba464f8c9e17b219ecc4306792a8e56f8a7104c22af2224c40d089128e6060809f03950a4651c82a105460a445514a3994720a4c1528b1894732a4414a8a96945f28e41278245145d051609781449bdb15140f841938576064a0c1c2cf0305061e25081869a9f12cc470802301020e7a6a0c1a10395198606885fd0cc1050e097814299133224688cc75089d322625884ad089d0ec61d8840c989f067462783fc946307e40fd822684db13946a786730d820ff2047c1e1011e063a07dcd1101f5064e32586511aae147c13640778a860e3c03b8d4106b9016625a81970326016401e8d368c0f1164229815c8bef3224518420f865a37ac13882ed058a0abc1588211041e301c30385f7046614f26f5c32d12a52db62ce823a963b2c7458c829916d92c761448291163925264a3894909b533762ca859105e53276202840907060392644c24b04922952518cb11049e28c2557cab914fe117c55745798af2327263bc59d046d302e09881569793024c5e44345863e0d12552c0270a7e0f04549c38f06b91ade55282a31525021660581a1010919de0f08c88897306e40db8473097117f635a80ed18ed11c633b8cdd0d6e11c41fd436b89c60ff218ec5fd094e0daa18cc31d0631139e24c84e6971306845c4495383f2254a6d3cda707d916861d685a09bd3162c1d14de7855217743044de582721ae26f1c41b07f937862b086089bbf155c6eec04904111bae37581809bb715643044dd98c4e18a448d8ba50c1a187a6ebc35706a60fca6eac45908ae0a026e9c483080d142e1c7850a9ba301b45db43f998f20fe26e7c381080d35661d58d589b9b2e2c42a4895885622526e5c4b10c3d352e2538be698a310ec6a540c5808a03120cfcc51033d37261d780ae8c0736bc2fa853d0c0636ba65ac4551969364e03f8d92864307fc1904dc781022e726e2c3ab0811370e22c8457050936761d58d9d08192ffe2828bfe86db0db42344dc1869a08c26dfc48f00d532a635486d098ef034463b847507f5067e0cf8ca89a0f0eac2198c96897312e42864c2b836631dc25c86b50d7e30aa66ec67701da1adc35f8d069953033c6544c7b85fa221a5c8c4e51722353a44ac41b11292fee243816d17f521b666e86be8c2311fc63d4463827a118a194c32910d917ce5bf80c886c713ec220809108ce0d8c2f983a10b0a18442c44dbd97ca11bc25286989b770eac67148938856109c4494db98ab619726dbc133009205726dac4fb0b8924d602589349b67083c03547df86b61f7a6d8c42b0a2130b61bc8d350d7e1ad46164daf84ea2e1c31d4137829604da600c6051801365e0b18d969b5b338c3664dab8ab615643644da98086056266ec6b519b9369e2ad85b097df10dc5f74da58a5e16c25d9c5390b6101960328bb29b4701640114137834e04da646cc8d07d9368622185b89b3f0eac21b83f09b3b120c26d4d9b886a146a096c09d0259100620084949b330c8c0db4d97833a0c8c0da4d958ab60dba6c9c16f032936460498b9c9b1f180c2fa853c9b1b12ac1bd8439073d23861aa88e08cc3198407d4bdb88720dec2558bdb1791362e2d483c68ddb1bb40114d898876171a66ec41301aa3372376c6ed041e01f406e838300d5361e04883a49b0b0a8458e4d8384260e042bb840c931714cc1aa853706ae262a440c32b110131f60268c7c93b305fc4ec4d818092332a523ca47056135fe04e80e499ab149c294862a896f14b429c85b2879314a466a43c5878a12dc1e44c3b88fe12041654397872e30ea6b8c13305e10ffe1ff84da9ad311fc24082c88bb7176c3154d6786fe020c1d1422995d22a240bf89d680bb08a402e82309acb157c023865c9abb11ec26d4d5b8ab2156c2374c8f86fe0e92062c0a10189036606c8c8e9ab30e0c2064d5588fa01aa6a9c33f069d0fd623f83f49a9b14941094c75874631d41d04d4b86f6253a6a4c409081a0dec227405d80ba084a190c1f9055d0c76190831d10dd0c6618c883499bb) (ReplayFast.packedGroup 6 0x384c67340c3833a06da03cc07901861d820c3c00715b9030e061863d0ec60c2c38f40c3818601e43b04167869a295a068c1db1525030e321874e816b12b470f407980f202d4061875501a212f43ab84110b7a061c0ea8c2d0e061d4c0b384b119be1ce20c3c6bb0e72059c4fe870282cf127c1a286a11a09034625e81a50eae0ea43a781db0dca0cbc0e78703019a127c1018c791a09030e03c87550eae1044270872710da0ff205ac0790eae1bec28485370a66112c2df8011003a030c20e87550e3e02d42de8a66819712c41d1407980f2059c37d40798eae01e4065871f0b7a11ca065c72701a20d5c22a8b050ec61b9438f830b0e9d01e6381846302ce005c06885c3003a2c7424f8757083a1424277850d0d96198c361866f0d7e00440108cb302b2059c00b809509fe113403c81650dfe114437b871106f201bc0c38477057a032a37fc75100de034c07e46f782ca1b0c337813d09421d4a03cc0110042007400b873500f21cdc037813d1399118e24f8757083a14242e184b119be13bc28686c30cde1b045cb8cb3093e0d4c3ae871f0e7204f423181650bc637440c045c38eae1c9c24f841d0a1213bc28686bf01da058c652819d0e3d03460b38de70eae1bdc20e85c30e761d04361866f0e861bfc38687210b7a0342386c49f09620d4c1aa8cdf0e6205942c583a300da060409c89630e7a04f438647439bce059c2e187590e751d061a98cad0e7a34ec1b587408b8714246f387570dee10741c4844d1bce1bdc3ab801d002e03a42e18a7c82cf059c25ecde70e85059e0b38c2b097a12d433b8d56897b256c25e816f096a0d4c1ab8bc71a4e06526abc1671856256c28483530022008412d815d1a761912627c123022e0fb2615c7570a1213bc615871f1bc61afc07685fd0e05059e38f8c2b0a1213bc3ab841b0e72059c06a8c4e985730ac3934cb386a6004401084a709ee1b246ab896389ee258a615cc2b19661d3c1978a9299671c7c1ab8455160a0c2c3b14c2b83b614241ab8455160a19122fec163033a32ca068c16301a210742388c2a88e713940ce841d01a211c42fe8472963b03a46024b1783ba3682517c06f145e12c43a24a2f86a60d54036806f1bd21d124b2c965145d260e58e8b17053a2c723acc0930b16260a277cd630e3213bc27587589c6312d433b4d6389c6358a6f3cde70e9e18fc3b183010e3d387e0ee8bc29c2b07544fe4d6389ca137c6b14de785f21c7a3acc3530ebe34ec3ac4d6386a60044010801d002e1c1c69d871a89470d4c0088021094613c46abc60102ad32d63128cb49a73129c3078d38938f129c4e3485f8c02217a65ac507034a32d242fc4a910bd34067198e3499bf183c28381771a712ff626884cb092903ee07d850c97f316f44524acf89f21b22562c119018d139e2b08de68933387c5134185893206142734aa982a62ff2552c13b150915ce113857304612a4e132834e940713ec5ff49fd82d638521a2c2cf0689274e1d283a106ce238213ac5f504e9273e0058208938f1804236485f82a611b2374c1531c1512862508bf88dc334046664653838603aa2bcc6530af11b3e22c8cde8d1b0884158466d805a2a4a239c1b30d7e11cc28645ed88820fc20c2c66d0309151e64e80ea872f0f6c1cb453f808e280a0a2c17f13a504be25486c8800f0914563812f159605141c489fd1552168c561821f042a273c55d802d00aa14fc0038b6f05520a1c718453f93fa2aa4561812f043e2edc0a2445b806e1ba2097c9fd155204bc4e7821f158504be56389fd155201342b18209050e05141c4845b15aa2dbc1548a81158a00a40bf812f1586085455d80551ac5116e4fe8aa908b62aec10a8ac288b7151c4fe8aa9028a0e2402a845b150200a40bf80750cb61a7c5618221138e2b3a0c9c12f0325116e2a389fd155201342b18209028a0e241538ac505762b0c1108acf0ad21a34106414593fa2aa455289cf1586088410a8acf15762b1c29f85690d9e2b2c2b1804d06ea082422d8287028a2b5442f82a7158a18bc15d85ed1aae192c370485f809a158c104814506ea352c34c4145850e01342b1837508b624d41548a81158a00a40bf812f028a064c33246cf958627f45548221159e085455d8569154a273c02a8ac7005a0e3c367828710be2b545b782a91c632a04562817f025e358e03a81930ca9217e143838f0a7e18bc2a0857f15021b4415386bd1ac62b12367c5a313fa2aa45528ac304422b3c29f8215157615a44e7838f005a0154563800715aa0a74317857f10be1b3c36a863f0c961964429820d059e01d270bc4f71a052a9656189fd043e2aa24fec5a31c650d7600980c084df046c13341f5825e09ba04dc09d13f9001e5b78561199a329c012804d007e0d7470b8e31044208545528ad115122bc47108af704522afc0fa809b06a215a402a80750caa192c0038d57025e0adc0778ae4954b091c5408acb159e2b1c55d838f154a05fc02a85498d62196c03a435d942228745148a231376088410a8549144e286450f838f00aa05fc03a86570d5216a41ae4e1d9c3a286c1228a289c6b2aa41228ab49c67092c11f8ad09c63275c12389ce9c5f090c4e74e2d8ad2355a715c24304922aa2714c5350c112036714880c8d1b1a342bf4e29816e1e4a713c6350b69389670d8e1d0b6a388e31f82669c43)))) (q (q (ReplayFast.packedGroup 6 0xc8200dc01b1ac105ce30982b3040a08440ac8173059521b647d824312dd003600c800d019120c601d80c8905b114c70346e1968234cc03c80d6895312a4370479188460d6c1e24763800e2b423acc03b0d4228e23abc0ab03951b8627c8c370dc22b3a3aac4f908dd1d4e11b82350a4e273a3a0c6e10d911cee09a81aa84c7098c53c4737801a04d44fd472980320034060403d831600f40ab47218ac2329a34fcaf715e20e2c57a469b8b92289a343ca2b04be2862341c4310ba91a0612a8ac88cff069417946478a62191a33ec2ed19b60bca33dc67b155a0a84542467b85320a6c53f46558caa0a8c14e8aac8cab2bac14c8ab88bdf05b46e345c384f217822bcc4f71c1901660eb816b00b22fc22bbc37308d915560048265040a15ca2a7c091176d152e63f818f02d607b228fc4c11a910ef62e58adc8653056c38182b0863308e465582370352136a126c319049a0c941958830849b0ca441640e9814e03a2120c21f07b20902000c4950a3e0ef424a8453021e04240008241862a08841d24001821624cc120824d000235144a643bd8216043c24a83bd128d15162928d6a877b125428f8105021e133c25f83ed02120e7c08588d5128a0e341de88b28a3f041408588ec8a3b17bc2f0446189f60fc213dc27b0bc10efe2538494873713dc61242d185a22a921cbc4fb07d90dc664d800919dd0d060a0813b0f6504fe09f87f8867b369c2da42d98af20b3214fc29d05361ae2100c2010e6e26c2145c1c3021a07b2135c92f1372117c4d7422583fa115c22a85950aba14f210dc58f0417156431a85b08083114c24184791b72365402083a484030ef41df41fb890a187a0f8c2a90c3d00c64b6800180622364000895703e22dbc4938029042a08844b3897312fa01542b481fb12f20e3c2e186550c9607cc15b82bb01de25c20fdc0550002255c5b789270052114c18a8c3707120a1c15485c30e8225c20f8c00112ae121423c8d72806b158430f40318002087c4ab400192e600044b6402b8246099a000c00112ce00ac4c0857703f6115c22a848508f21d542c78c590a7900ae2dd8035005600c201ac00112ce08744be821b0b9a17244bd897f1272120c23c85190246112c22683d9074500c62678483081a1014087826680570d3449c4003890a11e430f40018532000422980030d02196401585510a96153c2a2897912fe26144be8377073623dc46c803100aa07c40398071071205fc49a89268057000401580350e7624e201ac24911ee00d415d897103fe00ac3ac820b0402089a015c24911ee00ac112811112710896112893884d30d2419e422592da1ce4000402b800600ac4bc8039122a015c000824911ee1a0432c88d9044a24e439c896c844b114c22c80f1053e01c4493817d1b5100d649c824911ee000c33f869b0cf6192c01a82d302fa1d4c493872902fe23643ac891500ae08344be822512d900d6001867b0c96000426884cf090612fc1a0896d0e76245402b8261041a26044be8b8d05de163c20385190e1900ae3408659005623dc1348453006a09ac46c839b073231744be837507b21494293897f0b9217044c0426b80620004229845900aa07c414f8071124e05f40ac41f181e607c2134c0010082012c46c892702fe11840f8c91512721cec4b64035805623dc018897b006a010402588d9124e015407c829e806b25ec47b86830d3e1a0432c84cf08a612fc01a897d0ad215fc1c48c8d06e100d6229839b0aaa23641c480550e4100ae341869f0d021964229804703e225ec01a897d0736155446c83890056015403a85c302fa1d4c49341f1808e114c1cb83db12fa0dc42b488e2806b114c1bb85cf12fd000e01a80028003000401ac54f0a8a261430c897c80030004343867d090a121c10582cd04d2000e0f88025005600d446c89270eae24e2000c485090e082c166826912ea0afc22980030ca219ec000820d03e625f428e81f1007200ac4bc839b11b10006229800100aa07c46f688d90aa225f41cd897884d30a1c1458dd512e1000e4ba82bf090a121c10582cd09a6134422b845905320bcc142897105b209a413580030a3d1d6601d845508b202746d1475788a611640c581588e53121424381ff03f60c843c8897112ce0aec3944755849608fc4bf475388a611646d4475191ae05fc492474388f2357214fc02b053e05fc6b781f08e83064c32a473d8e7a093c1228a3e8e7b29541218b348e77042c39cc34704cd1cde1e089ac877f0efc4d740e5802e007407247358e6a10a421387888e6b1e1c21888b08e6332544c146b78d6e0a6c14c829d152d0b9e2c78b8c85cb0b9c1724727804e1c8607c80728e1b191430c863a8e0704cc0ac449b999e293a1afc38f06bd01de016807688c3009c48b42bd892e0af20a3c54d028d0a5e24d846083eb0a5c0fa445b8a9a116a37fc98b00f10c7627b831c8c0713ec30146fb89f636ba37bc49d1b611a8601d8c9a8b8705fc03a45bf808e0ddc1f38cf519410db627b836c839b141c26d8487039913fe2938e2889c307f4005801d014e2e8223bcbd708ed12f656f8add0b922b6a0c8c4b30116064223bc1cf034608d2239cda109e6307c4864469891e37f2231c4b503ae30d20a6c15d004605b40a6445181aa3662208c6c9055a11a21bcc2a7055211ba15ec13d1895080e27c8cb4836f) (q (ReplayFast.packedGroup 6 0xc1c17e888a883b0c1c189841c8f6b0c1c3da441d85fa22220b9c0d3083a13940b9473581e21cd2379c1070de505e60bc8db2922b24541ae46e183b61b8218bc30b062d12a623584a893170f9c4c544eb8c4213aa0a6c14d02ad2116242884486cb375c1b2473780321cda370c3310dc109061208c7c9177147448d861e81f718fc07d42bd8c020c2a07fc3010ef9034619880d081f72c7458a832f06261f0c24f8bcb0d96198c3cb80b3086203ec07f80cd00de318c24982bd140e22ea15ec5e30c020af418540fb89ca02cc21880fa963b076c549832f162b0c4c17e88908f3f125c24f879e8e97001c5764719875610dc6cf8ce31269155638c83070e95021e0438554915b22b4183882496232a745ac845f16d12b5e22f8ad68f7703543dd48398c02129c37747c78e86187a1b4c4a506d1050e0798918805300a40a1460d8c1a17023bfc44307dd0c5e41c83070f8d06ce3bf83070ed1030e0ce80c303660c5c6584afd86ce38422b3c5670a812b4671089d6941f03e45074acf87c226c22c7c58f17692ae610b8128915f06fc0f5435f805a0d7a065c0cb088d1a3e457868e82e305c46a04aa58b2a2a3c2894a9b8026330a54bc32d046d2a3e31283188de70274379435d80120d7253fc4931b7d017e0508cc080b7016c02f4a7d80aa009a508ccab05de2efc6308a109497129c25883148bd7130c2f54a39898631ba51bc4c5192128b60b581d2839f07bc0e74a118aea101a39ac42f0e6909fe523827e868f0d1c68049fb88fe38021dfc453077d0e6e34c839b06291066283841893bf311c0e94073808a01341f94027804e01ca0a1c17f0285273e2c78513063218944ef49b18236031a3c3c431084e1e1a4d6c121089d1e1e21587869317156c63942bf857e083245ac89f114e0d6c44c431f863e1f9c19287da8fb31ffc18d87f2863f0c6c18f87d88d1f1a3c45a842311792616211878e918f16f446348198b7a2062460c5a70b5223024c1ca111446117c51649818a5214d42d8497f8b3a18aa4bec5c50c762db4418497b82ae302c6b849798c82099a4bac437075636b45ff4973860e02cc05c878092db25b40cb405986622d04283805892e301e406f86fe8ebb02cc3ae46a180161a824b7cbe70d311eae3d5835b0f591a861d78c8c88170d5c20545ff8bfe161a2e1c10319350d7e2a1835e83270a340c9451d8c4e170a275c60b0a39040608086a0852f13ac14b47f986161fe2239c44308e525b62468bd087ff14141ff49678a0a36724adcb5314e1255e47083a49287008c07086d8927309dc61f4403880612522bbcd4b0aed249e04886f0911b12d430081530dd2217c0c78c931119245e03c85051a7123361c08bae9197129c3008be49187124c503488d9a5e187a422c60d17da2e9462a436986d211b216cc60f094e114c50482d88407080c30081a508a6141c312884509f22232422c625034a35f428384f9034a114c36e8d3b009617e425388450b8a32842908dab17da14f42c0861e916f01341d0488d9a76199c2e2487d8a4216c2007c00f119513b627682b08ebb02e43c746f782d6141c64f86f70eba008a438c4d303a521960b6807b032d2116312860b04f21472421c4fb17c51efe2d18db48ebb1d746d2436587de0fc41b28c6889db13b4157479397da187a0a8c1511c0913ce279843518491d5e2438b7e8e2f05d438b423d847a35443ab43cf879e0f7c26d475d89a6072a3adc4c5039517960a085e48e4b037c5f743f78b7a0fda37bcc9f01c6008a1fdc5bd01a60fea351c0db00d519e66ff86cc8bfb05bc1968bce86d705b40cb412d825a04aa02cc95b00b10c2e185881e868b3524225430b8c7e21c2182c4d509ae0bc217cc0b91b150b4632181e8858f1394662408f862622a2007c00f011e0be4455408f801e18fc18088cc801f207c446800f011d00d62ab8034811f0c1c455400f917e023c0074275819e10c40b9c0b31c05023e047816f065a2f3c4ab408f8dca18fc43e8845119a249c09b86a30eb61d7437b836b116e103c218841b0f26230c04783ab18a2338c163400f903e22342fe87bf068a003c13a8333060a05ca13ac3450f7e17f400788ab17961afc0768d970616210a0b9c8a90622215a007c509117e003c35d8c05128607bc08580df021a056c43289171185003e27d82d104e209d42fd800f0b8a303c158831702e619e43928b8685a314240f5815b11560b444324305860a21922fec88d0c7e0d142fe8333127117f61a287bf117e255c196827118062f2c35f80ed108a314c2fe80cd019e230c5f7879292af18fc49cc8cd124f0c444324345868a249a49ac0bd1825249e40f887186262332351cc1d0d7d0d1631f881f124a0d141838870868b2f2c36586a3068a22aa492c79f060e1eca48bc41b02762a6a464c8c90496093c51b48c994d60924590479d9aee17da1a0c5bd119109f6283828104fa37542ef8e0e827f0d0409f879c922b338c1d588f6854b2a3c1528b14921b2cc411f8b0c91f7078464548f78012004c06442a1847e0a8454c48e3942626f40bf8a4a91b3189417a48d79666090c52948b3949e090c59748b1955608fc561435786aa0d5c2028078906320c4588824515f920c61258d468f93292c1278b4c8d271f2406a88168c2709dc34943218c4a31da00fc0a11061003e007801f02b2) (ReplayFast.packedGroup 6 0xad2287c58b18e914262d484e9913e0c1c40744e3860e202a26fc41f0cc10af618682fb06061f9a13ac0bd075e1182108cd751202242c16f864882e705cc5ae8b630b962d920b9c1730b9e17345b341738f6e2d7a0a9c211187505460a8824b049228a20a8ca17049e2ad207dc2431532117c59740598c7e016458a815081a32aac1258adc80b318fc068832d01f62a4c02c81731bd5016607d827100b20ac4412860101f903ee02c882500b21e4a068c32d0a12034465f82711866054c07d81e91bf60d3c2f18605042a0c2c6f282ae81f711ac185849709be2e0c3608b9701f5054e19680d104e230cc65f850902a607a46fd834f0bc6085415781390d720af20a9c0d100b2054c27640d18c7e03420aac0070d3d0346068815180b2209207fc2431659034631f8059061a1394045877704ea20a202cc05901a218b407f85fd02a202cc271850e81ff0544185849709c62e0c3608b9701f6055202cc62d02a202cc365862d01fe01640a8830b016632fc2748b8281ff18b428484e30bfa07a40a8830b092e05545c186c1172e03fc05985d28bfb05440aa862d016617f4365c2ff0fe505560a8862d01660552341c5f7175620c20cec2a9033919de3ce88308cc730dc3a042d99c5634320a8c31302a2055618787d682a3129c30784530c0220e411e81510a0e0cc40bb8cdf1b360b3424a827300d2086416c82b502aa250a0a8c62d02a22c5469885d28c1718d4158412f89ee04ba2f2cb151045174e28784e31049143e3d087cb093e143c35f80ed18361fca274c6c1172e1e8427487d68ae31cd43c389850f1114ee2c1822e85132a8414c829b05122a42299c71f01fa1d82298c4d1099615bc60c451f8fae022c43444fd852a2d22276c0fd104911b63ea80b310cd118e1aa835307390fee0418c8e86d701fc1b5432b8ef20cac3b943c3870227da1c3c2b502660ac21abc35709220e0c36c435793ee103426b89de86030c04467433391022122193c77b019e20ca180c301111d0c46203840907022efa163c41b08621db2072c0e50dfd054e0a98601058e230c6c842a3995619d4206419f893e058c3758cec833b0a9c4b7846c82e71bfc08680e082bf0fac6bd83ec82a30cb413882c50c0232ec41c4141869a294207ec63f01670c34193830b092e030c18980b301161394425850f0d7e03b40af8882816702cc2fe8313112203f4185849709ca067c06140b38616125c0618141170605cc05987a909ca0c2c24b85090116030c07881e917061b045cb80ff0d7e05cc0ce80ed02a105ce361866f0d8219cc35f80ed033a04f40b18c531bea38220a0c08b0626212a07ec08b01fa20d2061c63f01860ccc1888796818705cc061830b066605042f286b9053e0a8c14a84fd06ae18fc3e1435783c22b8c5568db715090cce31f80c3064f0c4c43541738c7e030c045882b0622212a0a8c6a50f5d03fe138832d186637e427640fb84e213b4071c32d17b237ac00e8570818703ec071830b0626139424b8b8301861afc076819d0d4a18fc44140c38d822e5c35f80ed04e2183c06184ed019a1bfc6f540fb8626022c31f884a81c70c2c07d80e30efa022c41a819d17061afc0768e310d4a21ba071c63f01f6038c25a830b01fe2e0c35f80ed064e19dc180888281ff022c07ec301109503ee31f80b3861602cc045830117061afc076884b18361f0a071c3010f2d02ce18988908117022c07d80fd060e03fc23580b2811703f418388ab011602ce186885a8117038c21884e5092e143436286db0d96198c36080b301c603f4183874d01fe17ec07d8333026e1894218874f034a12d40b58173114a0dec045815111420d5c687857d00da2e741e183a2816703f4183874d01fe17ec07d8333026e038c21884e5092e143436286db0d7e1ad431281a5096a142444d83fb114a02cc0a88356816717ec078857d0c3e1214501844f01650d5e312843101e2142434185d30b4616ec2e289670a3d0cce17e80fd0665038e07d80fd060e38543c240b381e2099c06380b314a1038629985370b820d5a045c37b09f610cc5c58bff01c6038422c802301162bf20a8c74f096a05ac07180e102a2008a042c4b512e20212163c1530c02217c3748c3c847b07fc60840ff985e03f6305834901f60b1c044807f00da05ac07f87b50a0e12d45cc80fd0c0e33e411e40fd81f60b1c044807f0c1605ac0eb8bd501fe1ed42728aa906162e0c3658663070e085c07e438783ae05ac554830b17061b045cb8b9902721ae42f18497029612d4372850709da291c23181ff0c2e14c422b853b092a1bdc1c3460b81fe0b1c03680fb03ae05ac0e880cd0f7d118e25a8aa906161ae42f1861f0c16291a163c46301f508f607d86e503ae05ac16384310d9608f465740fd88c601b437281d702d610c407e8349047b033455e8aa304a608f456147bf858e10c465786ca829b002400a814c8f6f17245b040ff8c7e1edc07d86e501fe1e5a3dbc0fb03ae27f23dac05901f70c3407d87b5060e216a3dac63f01f60c4c3c9c30d10d5108620d842b0f6d0cce183888a852f17ec3108623148e246c103879281f7222458e8203066603ec3da8bcb0d8a1b6c361866f0d822e5c24f85fb060e21d44558165027a0a5c0c0835900da2edc44d842b08420e3c2ea87bf1141222607d8888963b142407d86449113))) (q (ReplayFast.packedGroup 6 0x80c1f083bf08ff2fe41838818877f2d845b58a9f13ea350c5ad420399a203ec2f48cd90dce1abc54f866b16b5035e19b80d682f314e41c28178838f34ec27d81f903ba110c28d84af01ae11e423e848117a6080c31a8633052e1d0c3678b05038e01f40bc8336852f332c2408bd308fe07e406b84d70396036c0118cab04f605a414b870311b2054c19b42979272310419b420383ba110c27d851b090207e41f783eb01ba1be426b872116de0aa40e58c3f01b619ba008c507062a114c58b84f70c8a00441d781a309b618cc38d827480230c5458b8a4b0c8a158c0fc85070b5e1a7c61b82030022067414b84eb180205a42d58385077d1c6e22983cb160a0f6452581f90a0e30dc6008011052d1a7e0fc831509ee1a7c61b43bf8cc20efa38cc0bd03463722389c57b0129107661b83ea85ff107438987e705fe1ff2367c5070d9e1c560fc80230cde01341f6471386120bdc3f8456795ee2bc457c89d71512159c57d47119b5616da387c487063105de253860105660ad42c5819c80230c7430084a708a605dc41c80110ade14e2385c0d908151c2626984cd09b2027c6858bf3031d1c1e1ae80c109de028417947059bde008a380c52b0dff198430f46fd806208fc4ac46fb92fa028441846f989ea18ea208c4110cc51bde37a818f049e2ba4544822915da0ae40d6879a8deb093c57246ed8dd6238c1218b2b02fe2a62375c9bd048627922a8c245165901d603a8b628937260c1218acb1502117c56a40fb81f633421b4cb11049e126a07dc0fb09350076312801c81870bf43b74075848a2cca012c881104d007e41885f7014203c400f8bbd0192009402380d10206046403a8b0b13b62c345d6838d10c21f4442e80c306260da42fc886280eb092c5858a9d14f22d7c4f9855100a60e345a6817f1ada01d2374c59b012914c632188cf0626208a180c64306020c4c423430184ca190c0ed834f065e0c02008c0110a610d5e0088356852f004414b46d9802222ea366c0110e311b0e00889748d7300444ef469f8022232a33fc011108919e600886788cdf004449a466180222fb2301c01119e5036600880d88be300446c745af8022311a2cbc0110be1083e008820e8b1300446a745558022376229ec0110c0514e600886fa86c700441b1453780221bb2299c0110b2d14b600889528a57004448d450f802231b2286c0111a6d13be00886cc81af004406b44ad80222e821b5c0110b110cfe0088c1883c300445d2419980221b620b4c011170d0256008853c80470044011408783c20994043834f1c62385419f4087802202340f0819902d212d41b58c290c22099451888fb012a021c2b982070d9a008c1538b6f1bb222ec11982f4894714b45d944a188f2121c0cb4463862622e20c0c1810496093c51a44558022044c05f896c88730fcc08d83ea88332c3c1258b6286ab2d8c1278a5286a70914597434796be091459842fb8922120461142598cea2592054c837060e1f12030c011091a121c03086cd0152008a113c8951132105c45141c18022125420c81c11729076625a861e839b121424589f8838b263461089288073154401c838b194637b20cfcce7039a07145c241859456286c12c8a2083072c1c1248a4883032c7c1248a6482cb25744af84da82c318fc2da414d8e2a053420d841f0f1d053638a878d086222f20a2c00715e903860a280e10e990516183871c827707f40fc8cd281c31cbc09d81fd03fe0384176830f05f61cfa070c13b0a7207f40fc852d01c104ee0a2872f069207f40fc883103f207fc09d414583fa07fc176872f028a0c34385414585f61cba09dc6350e6103862d88347106103762618cea81670e0c06e8cc8812b078413288fb011a02cc04a80e10ae5039631f863d10b20c1c3e940e19a9a3772059c0110026053204ac22f1bbe089a03cc31305fa213c320885080df20c4010c34d1a010076197867e8023007429b852b002216cc68b802101c900460088079086e0382010c0e10022043c37f401183b202cc0088701060e1bf200bc01708be0514573401793b22baa008c1d9002e004438f813906a60c1c09e813b0e92271c39540178dea0c1c37c401183b202cc03c8505002211541aa8017004201b404a84b10b16118c20784390aaa13bc24f850d0d8619bc0c0816102ca12543078709060e1cca010c1d900de0c1c51780210aaa13bc045819f0e4500860ec80b300f20d4c0088021094636340ac8745139610bc3a38435139901be0ec80b300f20d4c0088021003a005c387818303de079c25184ad1b1a337c0ac87070e221c24037842f059e05944e68185086a1c4a0c1c0b300f20d4c0088021003a005c0c184a3095a356c6c681590e0e1c4c54387108307076438780b300f20d4c1aa855509de127c66286c30cde060c38484a10e2212c4287839e89430044010806f094227240b0891702b1143e219850e83b302cc1a980110a6e007429580c10472038429984a3196634ec2d7844f0e7a162c644821f03b114ce321853283b3004400e80c10d3d039611c873c8167076432181d90c7e076407286610e361d7c059888d061a1cb2330c31303b20c3c35c870483b31c7c183874e81cb03940ec81d70cc11ae61a9885f0a651a7e29b801d04722592330c55501161c7a2fec3ad0a420faa2f1c8350646222a2e9cc7d1aca) (q (ReplayFast.packedGroup 6 0xb1c162432b84862aea163c66d0d4e192c02a82bf0d010b165608ad304a22bba12bc0330aba0f840228cf104ae1ccc4a3894b0b9a254215cc2431441097e5638243143d09763b482c7083e205a0c7c265018a0d241a6818f0b6a18d432086390c6609740248045009a340c3af425d9c4a15742d985930dc6332c12b818518e2319c2e38345128d08ee0038228831f0994062834d0e7d0316132823b18c20d341a4818f018a34b410a825f049e28641a68349042a063c69680c50476318412f824f058a0974506425f957e0b1412e8a7284770d341a48221031e03146968215058a083455f825f15f10836127869a831f099402f818f08a613dc1078257041a1a72107ccab0df208ea106c453043e08840fc8205040e083c15c867504190ae61198601094e0cca106c25705ae32ac10a81f906920d3404b8b8f0e9a184c26d802305d2014437b8b6f058a1a1c37a824f05722afc57b8afb041a2eec14742c595da093c5104237970a13842d7423584ae2a920c7c34d043e088411a818f0c222dbc0ec423586560d341a4805f043e088410a852d0a2608d43518d1b046e0b1437b4237846a006411b8535042a0a1415483f48a5b0c2c1a6834900be087c655852d0df2056c61b83f309f62f342738a8b13061c6412782288a5b07e41a482050a5a0a9c68d8d1909de331a296c3490a5a081c185832b0eda0d3402f821f044232ac0fc863f197a1de43bd84e705d61df41eb8983049e159a3bec7430cfe187a3bdc349069a1bda3bcc349069a0ba437b432b8c7e0caa3bbc9451242117c4aa432b869a0d2402f867501560c2c270800b1a1231843b6821f195632f41778c87086608241ba852d07e628e45e688f309ce260c1278aed14e6275c079832a8edb0d341a4805f043e088410a876d09f613dc65e83ef0ac601341ba8a11197a12c41d28491091e0b345038b6f09ce1bde37b87738d3628a23b6ccab02be0fc461b8595197a025c12b863301560c644168743090609022e3c40f029a171c2b843f587ea1bba3b4c2c70edd1d86557824913051d7e24d830a8eb72b3411f8ab08ea72acc1248a268e9f1e2c18987688e9b1d34574469b8d3628aa3a6c24f143d1d26558824b15e91b66243848308b21b623a3c47d090201aa3a2c745048a092c5814745968a08fc58f474194ca090c5a2473f818e387239bcd49068a05344a44735847e24ca399c0c701820fa404f8b7f0e5f18cc43e472d8e5a29141278b468e5b09141218a6a8e5729b41248b248e47242412489608e3f32ac172869d995631dc34e82348e3b177c3e7471b8616215a38cc7a706261e62381c1871586090c11f8a1d19e22aaa380c03b0086063a37cc0970016332a379ca19141a098451546a38ea6144c0a8469f8fa60c4c43345df860e1f5a2bbcbd302e2180a2aac23d0aa9080e11e8202866708f437f42b7894e15da146c2b7066505d60ba86a280530a3401445118bbe1a7a059c1fd0a2101ee03d80b28dd30114379423d847a038233fc48b0cfd1b9e22c87368dbf00c4122899686cb07f429785350b2a0d9236cc06b00451b3e1538d808d8f2dfc66046af8d5e2bfc1258b3a8d5f08fc1228b1a8d3f0bac4bf464f92b2092c4cb40f7995619d464e40f581ee001407a89c4877f193c5af40f781ee0efa335c9f30496276a327c24b161917a650e82491555178e09a82b28baf029c6638bd68b6f13bc17a456d9956136a2b2c8d111a6136a2a8c8dd11b6136a2a0c993132a136a29cc98112c6376a288c56d0dd113ae2fd82b4838f0af40e382fd05ee1f3a271c60f03b112be439808b0fb5105e5128249156110062ef862a8363062c0f740f581ea26f207bc0f703610efe5078a768637178c18d883a875f1414200433787ba2e4a192c42708521e0a180c4270836138c1804227844e0c1c05a4301884e106c44e4035807e00d410442978a42156c2db423b986e0fca0e3c7cd060e21320d8ca7701e629420bcc55116a1054e2d786a30045037e192888681bb1fbc63d87fa8067157436940118022076c019843701be0eac3928ce306222e2438c871509221d6a019c01104ca0bbc01981db10322b7a019c0110362022c31f8300802300cc31e801101ba022c1838205061a216206ec7ff00220814181851e81af1b7c3638cad103d02d605a8817082e201a05ac42b0836200a042c5d51a4a1442008c0330022110425880850bf630c2042cc37124d00ce05a8644802300440fc803301ae333427d808481af13ec2fd80858c76305c06e8a39020e046405e85af039500ce00881c71a7607e42ae85ab0c6a18cc66586610406035c26b83d5075e0f342d780330046180c06d8179025208ec10a8d550db100ce0fc8ccb0aba16ac330820301ae0ebc1d583cd07aa135c042862d077209ec0b4852b0dfe0a5c019827719562362019c56509ae332c0fc8bb900661c0c0a9823b05de042c19b8307044e2fe45b0433784760c7c0e1810b01ff03fc5264033850e310419b811d19a203ec459854d0c9e0d84335803314250cde11d810b05de334407d8cd916ca2a7c4fa854116b508ee19b86b881af13ec28380d709b6068c0d08022840711e422b870081af021414385ab09f618b428380db1a3201f4159817901ae136c3a186d91b85035e03e80db00a2005400980f1034a08ec14285d701ae191c6ac8c4f0772) (ReplayFast.packedGroup 6 0xfd4641402f806a0e240fa840511f2114c49481ad0ff200bc0a4440588f2120c23b8404850f207418388a883eb11e42418477074608840e2414985ee1fb2017c2d708a61fe414388f9133e24a44c6845b005e1a9c35686510cd207d40a4898704e2262416787e088ef023c10f83f51a5a0f7a231c909035a24ba219c62f121d023e26884bf0c76023c231826b0866093c487446388a6207418487f8811f134425f863b08a6118c219830b011d10ce135824f11d6117c481408f88a60c1c0474035890a11e401a843288c724c40d6890e886711e42418de8883b07ac22281e6880b08841d143f5873a10cc2678483090a12fc23c83f507e610141d1821f07ba085c018822505de15ea202c22107ba00c42c2822487eb0e7422083e107ea088402f86de87eb0e741f0804503f2116424184790746087c36f80a11ace008a1efc03107bb090c47c439d890611e41cf822307390e9e18589248483016414041b391da24fc49081ad05361c72069c453090611e4476824f04862534018893b0482087c6a288d5122203cc11088d5128a120c23c894b07460e3c0d94007800e011402f8c9b0062244449d821504a624da003c0070e6a0e9a003c0d300be001c4a643a79af600c211fc23f11e10d361d38b0104920d321d3c24306990e0621384310ed50dc63ae880f016e1dba1a6ca41047e28ca1a4cd1b012d05060a083490b9a0924589434984922c320a0ca570b9a050219ec00b012d0cae07d830a863b04d409882b285c713bc052850d0bc606aa168ce251449060e0c18243047e28ea164c48304b90b1e5d48408802f005c54142c5890a122c12e427d931e2644290425190fa1b4c4cd40f799961072074c06f01d2007466986350b6a0f84486821b0c3234842e680f681d301bc00e86fd01d2242c128827d19a6190c16287330aa6031c1f383e106961ca42d680c1013e095c5bf82c7056a062c1d082bf12190b1e66a84e30cf90b1600e8cd3018e0f8448683e70076010c642863f1c220afa13ec25100de007466980e90dfa242c380873304a201bc2a98525003a138c02e4251803a01bc669825701d21bf4485827d069e094468584d90c66097466a82e305621c0a13ec0e905a103de07b8b3684bb095c290887d0b6618cc4fc4251856a1c0a07bc23f162503a607480f70569067e00e834e81ef0074669808700860ca431f806f003a334c0cf85b481d3021c00e806f04a201bc07480f684af18e41f485b484a3334c5f5815b033f0f9c2bc40f78c8618fc2da869f1a9603f43eb40e9810e00746698081850e1cc44ea86b6803b099400e40798f761e8a01cc407081200861c085c0803b02042828643007203141a4834d018e0d741d5801d01422ea46bb8bab171e2fcc6358d070e0200846bf80f7190219ec20783df08fa1244247848309b60db4174830b055e0b243dc8d83045a15f431f869f08da169c04240219aee067c67383df01d1007601c835d0e5203141a68251013a35fc6358021159e007433d875b00f20164045843118be1d9203cc34d018a00e40108acf0eb6094404e8c6b0cf6007406380810c8601e415a86350436341c15f401d8072031c01083e906ba09446bf808107561ca42828349069a00741768bf50d762fdc0d2827d0902121c2ff887c84a30d3406280390102031c68083ab159e101c6e28575074d00860628020810318fc04040d78c4a1c1a040c0810c8600e40628349069a34041ae80c7014235dc65c8bab17e631ac293852f0a6a011c4b180d7089a0afc3a440d78b162e8c672822d0c122f3c10940d3929a092c49940818c8600e40628349069a168c6bd85b509462fec1f083e707d20dc404081d1095a339c2408ce101ae1792040c0b101020942067c0cf01a620fa128c25d0eb50206040805901fa2c5418e857903c2180469f4081918e0c4c3ca884709be231201cc64304a203141a6825700720b1c02c833d058a2fec040809306550cf6163803904ae0944062834d09f618d419e846701fa0b6432a80971a360ad43eb42c78072095c12880c5069a0b1c16c8d4507ba2e2c17743dd85b213ec68388c711de2544552433d81262e6c250848d154a0b62163c03904a203141a68bfb058e02040498cb70657084c2c5822c858f094401c8257018a0d34162c2d90b2a025c2d88c570016156c233830b06521d8201cc0c5069a00e416c407980f21f4a15fc2bf086210bc2318806857f1d3c215879506261dba01cc2510b2a0afc31c8bdf17f6095c27b83e307ba0d346a28cab0772168c0628bbf0622035c46382c504ba1d4c55b8af3061a00e2162c0c5069a105a06bc0fd04ba206406b85d0857f09446a285951956095c31f8bdf18ae0cf42268505057e13444e78c8108fa2e7a15fc2510b2a32ac31f833d089a16c462b80970156095c3a18bff090a161a12fcc870dc5095e12885b50c6618e4062834d05b2151465580971a8a2efc055873684a303141a68150833f32ac23b84e1171e067a11bc09306e903a665581fd17ae029c2a38237170a0024248840501d106162e785cd0e5503161a68349018a061410a8257048a2afc128874a84af0d3406281850ec5063e1c7866d005a15220c2c18f042a087c1108265018a0d241a6863f0066095c12f8499030a38bc19583b9058a090c02a8ac915960afc1ec868b159a19641c88726858b))))) (q (q (q (ReplayFast.packedGroup 6 0x10c6358bbd010e0ca427b856c855b007432789010bee0ab4260853f08de190c167c6b7056a0b3623682cb86261f5a156c2b50d6e00741a7864f120217dc26d85150d3e0ab404384b5018e1f5c5f380fc855b1a7c3eb80fd0116352c00f81e8853b007433b4297807e332a147c527194d0a1e0f0857517f90a0e2828402848f27a412389c0806f150c01b426b8906115c38942698cce0a5a130ca6514c61724533423b81161fe2114c5c914ad0896046861103b1086e02285570411080608b8454806f0e3c01b41f78e421cf20fac5210b6507ce2c8862a83e32cf44f3838f167d06ce14e84fc82b307e40fe883081a70f842da40c58c320e82059c03f116d01ae4b9806a815f18945b6409b89b237da035c767016e1fd202bc5f10a3900de2b4857f071e1b4436a86a90cb219b405b8a7c805723e41248958800f01fc011400388a6001c185821f0056023c015800308a600bc18a84cf090612fc23c806b07d6146c02b80371a3a1a3c4a3406b894200ac2298459023636a401bc02b008a000c00384a108a60e9c5d5823a8057000c0038453005e0c5426784bf07e622fc01b806b0056087c62183a70a3208a42d2863d050d00ae10f804908a600bc18a80070006133c25f83f3117e00dc01580ae80d7088423c8485005e114c18a8003000e133c25f83f3117e00dc2278123135a128430f86450bf60e9c0ad8229128a0f0447640378402240c48483bb1209000e00180370442269201bc21f11be114c01783151346001c1c78897060e2012001c057043e001c229802f062a000c01b806b02fe24ac1c7835f112e1a9c10a82cf0c9638b43a8406b843e310c0038453074d00de10f855d09a6134426784bf00d632f4369803111d2090c2e68565006e0012035c57d090a11e46bc4003843e000c11088e48007087c02b8c43000e114c110892d02fe1ecc18480030c6a1ef202bc48508f22dbc6b94007818a001a01bc55d005e133c24183e102361ba43718448800f01ac01b821509a6121424380570c9a0b2c04780071be20cd4126894080af00dc02b8453005e0c543bb808f822e099a01bc03700ae114c0178315099e12fc04783ed1c4e02cc6968030811f031401580c500ae01ac229802f062a06cc3bb85fb05fd01ae01b805708a600bc18a806b011e034c11280c517f606cc2fd8776811f01ac01b821f00ae114c017831503f2134c268804519e2085404d86d901420bd4154877680d707e4268806b008a045c39c870680d700dc2ae808f0dc6114c0178315099e12fc1f6812300d5023e01b808f0016011404b80d380ae00dc229802f062a134c268803105ea02cc31a84e68167090c48180d311d5023e01b84d309a2120c24284791996088410a857b044a07c417a4057843e114c22c804900ae023c08b806a815f114c22c808f8942056202bc48500ae00da035c0c504cd015e0fc8215090611e424384c7043e012402b806b011e00041d1408f89a6133c047406b842a08842418485044a34242bd4057890a121c6c082a7042a0b2c11080490aba00bc26984d1099e114c24184bf11e60bd46a282250af61b8c646801d04ce048c134403788a6116402b806b006d023e05786d8806f015c229802f062a00dc154808f016607e4022824500620854050821f0db2041402f4037816600dc6538527048a32e4018403788b2115c02b8281090a121c01b8031042a0a0c16641c9860e2022069c45f121d02ce02b8453005e0c544d380b304d6139c1548721125e0a6c31f84630e3902ce229845900d70124153815c80af07d44d089a708a600bc18a89af099e12fc03583f3090a121c01b8031042a0b2c4b582bb00ae118c3ef87dc80af08544b580b3134e0aec0fb8453005e0c544d7835116de034c2a685d904360b5c147869503921a2429180570b1a281448e40b388ae15ac2b489b7136a155c059405792d6015c0f9421b9a122f5c4db8261123907d610a82dd090a121c16584cf097e114c017831500d60fcc26881f504360ab45b782bb0c76093c229802f062a240c219887906b621da16ec21f099e12fc229802f062a01ac1f98c43090a121c16584d309a2133c25f81f504360ab415d82dd049e23ac0bf856485bb114c01783150f361eb43d580b912050ab612788fe8437093c47e41f5849e23d2035c1f5008a07e426984d108b2120c24382f5042a0284011821f013601aa0fac221090a11e40fa8b6f0c3d07d60fa80310442114c0178315043e310c12289af134e24bc4d089b511ce0e3c0bf82dd0f6107d602281f9042a02845eb821f0db1034e487824f137100be0fa8619090611e406983a503ea00bc2298c7d0ac607e42678457090a12fc10f8389042e0e7402f836507e2025410d857a81a707d40178399090e0f741568b9d005e114c63e83db087e11041ec8035018a07bc06943dd986e00ba1d1c01d04cd0e7622980310dbe0ddc1ee4389890611e42208d86806b23e41278996805f00d401782ad03eb12145034149933625a41308918805f120c23c802f1bd100de1228243121100be0178037043e15841fa8483090a088c10b89690dc6266c2bd822504aa00c201bc21f132e1b7c127814911f100be0178037133d00be01783f5090611e411083a30226031a01bc02f07ea0e24494898d08b600dc358865b018e03c41ce8091020e236c48f89188293) (ReplayFast.packedGroup 6 0x8c61188cd28533388c418423f84ce334a072c63f01ca099c14c40318062090c11f429981ca18f431f8cd310620f8448685df10b210c43ba40e58c7a18fc0728cd310620f8448685df10b210ac20d88b110a621540818b8a81cb0a6408281171a0218fc1f080e50eb50a6631f82d90216048c072897685230a6c14c8a95048a2a3211ac6e702620a42072c0e50bbe10ac20d8dcd10a5019e1c2849500ce15ea09bc0030aba084411a820e800f04dc00342c99956325a162c48105590aee1838800855b1a6463e84690829074e133893b04ce386455280ce80b72dbc02d81d319a5082e105808106962f32118c90b0dfa342a02dc63500862dbc6bd85b50946315c069890b0dfa0f9c1f485910bfa2dfc09880230dfa242c30a861b0c32016c118429d88ae1bf40fe859501290a3e07481db83b6020213fc4f9105a1d0c12d86631215064e08281130e8d05fe347870b0ae100a60bf82bb0326199434b8029060e0b4a13ec1ed01a109ce391824b049e23c2138c30d061e20820aec3ad0871055e3338db8825f055c097815c8453002c1144073977230dc03983f3014234f2134c4fb041d094e0f5801103dd09462ca81a717be1bba0d3c5590421006600c8cab0d3a2e3c0d384da845313fc11c42118b2a16c20c1c2ef08fe060a0ffc741049e091452141c5849a037e18f83070116037c25741b5849e08a20cdc28d0fc5058e12789bc829f027464d80db0045050618986ca820304045b44135962218bc080c245167103b6598824314a1039e022855d0e65020600e834f003a03b407380a1012e034404081010472166c56f859f0b3a24ec49e8c831982021c00881351b5204c41e783bd15b1020607380ed01420074040809704720a3c06840818102039c07680a1190600746bd8a830472382c2cd830b097a18642c58ae1062a2b5a040c01d01ce0204076413589ee053c1728d148203025c11c8b7d01a103b600e88b1003a039c0768217157a04d40808a70826b00741298ac281db0074073818702c20f8456c80ed04320b9c5f040ed95b608bc2e6858f15bd039e00e8e19003a24ec49e80cf0bd232f431c8aa4819f2b741278a1c81870a9c6db407998fa307c18a4017802e04d400f8211008a07fc04f8023033605840a086cf07d22c641f083e719e202c400e830b06ba24543218087018600440d582e1069e040c13480cf00f21a4c704867101da21240b181b5051a035443d40cf81fa1f941858b830d7e03b407e86a50f95030e09a82710dc206aa00bc211003e05840a086cf07d22c641f38cf10aba07fc00e825104e209cc00b830b038a097200bc16107d22c641f3801d08f6140c24580c300260b546c9834b061601641ae8603002e1f02061c5050a06141c33780e7061601641348327019e030a128c211003e05840a086cf07d22c641f3855d003a0c2c0e2825d0a06007c0b0814104221b3c1f48b1907c2157400e827f0c7e00cc1628685140e09f405a80fd118e2674128427f82c208441f083d5003e33c42ae801d0a0a09fc164840684ff245402281ff013a326c0118011020609dc6a9426994f629d422f8a6e84830f441ec8667105a00bc64642118c7e082e00f821104160a9c0b081410482382c50483148483007c105801d042201340b083d907c60a9c0ff8685130232f42c8886d07be09a409a8285035213bc0268a4b1c160c54041858b12ad0846105801f054e05840a08211003a0c2c65e80fa842313dc1bc420b82c2007c0a08ccb1c2e360461b801d0df20caa0a0cb6f0bba0aa431a8de1186e258a00fc01d003e05040f9ccd30bee074e2ca820a8283007c2ee801d0282074c31a834f042235ec074832f195207cc37341d3803a050406841cd862621fa0a0c141018e007c30c82408283007c00e81411062240432780a103a60bac17481cd047109060888dc0839b166c0e641d3803a05046bb8830839b00741e7861902e5050600f801d0c6a0fa41f383e10282192448586fd039a27e42fe85da839b192407481db013e2fcc30c8dc08283050414e81a501d1050600f86350696337462b40819af6034200fc01f02c20074040845309ee09fc1a581cd0a0e076c0a08cd307ce2c640218d0b0d92326c26c8c5a828309fc0e6834b003e058404084f7053a074c364848102810736040801f01d207340e9c29d02c213dc229801d07ce0f446ba84db05d6144a0e6c0e905ba020400f816109ee1b2423d80e90b2a114c18c41419a8a074a040c2ad0c86007c00e863f13020b3c13f814101d2334c0ed80810e5236a415a82410d3d050631f801f17f605842ca829d0a222f7c0a083d5039a1f1a0a0c161003a00ac6ba8d1f17fe166419b814084ff007c31f8981003a0d3c13f80e90b2a0b5a13fc32f066209fa16bc34f05be2a5c13f42cf803e0ab4321863f059e00740b083e90692334a156c643003e058400e82ad0c720fa427b8cd30b2a2f7c271898104fe0b7c1a782cf031608c2156c01d055a334c16b82dd85d631da16bc01f055a007466985951aea00ac18c42ad803e35ec0b083e107ce0ab400e890b01d21bf42fe86e513f218cc20042ad810e0074262829d01d2334c0eb8708853b136426684d3098a0ba46fb401f803a20c42fb80a1053a190437d84fb177a031c35b82b5003d0a7600e8831053a0b7c17482eb0bee02843278901055a)) (q (ReplayFast.packedGroup 6 0x7e00b8334803b28f41278b28802f00e432180e5003e005c04182ed0c7e32f4321801f002e00f401280e501062f34182801d07e6158c2f683150c02292c2aa806080b71034065401d803a058400b80250c86007c01e8a9304ca0394071808305da01a4280822f023e284200ec643003e005c0b0808301ca0bb43488068802f009400b8ba91af60994040811902e6007c00b80a10472149c6538d7b008a2ea4641802501020464081863f0c8632ac20480110162162c298801d103202d441285a716f1007607e8601056e04e42728025010e007402d8bcb08420ff202dc4e50d7e1b0435a8673035e0c4c25d884107ee20f200ec26d1722127c21040178c7e005c00f8025003a020408c805b0436329c643817280b7007400b803902f2190c0728cfb05da016c00f8bd905520a9c02e8dbd0ba60c2c06b813509d90176072803905da09e413b82a919f600940408119003a07e436682ef02e6155c30e852b0aaa168200bc0e5002e017a00fc01d003d016647582491245007e01c805900ba023c072805900ba18943098025010e17dc6008da9003e0aba02ec081004a01742fb81190c9e20c402c80a101ca0aac0128087003e2f3418282af177a0fac32f80191b51017602c805d034e007c158405d851e009202dc1db0049016601c80e500b202040128087003e2f34182805b0e620a242fb815b08ca30545f540598c7e0b2c43540258c860074012863f01ca016402e8039003e0bb202ecbfb0b2a35ec5ef802b1aea082c38f801f01820172012c059003a20c42fb80a1010203941ae8bf30ae600941968cfd003e331a060cd6904a1009607286e501d212d402c80c701422fcc63580c1032a0db40b78d7b0072344c00f82af05120092074c05901d1017e01c82ec80b300e402c403383f200cc1778647119a05a202cc0e500b2038c1038167008a02040fc85c300be0d7439480c70e0e0bb426884cb03c2005c0778081003a07940ef85190a2e05ec118856f05de05ca077c16700be0bb402c80e301de020402285c3040e07e438386270c52020409981e90a5605de33081d88267318c240855481af066c14681cc80b3059c02281f90c86329c294805f0e520bb406b828100b204ca0b3c64301ca020c17680610b3a18fc01e801d0d0a081c0fc86610c4e14ac0718167010207a425a80690a020a1c0c4822e82cf02040ef81d701ca020c67e82ed0bae02040ef80e500c2189c04182ed007a038c102820703ae33f431f801d03f21ae463184810926059c2dd85010a6608bc54d861f00660bbc50886011716103c185817701162e0c36286db122634a4408417791820dc452a41678102077c03480e501060bb401e82070c7e0842034c03d040e03940fc806103c2020c17684d90bae167411c83c3003a067c31f826680c3007401e819f0106039417682050c7e07e467482f10c2606a427781770cea025c0b38061045e018c03482a30465018600e803d033e03940fc863f01060bb417881a90c2608142778675012e059c5e684d3099a0c6430b861d04660e0c1d88061092908ce11e834082ef180c03f81e8829b0fcc62485ed0bde07a2041c63f010504be225814c810700f415482a701ca09dc0fc801d0102005c39e8207040a04bc0bb84a7056e187c199848f0466166c0118083045e018c1518267847a0d040b3c167047f093c5b3423d8b4e0c4c40c8b66825f00f415382a9003a005c072873d05d2081410381f906160da463e8375140e162c33f866107ae166c0b9403d803a18fc11e8271047a00f4185863f025e0a7c3e4423d807a18fc166412f986e360465e868509fe03ea01ec23f047a00e4040873d0c7e00f40998059025d04ce138869e825f08fc61b80ef178900f607282eb186e01246ee8b6f026625ec2948557007a04bc043818d16f601644608c751a220afc5af423f807203945e684a70cc508f661b81611b02258a012c7d701fa0092100c9f3048a27920b1c16313e505360a6818396be093c5284141849e2d42072c63f00df050458a882480b70a2402d873080730d2c0404031806200e4037808f802e182a037c06f006300e42fd8387040200c404788430305023e100823e806308046698267007217ec15a804b040200c4155808f0c66199c1ec83d1047a16ac27d82a119c6036411886c3004614f40d180e48543060c100c0390bf608f404783e71a7600e42fd85ad0b56198410081d91b520ad214cc1170eb5080601c808f05320f9c69d83e10c7a18cc2fd82ab09f6187415a8da900860a84635802304022454113890c854316b42d580bd0406361214cc5ab0b5a19841f38d3b07c218cc2fd82ab09f6372c2c082b502d236a4021845716fe16220d0c45903420972148c1eb05b1023e4188965011e340211ac4b10b02278a118c3ab1b9d03961268339069900e631e8231046a334c01c80e192ee048c16c4039846a259431986350b5600c411880e501c2103c35b82910756338c4218a030096143401c42918c7e060c11ac63f046a18940e34235846a08c441880e501c213ec31d861b0bf20804357815b052108d611880bf01ca16b431a863307ce0a6448586fd04ba08d409786b6853318fc1ea83e10c6608c407280e109f6045c181830d057a1fec14c87f708361d6a14cc0bf1a3a120c361423181ca13ec14c86350c66388c11882a10549) (q (ReplayFast.packedGroup 6 0x4e43fc8195033632b42d486c10d8a1acc36d83c70f2217441d480c10b7632640dc4139833e13d427c84fb03e616a445f84f909f6137424b82330c7218dc09c81a7130631f40a840a9808613d427c84fb0c7217dc31b8c7d14b2293c52a81f30b52020c0548195117e117c1364233811632b45c886d70d8202a425d86b305f1033618687f8808713ec02180c709ea08cc0e686390502295439e8a5109ba130425f812f089e07cc2598e03143a03340ed8d4902d6166c30683ae8467010c1d1405594c2270c53183a1044d010e27d80550086045c08d863903c71d2464181448087015431c8307008613ec64181e3068d010e02183030465078e08c818680ab13d427d805503e6067e0f1863914aa048c532405589f213ec02a88bf033e16a40f1c6391451015624b84f909f6078c02a8a25143a18e431b810f02a2387463e82151306346c33a86f280ab125c0f1817d060e13e427d8a25143a18e431b8303024205445148233137631f410a85a91306288c50c82a700aa1a3451341e3860e078c27d8812833f069c09c84f509f213ec45f819f10360af40ea82b4857b13d426e84f9034e04e40cf881b07fa1b1436d86c10d6613ec45f863703ae062c2d481e3078a175424e83590afa2e8c060419f860e067c045826d062d0ad63cf81e389ba0ff436286db0b5234a415a8084834f13e427d81e3117e13d426e81a710360ff436286db0b5234a42ea82b58b7615f431c8261024600e20d3c30709f2069a0f1c63703c6048c5348a150c72117c0c082ab14c1078e27c84fb0c7217dc63e836883c31d1c53f861e83232a94133816701fd05ee13381671611058604a81e102c105be418816f121a05a40d7413d82f608cc09e871a829710a420f880a80db052c25a88650045010e2fb8831008619ac05082bd17e5010e2fb80431062028402380c907b601bc30c806c80df20c42fb8ba902e501b62fb80431062028402380c90c9e077c15f806f07ca0f4c63282b08087010c15f816e8087078c03684f10bee064415a804306510ad603682b483c701b441885f7014231ac15a419183c60342036c06d16160b0415f86190321096e0d2825a832301bc67283a1032210fc0b74191906217dc05080c7177a03245628107088a06444d58134858303041c7861908310afe2fd88310bee02840578c09177a0ad215ec11101a109be241802f1351092e13783910716277412589fe84df09bc12585cb164509be505838d16e909161c8838b13fe09144f44089920a09240b240078112001a12acd350d8a1b6c24e85d1010a09bc1c78255165d0aee5aa838f16b90ae615c8ac8856f1b8c01886d28543028415042af87a611ca155c04d0ac60884691863b0c4604cc199428d824605420a9c1a301b323840a9407983f2049c03c80d900d1095e011874713a5094631a8a06848f1344265828c8437120c22b836b074906862da8545067e09420a7c13104f1034e12b81a1029e04ac1f080d311ee03243198757048d06be10d820b082606bc1838816854b35ec01842798c6a05a415982790e750a8e26481df01ed0a86057816e853f3184164429185c60822147c4c30b220cfc388428d89b21cba145c63505c50a2631c802a850f13ec057863a850302d40674125824a256c0e6427f8aa62f0213ecc390192095c2da827192161bf43198b7e84df27841c78b2684d30d4c5ac424782e21c1211cc1130212048408e8265082e32ac188806880f316e403c4227871e0302015ccd31aea00ac55241d1858207420e6c239060e1dc20e4c227039a10c40e440df83fe1cb41c58391048e27fa00bc01701bd099e00b831a84cb005c14841c5802e071212dc01704f9094e00b825284a3005c13f424d802e22ba11ec0170a9508ee00b841c80d7005c0354239802e1e12119c0170e3908a600b88ac8363005c0d841c7802e071a054c0170151089e00b83248437005c18040dd802e0372108c01704dd082e00b84e883e7005c28441ef802e2fe20f6c0170fb107ae00b8972827f005c09f41e9802e09320f3c0170515079600b870c836f005c0db41df802e096a0edc01703d9075e00b81ea83a7005c0f341cf802e22720e6c017113d072600b87808373005c3fb41b5802e21520d7c0171145069e00b88aa833f005c453419b802e1fea0cac0170fe9063e00b87fe8313005c42c417b802e1e920b7c0170c89059e00b833a82c309e42db414d8dd60e3c4594131826236a209ac01703d6034207ec017186e03f412d8666826712c46f940fd88a600bc18a403794522afc4eb8af1006e2bda065c0170106032c06040ef802e3112074c017049a0ce40bc40e5802e1fac183888481ab0c8c06a841b0b7a11c40dc8451097211d425d83f881c70c0c2ef40d7802e28b40e740cb916a0d6c11d40c18392005c44d40b5802e07ba047c6250b6d021e01d803f0bed020e00b87f5011613a2040c0171126109c21582ba80d3005c1134061837e30d202ac055031d009601281f280bf32ac1f94025802e00946af873c807b005c01e405d802e07b470c403d83d63862012c0170c8a005c01e8cab004a096c5b78601040a158409d86350c6200d41f984db0d3a0dd40d284ef0bda05340e9403d802e18dc322403986aa06d452a402596de30dc012803909ee083a01ccb6f186e009413482291999009639e86350a71) (ReplayFast.packedGroup 6 0x18d40a2400d8746012c08d8915020a1414013800d0036013c00180450046102c2f9894f0c460082027c04b0746046c08b80010eb5012e1d1800100960884070404b874602ec21b843b021e0484091843d012a25942a284b70c6a089413283b301de013c02586dd1b29013e69d804e81df05c42d7853701dd013e004804f02b608b415882130586074204ac3a30176048c08784371c3a07e41e485450aba1b8c04a83b108fa123c6bc40bb8746141400081ff12ee07e410f855d02260dec61383a10166120415686351b7602ec5c587250521044e0ff89770aba03040798699009a0eac05c40f381e6015412189ea81e7298c1218b4281bf0aa466640cb804e18ec2e2833f040e071a061ca8b09361c6a05cc0b703fe0e5c2d58635003304cc37f400180320304000842f0399000600080190c7a00da047c027064218ea000c019081e000413a808f01720a1c33a80c30196061446440cb8182103c08b8113020a02fc6e2824b00d2157c15740c3881e000413a80b9050e0064013807907de057465c40b9811e103c0008019018200c410f80b9022e055400c8079055502e601880c1004e037c2f580790c75023e207800104ea02c4033c619050d000631e80010b5a00642078027011e01a428280b900ce37142698221139e0ada05ccd450163088401840018b5a009c1238000811f009c2d68246800318d40004079862a181461b406794060eac6e9400180ce006420780b10c7a01a450183ab08f2121c24284830002101a033c02709a61334033821f154a00c2033c08f00ce025c0184067811e135c00c840f004e019c08b8cf1042a0c7438a891503262f0c03440678b56023c26b84cd09a616b405b8019081e009c1cb8315186e013410a831d0e2a01e46dd810b00d21d1c53f8033033a17840338094811f135c26684d3004e006420780a516fe02ac5ca86a1024e00c425480438c7a075a00cc40f00860e8c04880b10032023c05d863d017102ee018822107420f9c2b180b3004e091c12040b9874602442078043003200c411083a1011e0f4461b80b3016e02e45c58dbb17d20a2a05cc3a30122103c02180b7015219e41bf8c06811f010c00c8031074602442078221074230dc05b802704ea023c2308d9f0bd628dc1d6863b0be20aa41be82f519ae02a2047c043003200c41d18091081e08841d08c370166085405b8027022e04145d88b8b04ae02a400a8277011d006602183a3012202c405b840f004e32ac0af8367003211e4243848509060e2410d8001043a165413a86d88033010c20780271956057c1b383a3012202c405b8019154a09d44708c068163140c28281df016102de0fc81fd006102c607180b1061a06d420d8188816306e420d819a8153037420d80e505fa0bdc0dc408586d6161422b850e8087010c4bc804300d5020620f842902960c1c0e740438c7a31340d74027898213ec27a8027081e020402181af006e20bc1bd8109180d010e31c84f909f6010c63e8027010a02c405480c106aa0e2c04c40a989f6009c02184f918fa18e404280a901220202058c63909f6009c02184f918fa02140548081190604440c340a9881e0e8406080a91906091403a408589f6009c27a8085006d02a604c838d02c50266527824f16b10216021822309f213ec63e8027081e1bc2040c63909f213ec021802709ea073404080c10b16073404080c1018e103c63e80830502024c1d04083843e08841d04081885a10941054077881e1b8c20481ae808718e401384f509f6010c035c1cd039210a418383810415010e035802709ea13ec26080430bee0564418800d11ee040c08880a1004619ac0238b0b071a030441781ae80d701ac31c80d080d718e401384f509f613041d18043881e06bc01b8c97105e31440828258806f030404084230415009e02180b1015218e401385f7051a0e8a013c0a9004e00dc029c123074500de0138221004e18e4021821f049e13e427d80b118fa085401b402789f213ec63e80430c7202a427a80270c6e032c08f80b1019d009e02180b10c7218dc27c84fb18fa18b40298027019d014e1278b6916b202c439e8369153a06b40a387f916960bdc3f687c905be0d0c0a040278986131427d84f909ea010c0548639016218dc03580f118fa093c5ac8163004e0c1c05c8083041622fc0eb849702fa01dc0424027808602c427a86390c6e093c5b484f901862d2c05484c3098a13ec035810d14f202640b1805301e231f45ac854d09ba18b405b881b0a16009a05bc0f10a9a010c12784f509f618b422e80b706b6009e2ec8295004e195c35e85e6816f082c05d838f010901ae0588163049e31f40e681eb00d6203405b80f306060bdc1b487d10fd22b7453c81e711e5032e05881eb101a0da40d880ce815318e402180b10306060410f84f909f6010c058818118fa00141278b7301520e841138b768153010c05881810442060a021c4f509f213ec26280430152031c09a8083033e18e40a881131be204e424084910b520e7c0658b72833f13ec0638119136218e427d819e826b18e427d80a9018e04d40a8811703c5069e08b8144826b18e427d80c709ea04644d881871362031c08c8c83014204d438080c8833f061c0cacc8301a105461df8c83068d04e6063811b18fa011c61c8744815302a4711804309ea13e427d84dd0982)))) (q (q (ReplayFast.packedGroup 6 0x16a00ec001001e17dc02d801d0016030434c809900aa18641aa405b8002003c02bc08f0e7901561c5838f0306047c0b14037894a104200ec001001e1cf42fb800b004e007431d85c509aa28e42f580730bda0044221831508d6075a00ec0010e7a17dc0ac801d0b3e00dc3bf8024806f002c00083cb00f230dc01285f50be2024428b836b13c5007600085f7004e0fcc2f68078801f000400e8831001e17ec0fb400f801e000400e8831004e17140088036803b003c05e8287003a002c08c800100de003c05e8066801f002c08881190002009c0a8800f014202bc64180c90c7619ac0238b0b071a0314060400f8002002c47b8831008a015400781dd006f059c1338178801f000441880450016032408c803702a1002e000800b001e061a02ac0011062056401386250b8a037c2db4037806e31440d7404f96de2822007c00b001e013c0008194809f0154005800f009e02f42fd828680ab002c0008186809f003c00080bf001602f402a804f050d01560058001004e20c40fb85c5038d013e66680d08017003c02780bd012e013c00785ad017a002c01d8115003e009c0188cf10546180c029c4590c6a0c7412e404f801e002c01d80c91872013c1118cf103be027c05180270c6618d45bf874303f5013e000802704e1002e007801f1af6002a00fc0b70035002e005804f0062003c05f802707c20a8c000812b19e216ac1ea85ad003e262c2fd8d3b00da0044319820309b604c4148827900c614ea027c00b001e000406480451161002e0078001001602f413e800f017a0004096809f013a028c0138cf10aba077c69586e30a4218f4137401f801e000400f83e706ee011c2ad801b019230e4051809f0341007e0078d7b003d012e678858500ae0daa00fc633009e154c0078001004e007c0fc804519e200bc025858503be02f44fc836305f62e6c069814e809f009c007800104560e84672810707c215146bd804f009622c2027c00109b2189419f81cb0aba05ea025c02f009d007e00088b0801f00040678001004e003c70c893b1549006604581ed01fd003e000893c801b0f646dc4005874203cc060400387b61972000c3a300060014000800d034e07fa006c003000a046c0918e1c8007001402580310442000c02583a3000a00c410f800108820e841e883e7006202cc2d680b880070e8c002804b0062014c102821500b6015406081df043e000c2d585ad016e009c3198635001a1b3c041801907b2043c19b8011001e13bc1998c3b03d2007c0f8824314be29741c789be801f1d1c007408383be000c1f389f9063a19bc0c9800f90ca104468c400d8c6a18cc002804b0062014c102821500b6077c10f85ab0b5a02dc159800d003202f4373810503c2008a006c005009600c402a83b9001a08441ec84430eaa004424d8317001e206c3fc80d51029016e00280b100950156002804b0062087c2d585ad016e0e8c091811704420066060800101e6013403c801880a700140258031043e00041108cf1186e015406080f300a60014025803119e230dc6c080e31996009c31a8d0301850156002804b0062088466580b308820e8a025c04b00aa30dc10f805b0c6a2eda02dc04b00aa009c25b85450aba0cfc61b821f0442000c0278005001a000406080f30c7a111a02ac04b040a18f402a4059837a06fc0cc4055809615741108027000612dc2a2833f009e087c002800d00020154060844706e603ca02ac0270096000c25b85450aba0cfc0278005001a000402a844b010636e425480b505a10156025855d0b66000c01381df0a42015431a831c80ab012c2ae8221042a16cc00180270a4212dc2a2833f009e087c002815300aa02941da826700b2048c0b382b880b30e840938db90952075a02ac4b70096087c110802311c201541d082c512ad01560258215043e043c53f8250809f011467881df0be5012e002800d000218f4025804f159e0a62027c001001a001431e80e10097031c22589768053141c0db80d70136121c438400580020e8c0028117023635ec3a480050043009c1908d7b0c7600762fd8720800b009c002801d026e34b200ec0270642001400e8cab012e02ac3a1800b0b2a0e8c010800d000200a4091804b063220b4243804f032e346c275404f8c0e038c67b8059027e04f2025c1df11de038c0f74029812e02ac1908cab004e05940448249120e2a9200eccab012e02ac3a185951a8a0e8c0fe8121023a087c048808d0a3608e4283870f0aed00161d18001000a048410f8180800b009c190863b074632ac01080010096013c10a822116de0154130801d000a093c5b88aa713660a6c014869d18ca296a02ac027064218ec00080210746013c5b78221042a012c655810f02460154281848903be083c61b805a80ab009c655869d18ca1dcc12789d715122b945748abf052600a2027c28d0301012e001827280430bbc006c0270a0a0e8c00683210042012c21b804f0b360c64001825f04e5013e1d1804b024210ec0608123021e10dc0068021064232ac2828027081a120c55283190c76149c30c85f906de0834568404b8746003401080010096042c0848d45053e06041cd822100aa093c57a404b99560c42010ccab020a046c163400d8746141400080270096045c082811b122a003405b83ab017e00c4337823101ee000c103850f063a) (q (ReplayFast.packedGroup 6 0x17400c8435003a03b40e9842f01822f241738d068033017400a81cd01d603d200bc00d000600140e68001004e006400b84f3003618ec00880cf01ea0fc41f7865317720c141548c36802f006400281cd0006000400f8519002d007e6a280f4803b274456c80f91439006e0068003000217ac0578519014e049200cc00d000607e40028001004e009400c801b0c760a043118a390bd612a40b584b50ac60c541c9866117f9006e00c8507000a073400680030002009c3198d4501ea256c01483cd037e136c2a8814311f100660018001000a076c0928d45019d005e6a28124802702d470c400d8026003400180011a5a21b41ef80270aba16cc29085930c661b8c0028017034a006c225834501ba0ffc00c401b801a000c0008d2d002a004a00bc00d00060004696800500ba005628c8e188027003400180011a5a21b41ef80270aba16cc2908005039a03d470d81bd001f18f402e400d800600140e680010e7a058c0068c61001e060c07c8a550b96295a007c0030002003c008c519019d003e013800300021cf400680a7015e18ec00281e50bf630dc644400d800600140e6800101ea256c28c800d0aae158c644400d8006001400081cd01ea256c28c873d001a135c0558675068900360018005039a000407a895b0a32113c097837b006a009c3558003000a073400080f512b6146422781f9004e00743308c89186e17ec0ec80b4800700140638005039a000400681df00060f84073802f131e10bc0604003801a077c01080050002009c36f80030c621b1a001c0270c76188431181f9001e03041b58467174601140fc8563000608d419f400f8042000400281cd001e0f6c2178346801f009c31d86210c460084000820103f209a41c7852b00e900360fc8cf1194e1c8429280ca801700140634009844600aa002c005001e0cf40044005801e005c0048d2d000a088c10c800d0aa60004013820903be35140948437154a30340a44009801e18d40028017044600340058001004e18f4004801103ae006c01c4011801e0004006813b002e18cc009800900220f7c4368635000a009c254801501f6007c10280e3019a1c6a00fc5530412160c00f4015809a13bc0ab401180921b3c2db4009800a162c0028017043218f40058001001a088c00881d700f605b4254817d001e154c004820900a2004c31a8cd10dd60f7c436813b01e20c54459854d005a01c432b86a9002a0ee42d5836101f606342b78596802b088c223861d0c2e019409440138c7a001400b8223043200340058001038e081401e801303ae004606d871702ea04a40088cfe80270054009800504460374000800d0dd60f7c436800f0c66168c00581d5095201ec0d580a902ae162c12a80c0807b005c0028223038e081431e80dd000200343758219001e168c005803903ae12a42c580c1062a10ac12a4039800200341ef886d001e001400b813b0aa6002c01380590a4200442d9401f89de14840b0401b809a012468180fb0dda0e9a00bc00f001a0004144400d804e003c002801703f233c40ef8219008a00340058111020604642a980010c66014c31e8583003628042f9817f131d006e67881df008a07e405e83d50b56004436c850f0b2e06aa00bc00f002e15140078005001604640818017003628042a984090b2616ca00dc01f001e001400b800b0232154c00085b30792165431e816e801b00142c0800b0222046400780050aa6009c00680b7017a0f9c1ea85ab017e27ec00d8cf10432012c151808500a603640d5401b801a005e152800e801b000400780050aa6006c00b800d03be33c413f890a803700bc14e400d8016040c00780051402362408c85530002009c5bf800d076e011413f890d0c7a01da00bc633001d003601385f2800b003c005800502320444006898b07ce0ddc023855b0b7e0104244837d00361294013828f0be5003600580050222000408c83a10182003400b82bb13dd005e1c5839113d900361d08055018100160008005004e00ac0074005800a024400786350072001401e854f001e00042208d2d10da00bc013855d0b6614842c9813b001601340068393072a30dc235823b049a07040d280ff0c1e005a01ec00f0c6a18cc01c8005005e1574000813b0016009c05983a108d204a466581df007a03f40fa403d83be06f40eb84b317ba0b8a01cc005005e003c000813b0016009c28181dd088a12ac05986330c6a332c04883fb074211a409489e3007209040b480a504f619e40d54039999615742d982e30a410016007855d000204ec005863500b618f4002811f007216ac0bb82528073030434c8d2d0299001602d863d001e1574000813b0016009c01c886d07be018c002803f00fa010c01e81f500b306ec02c4043800218f4008803c800b016c01c8063000221b400786330182002c01381290dd60e44002804d0d3209040de804280c7030400084a9011a0c540a64039801e0004031863d007101565ae805513e1018e6a28ab880b7000446b802700b6083c00088d703be003c000802713262a9201cc00b001e000401c822e80b7003c0008d2d11ad01561c68b56807302340eb80111a5900760f28581067d003e000800f00aa007400580270e7a00d4048805b021a10ec0318039047e093c4cc871f04c62d3a031c73d174e08ba02dc73d02e6318409440558c32) (ReplayFast.packedGroup 4 0x18cc31a800d063a008c03f801300020052006c521066e34aa004c633001600041ef886d000a002419b81a3001d0026005800119a60f7c4368007004e34ac29081a30321001e00480010016000c0138625001a0a5c2ae81df000e005c1ef8b81076a16ca00bc1a9052e077c2ae82170276165405380ad09b6121413586e3002e00943be40178aba00cc3714007801a000c14b8001001604ec00380970002002c002863d00250036000800b05110026000800b0006009c004400b9af6000c01d80050002009c005803107c20f9c1ea82a301ce088c01780c109a613444c6898f07161502001c63d001a000c0028017054a031a00bc0170c4a000c0028001004e193c41889010032167c12d84da8033000c00088311202193c00b8027151d005e00180010cee003400180050c9200c4063400d80060004013802b0bed000e0018005039a000400b873d0dd618cc00c801f001a03d400e80ed0036070c20f80f905e603fc07282db147d003600f80190006000400b873d0c660f7c4368005001a0f3419b8b051c32146412981bf0376113407f8c7f009e071200fc0190006000400b873d0c6600342d5855d07be00140e681f91406006c21a80130cc208f40b584b500c2012414183af06ad006e07a81bd0039006600b800100061cf40068005039a))) (q (ReplayFast.packedGroup 3 0xe2c22781828017001c00080090bee1584003800100ae00260018001000e021c00286830c7a009c00380010006001411180090c76171431082a10202002c27180e902d61d64394818b050a06cc159851e801718f40138007001218ec1508005000202d40c340098006000400380870bf63332003c009000e144a004c6350c660004005800901da334c001829707be21b40028027001a0c7429084db1a560eac31e8013012601a2006c63d0002002c00480ed19a6000c01f813b000a009c0068023002601ac25480930d410036000800b0006001403f80128013002c0008cd3000600fc14b83df10da04ec00280270012) (q (ReplayFast.packedGroup 2 0x418482288007063c0008313045100060008005000e00240068001000e00242fb800b0ac6000c04384a9046d003631e82808017001c00080090e7a009c02f80030002001c00485f7044600140e680270016003401b809305022f6c0408011030500360008007001217dc001809904460d5400280c10c7a) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20613 : (runProg 6 (evenMask 217) (s20613,get4 s20613 0) p20613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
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
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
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
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h56 h63 h64 h78 h84 h87 h92 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u56 (R u23 (R u22 Z1205 22) 23) 56)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s20613 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5157 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,Z6866,Z883,Z883⟩,Z2028,(R u124 Z2988 124)⟩,⟨⟨Z176,(R (R Z5701 u63 63) u127 127),Z176,Z176⟩,⟨Z1304,(R Z7175 u16 16),Z1304,Z1304⟩,(R u107 Z2230 107),Z3495⟩,⟨⟨Z380,Z6072,Z380,Z380⟩,⟨(R u30 Z1529 30),Z7415,(R u30 Z1529 30),(R u30 Z1529 30)⟩,(R u45 (R u43 Z2395 43) 45),Z4084⟩,⟨⟨(R Z587 u16 16),Z6438,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u107 Z1827 107),(R u124 Z2662 124),Z4860⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5185 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1028 84),(R Z6924 u16 16),(R u84 Z1028 84),(R u84 Z1028 84)⟩,Z2060,(R u109 Z3137 109)⟩,⟨⟨(R u65 Z226 65),(R (R Z5767 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1324 30),(R Z7238 u92 92),(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u43 Z2251 43),Z3618⟩,⟨⟨Z398,(R Z6170 u16 16),Z398,Z398⟩,⟨Z1578,Z7479,Z1578,Z1578⟩,(R u49 Z2502 49),Z4212⟩,⟨⟨(R u109 Z657 109),Z6518,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1886,Z2731,(R (R (R Z4920 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5296,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1101 22),Z6963,(R u22 Z1101 22),(R u22 Z1101 22)⟩,Z2088,(R u128 Z3306 128)⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z5830,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1397,(R Z7317 u16 16),Z1397,Z1397⟩,(R u109 Z2315 109),Z3759⟩,⟨⟨Z478,(R Z6262 u16 16),Z478,Z478⟩,⟨Z1625,Z7612,Z1625,Z1625⟩,(R u49 Z2524 49),Z4548⟩,⟨⟨Z755,Z6724,Z755,Z755⟩,Z1962,(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5627,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1167 23),Z7016,(R u23 Z1167 23),(R u23 Z1167 23)⟩,Z2177,Z3392⟩,⟨⟨Z341,Z6006,Z341,Z341⟩,⟨Z1504,(R (R Z7341 u16 16) u24 24),Z1504,Z1504⟩,(R u45 Z2331 45),Z3842⟩,⟨⟨Z512,Z6334,Z512,Z512⟩,⟨Z1756,(R Z7675 u24 24),Z1756,Z1756⟩,(R u113 Z2557 113),(R (R Z4708 u63 63) u127 127)⟩,⟨⟨Z820,(R Z6794 u24 24),Z820,Z820⟩,Z1985,Z2942,(R Z5132 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5164 u63 63) u78 78) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z934 u86 86),Z6872,(R Z934 u86 86),(R Z934 u86 86)⟩,Z2046,Z2997⟩,⟨⟨(R u84 Z181 84),Z5715,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u30 Z1308 30),(R Z7184 u16 16),(R u30 Z1308 30),(R u30 Z1308 30)⟩,(R u107 Z2235 107),Z3503⟩,⟨⟨Z385,Z6086,Z385,Z385⟩,⟨(R u30 (R u22 Z1534 22) 30),(R Z7426 u24 24),(R u30 (R u22 Z1534 22) 30),(R u30 (R u22 Z1534 22) 30)⟩,Z2435,(R Z4144 u78 78)⟩,⟨⟨Z596,(R (R Z6454 u24 24) u92 92),Z596,Z596⟩,Z1837,(R u84 Z2670 84),Z4871⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5245,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1037 84) u92 92),(R Z6928 u16 16),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,(R u56 Z2065 56),(R u109 Z3151 109)⟩,⟨⟨(R u65 Z233 65),Z5777,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1342,(R Z7294 u16 16),Z1342,Z1342⟩,(R u107 Z2272 107),Z3633⟩,⟨⟨Z402,(R Z6186 u24 24),Z402,Z402⟩,⟨(R u23 Z1586 23),Z7553,(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u113 Z2508 113),Z4422⟩,⟨⟨(R u109 Z664 109),Z6616,(R u109 Z664 109),(R u109 Z664 109)⟩,(R u45 Z1892 45),(R u56 (R u22 Z2750 22) 56),(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5306 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 (R u22 Z1112 22) 30),Z6968,(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,(R Z2098 u120 120),Z3318⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z5852 u63 63) u127 127),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1409 u92 92),(R Z7324 u16 16),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u109 Z2319 109),Z3763⟩,⟨⟨Z485,(R Z6272 u16 16),Z485,Z485⟩,⟨(R u128 Z1660 128),(R (R Z7633 u24 24) u92 92),(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u49 Z2528 49),Z4568⟩,⟨⟨Z767,(R Z6748 u16 16),Z767,Z767⟩,Z1969,(R u56 Z2841 56),(R Z5068 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5646 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1275,Z7025,Z1275,Z1275⟩,Z2203,Z3417⟩,⟨⟨(R Z349 u87 87),Z6018,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1509,(R (R Z7358 u16 16) u92 92),Z1509,Z1509⟩,(R u45 Z2335 45),Z3854⟩,⟨⟨(R u107 Z542 107),(R Z6354 u24 24),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1772,(R Z7683 u24 24),Z1772,Z1772⟩,(R u49 Z2579 49),(R Z4759 u78 78)⟩,⟨⟨(R Z825 u78 78),Z6811,(R Z825 u78 78),(R Z825 u78 78)⟩,Z1989,(R Z2969 u60 60),(R Z5140 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5170 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z971 84),(R Z6901 u16 16),(R u84 Z971 84),(R u84 Z971 84)⟩,Z2051,(R u107 Z3041 107)⟩,⟨⟨(R u84 Z186 84),(R (R Z5752 u63 63) u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u30 Z1312 30),Z7191,(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u107 Z2239 107),Z3555⟩,⟨⟨Z390,(R Z6106 u16 16),Z390,Z390⟩,⟨(R u30 Z1538 30),(R Z7430 u24 24),(R u30 Z1538 30),(R u30 Z1538 30)⟩,(R (R Z2459 u16 16) u64 64),(R Z4156 u78 78)⟩,⟨⟨Z613,(R Z6472 u24 24),Z613,Z613⟩,Z1856,(R u113 Z2712 113),Z4884⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5258,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1041 84) u92 92),(R Z6934 u24 24),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,(R u56 Z2069 56),(R u128 Z3185 128)⟩,⟨⟨Z247,Z5791,Z247,Z247⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z7301 u16 16),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,(R u124 (R u107 Z2276 107) 124),Z3641⟩,⟨⟨(R u65 Z437 65),Z6226,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1604,(R Z7572 u24 24),Z1604,Z1604⟩,(R u113 Z2512 113),Z4472⟩,⟨⟨Z724,Z6658,Z724,Z724⟩,(R u109 Z1930 109),(R (R Z2782 u86 86) u120 120),Z5003⟩⟩,⟨⟨⟨Z88,Z5606,Z88,Z88⟩,⟨(R u23 Z1159 23),(R Z6976 u24 24),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u45 (R u43 Z2103 43) 45),Z3326⟩,⟨⟨Z309,Z5954,Z309,Z309⟩,⟨Z1425,(R Z7328 u16 16),Z1425,Z1425⟩,(R u109 Z2323 109),Z3794⟩,⟨⟨Z499,(R Z6282 u16 16),Z499,Z499⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7663 u24 24),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2532 49),Z4600⟩,⟨⟨Z775,(R (R Z6767 u16 16) u24 24),Z775,Z775⟩,Z1975,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z5119 u78 78)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5666,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1281,(R (R Z7056 u16 16) u24 24),Z1281,Z1281⟩,(R u43 Z2212 43),Z3451⟩,⟨⟨Z353,Z6042,Z353,Z353⟩,⟨(R Z1515 u94 94),(R Z7379 u16 16),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u109 Z2356 109),Z3875⟩,⟨⟨(R u107 Z551 107),Z6406,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1779,(R Z7755 u92 92),Z1779,Z1779⟩,(R u113 Z2604 113),(R (R (R Z4767 u63 63) u78 78) u127 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6824 u24 24),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1993,(R u124 Z2976 124),(R Z5146 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5177 u63 63) u78 78) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1019 84),(R Z6918 u16 16),(R u84 Z1019 84),(R u84 Z1019 84)⟩,Z2056,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R u1 Z195 1),Z5756,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 Z1318 30),(R Z7215 u24 24),(R u30 Z1318 30),(R u30 Z1318 30)⟩,(R u43 Z2244 43),Z3582⟩,⟨⟨Z394,(R Z6122 u24 24),Z394,Z394⟩,⟨Z1573,Z7442,Z1573,Z1573⟩,(R u128 Z2481 128),(R Z4172 u78 78)⟩,⟨⟨(R Z617 u92 92),(R Z6480 u24 24),(R Z617 u92 92),(R Z617 u92 92)⟩,Z1876,(R u113 Z2719 113),(R Z4908 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5271,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1091 u86 86) u87 87),Z6942,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,Z2080,(R u128 Z3198 128)⟩,⟨⟨(R u22 Z267 22),Z5809,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1361,(R Z7305 u16 16),Z1361,Z1361⟩,(R u45 Z2301 45),Z3708⟩,⟨⟨Z459,(R Z6242 u16 16),Z459,Z459⟩,⟨(R Z1621 u127 127),(R Z7576 u24 24),(R Z1621 u127 127),(R Z1621 u127 127)⟩,(R u113 Z2517 113),(R (R Z4512 u63 63) u127 127)⟩,⟨⟨(R Z749 u16 16),Z6694,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1943,(R (R Z2786 u86 86) u120 120),Z5024⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5612,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1163 23),(R Z6980 u24 24),(R u23 Z1163 23),(R u23 Z1163 23)⟩,(R u109 (R u107 Z2141 107) 109),Z3357⟩,⟨⟨Z330,Z5978,Z330,Z330⟩,⟨(R u30 Z1467 30),(R (R Z7337 u16 16) u24 24),(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u109 Z2327 109),Z3823⟩,⟨⟨(R Z507 u78 78),(R Z6302 u24 24),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1731,(R Z7669 u24 24),Z1731,Z1731⟩,(R u113 Z2553 113),Z4676⟩,⟨⟨Z810,(R Z6777 u16 16),Z810,Z810⟩,Z1981,(R u49 Z2902 49),(R Z5127 u78 78)⟩⟩,⟨⟨⟨(R Z167 u20 20),Z5685,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1287,(R Z7114 u24 24),Z1287,Z1287⟩,(R u107 Z2226 107),Z3467⟩,⟨⟨Z366,(R Z6054 u24 24),Z366,Z366⟩,⟨(R u30 Z1522 30),(R Z7392 u16 16),(R u30 Z1522 30),(R u30 Z1522 30)⟩,(R u109 Z2361 109),Z4012⟩,⟨⟨(R u107 Z558 107),Z6422,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u43 Z1789 43),Z7837,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2617 113),(R (R Z4848 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6842 u92 92),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2018,(R u124 Z2984 124),(R Z5151 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5158 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z907 u20 20),Z6869,(R Z907 u20 20),(R Z907 u20 20)⟩,Z2029,Z2990⟩,⟨⟨(R u84 Z177 84),(R (R Z5707 u63 63) u127 127),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1305,(R (R Z7176 u16 16) u24 24),Z1305,Z1305⟩,(R u107 Z2232 107),Z3496⟩,⟨⟨Z381,Z6074,Z381,Z381⟩,⟨(R u30 (R u22 Z1530 22) 30),Z7417,(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,(R u109 (R u107 Z2409 107) 109),(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R Z588 u16 16),Z6440,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u107 Z1828 107),(R u124 (R u84 Z2663 84) 124),Z4863⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5186 u63 63) u78 78) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1031 84),(R Z6925 u16 16),(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u56 Z2061 56),(R u109 Z3139 109)⟩,⟨⟨(R u65 Z227 65),Z5769,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1325 30),Z7246,(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u107 Z2269 107),Z3619⟩,⟨⟨Z399,Z6174,Z399,Z399⟩,⟨(R u23 Z1580 23),Z7480,(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u49 Z2505 49),Z4216⟩,⟨⟨(R u109 Z659 109),(R Z6542 u92 92),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1887,Z2734,Z4932⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5301,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 (R u22 Z1103 22) 30),Z6965,(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,Z2090,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R Z295 u78 78),(R (R Z5842 u63 63) u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1400,(R (R Z7320 u16 16) u24 24),Z1400,Z1400⟩,(R u109 Z2316 109),Z3760⟩,⟨⟨Z480,(R Z6264 u16 16),Z480,Z480⟩,⟨(R u30 Z1626 30),Z7618,(R u30 Z1626 30),(R u30 Z1626 30)⟩,(R u49 Z2525 49),(R (R Z4552 u63 63) u127 127)⟩,⟨⟨Z758,Z6725,Z758,Z758⟩,Z1965,(R (R Z2836 u87 87) u120 120),(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5630,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1168 23),Z7022,(R u23 Z1168 23),(R u23 Z1168 23)⟩,Z2178,Z3399⟩,⟨⟨Z344,Z6008,Z344,Z344⟩,⟨Z1505,(R (R Z7343 u16 16) u92 92),Z1505,Z1505⟩,(R u45 Z2332 45),Z3843⟩,⟨⟨(R u43 Z519 43),Z6336,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1768,(R Z7678 u24 24),Z1768,Z1768⟩,(R u113 Z2558 113),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨Z821,Z6800,Z821,Z821⟩,Z1986,Z2946,(R Z5133 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5165 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,Z6874,Z936,Z936⟩,Z2047,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z182,(R (R Z5716 u63 63) u127 127),Z182,Z182⟩,⟨Z1309,(R Z7186 u16 16),Z1309,Z1309⟩,(R u107 Z2236 107),Z3505⟩,⟨⟨Z387,Z6088,Z387,Z387⟩,⟨(R u30 Z1535 30),(R Z7427 u24 24),(R u30 Z1535 30),(R u30 Z1535 30)⟩,(R Z2456 u64 64),(R Z4146 u78 78)⟩,⟨⟨Z602,(R Z6464 u24 24),Z602,Z602⟩,Z1849,(R u124 (R u84 Z2674 84) 124),Z4874⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5246 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1038 84),(R Z6929 u16 16),(R u84 Z1038 84),(R u84 Z1038 84)⟩,(R u56 Z2066 56),(R Z3153 u127 127)⟩,⟨⟨(R u65 Z237 65),(R (R Z5778 u63 63) u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1343,(R (R Z7295 u16 16) u24 24),Z1343,Z1343⟩,(R u107 Z2273 107),Z3635⟩,⟨⟨Z404,Z6206,Z404,Z404⟩,⟨(R u23 Z1589 23),(R (R Z7568 u24 24) u92 92),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u113 Z2509 113),Z4432⟩,⟨⟨(R Z665 u78 78),Z6620,(R Z665 u78 78),(R Z665 u78 78)⟩,(R u109 Z1918 109),Z2768,Z4993⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5312 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 (R u22 Z1113 22) 30),(R (R Z6972 u24 24) u92 92),(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,(R Z2099 u120 120),Z3319⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z5856 u63 63) u127 127),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R Z1410 u92 92),(R Z7325 u16 16),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u109 Z2320 109),Z3764⟩,⟨⟨Z488,(R Z6274 u16 16),Z488,Z488⟩,⟨(R u128 Z1661 128),(R Z7639 u24 24),(R u128 Z1661 128),(R u128 Z1661 128)⟩,(R u49 Z2529 49),Z4572⟩,⟨⟨Z772,Z6757,Z772,Z772⟩,Z1970,(R u56 Z2843 56),(R (R (R Z5072 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨Z139,(R (R Z5652 u63 63) u127 127),Z139,Z139⟩,⟨Z1276,Z7027,Z1276,Z1276⟩,Z2204,Z3418⟩,⟨⟨(R Z350 u87 87),Z6034,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1510,(R (R Z7360 u16 16) u92 92),Z1510,Z1510⟩,(R u45 Z2336 45),Z3861⟩,⟨⟨(R u107 Z545 107),Z6386,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1774,(R Z7685 u24 24),Z1774,Z1774⟩,(R u49 Z2588 49),(R Z4760 u78 78)⟩,⟨⟨(R Z826 u78 78),Z6812,(R Z826 u78 78),(R Z826 u78 78)⟩,Z1990,Z2971,(R Z5141 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5171 u63 63) u78 78) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z988 u87 87),(R Z6905 u24 24),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u56 Z2052 56),(R u107 Z3045 107)⟩,⟨⟨(R u84 Z187 84),Z5753,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u30 Z1313 30),(R Z7192 u92 92),(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u107 Z2240 107),Z3559⟩,⟨⟨Z391,(R Z6108 u16 16),Z391,Z391⟩,⟨(R u30 (R u22 Z1539 22) 30),(R Z7431 u24 24),(R u30 (R u22 Z1539 22) 30),(R u30 (R u22 Z1539 22) 30)⟩,(R (R Z2460 u16 16) u64 64),(R Z4160 u78 78)⟩,⟨⟨(R Z614 u92 92),(R Z6474 u24 24),(R Z614 u92 92),(R Z614 u92 92)⟩,Z1864,(R u113 Z2713 113),(R (R Z4893 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5263,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1088,Z6938,Z1088,Z1088⟩,Z2076,(R u128 Z3186 128)⟩,⟨⟨(R u22 Z261 22),(R (R Z5795 u63 63) u127 127),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z7302 u16 16),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,(R u107 Z2277 107),Z3672⟩,⟨⟨(R u65 Z440 65),(R Z6234 u16 16),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1610,(R Z7573 u24 24),Z1610,Z1610⟩,(R u113 Z2513 113),Z4476⟩,⟨⟨(R Z746 u16 16),Z6660,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u109 Z1931 109),(R (R Z2783 u86 86) u120 120),Z5015⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5608,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1160 23),(R Z6977 u24 24),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u109 (R u107 Z2129 107) 109),Z3328⟩,⟨⟨(R u23 Z310 23),Z5956,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1434 u20 20),(R Z7329 u16 16),(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u109 Z2324 109),Z3797⟩,⟨⟨Z501,(R Z6284 u16 16),Z501,Z501⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7664 u24 24),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2549 113),(R (R Z4620 u63 63) u127 127)⟩,⟨⟨Z776,(R Z6772 u16 16),Z776,Z776⟩,Z1976,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z5122 u78 78)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5667,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1283,(R Z7064 u16 16),Z1283,Z1283⟩,(R u43 Z2214 43),Z3452⟩,⟨⟨Z354,Z6044,Z354,Z354⟩,⟨(R Z1516 u94 94),(R Z7380 u16 16),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u109 Z2357 109),Z3881⟩,⟨⟨(R u107 Z554 107),(R Z6410 u92 92),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1780,Z7819,Z1780,Z1780⟩,(R u113 Z2605 113),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6825 u24 24),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1994,Z2978,(R (R (R Z5147 u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5178 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1021 84),(R Z6919 u16 16),(R u84 Z1021 84),(R u84 Z1021 84)⟩,(R u56 Z2057 56),(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨(R u1 Z200 1),(R (R Z5760 u63 63) u127 127),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 Z1319 30),(R Z7232 u24 24),(R u30 Z1319 30),(R u30 Z1319 30)⟩,(R u43 Z2246 43),Z3585⟩,⟨⟨Z395,Z6140,Z395,Z395⟩,⟨(R u23 Z1574 23),(R Z7449 u92 92),(R u23 Z1574 23),(R u23 Z1574 23)⟩,Z2483,(R Z4184 u78 78)⟩,⟨⟨Z618,(R Z6482 u24 24),Z618,Z618⟩,Z1879,(R u113 Z2720 113),(R Z4909 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5276 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1093 u86 86),Z6943,(R Z1093 u86 86),(R Z1093 u86 86)⟩,Z2082,(R Z3209 u94 94)⟩,⟨⟨Z269,(R (R Z5816 u63 63) u127 127),Z269,Z269⟩,⟨Z1362,(R Z7307 u16 16),Z1362,Z1362⟩,(R u45 Z2310 45),Z3716⟩,⟨⟨Z471,(R (R Z6246 u16 16) u24 24),Z471,Z471⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z7593 u92 92),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,(R u113 Z2518 113),Z4520⟩,⟨⟨Z751,(R Z6715 u16 16),Z751,Z751⟩,Z1955,Z2787,Z5037⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5616 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1164 23),Z6986,(R u23 Z1164 23),(R u23 Z1164 23)⟩,Z2155,Z3359⟩,⟨⟨Z331,(R Z5982 u24 24),Z331,Z331⟩,⟨(R u30 Z1468 30),(R (R Z7338 u16 16) u24 24),(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u109 Z2328 109),Z3829⟩,⟨⟨(R Z508 u78 78),(R Z6304 u24 24),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1742,(R Z7670 u24 24),Z1742,Z1742⟩,(R u113 Z2554 113),(R (R Z4690 u63 63) u127 127)⟩,⟨⟨Z811,(R Z6781 u24 24),Z811,Z811⟩,Z1982,(R u113 Z2924 113),(R Z5128 u78 78)⟩⟩,⟨⟨⟨Z172,Z5688,Z172,Z172⟩,⟨Z1290,(R Z7116 u24 24),Z1290,Z1290⟩,(R u107 Z2227 107),Z3488⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z6056 u24 24),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u30 (R u22 Z1524 22) 30),(R Z7393 u16 16),(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,(R u109 Z2363 109),(R (R Z4048 u63 63) u127 127)⟩,⟨⟨Z559,Z6426,Z559,Z559⟩,(R u107 Z1815 107),Z2626,Z4854⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6857,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2020,(R u124 Z2985 124),(R Z5152 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5159 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z923 84),Z6870,(R u84 Z923 84),(R u84 Z923 84)⟩,Z2043,Z2991⟩,⟨⟨Z178,Z5710,Z178,Z178⟩,⟨Z1306,(R (R Z7178 u16 16) u92 92),Z1306,Z1306⟩,(R u107 Z2233 107),Z3498⟩,⟨⟨Z382,Z6078,Z382,Z382⟩,⟨(R u30 Z1531 30),Z7419,(R u30 Z1531 30),(R u30 Z1531 30)⟩,(R u109 (R u107 Z2419 107) 109),(R Z4140 u78 78)⟩,⟨⟨Z589,Z6442,Z589,Z589⟩,(R u107 Z1830 107),(R u84 Z2664 84),(R (R Z4867 u63 63) u127 127)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5192 u63 63) u78 78) u127 127),Z35,Z35⟩,⟨(R u84 Z1034 84),(R Z6926 u16 16),(R u84 Z1034 84),(R u84 Z1034 84)⟩,Z2062,(R u109 Z3141 109)⟩,⟨⟨(R u65 Z231 65),(R (R Z5773 u63 63) u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 Z1326 30),(R Z7255 u92 92),(R u30 Z1326 30),(R u30 Z1326 30)⟩,(R u107 Z2270 107),Z3620⟩,⟨⟨Z400,Z6178,Z400,Z400⟩,⟨(R u23 Z1583 23),Z7483,(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u113 Z2506 113),Z4232⟩,⟨⟨(R u109 Z660 109),(R Z6550 u92 92),(R u109 Z660 109),(R u109 Z660 109)⟩,Z1888,(R u56 Z2748 56),Z4981⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5302 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 (R u22 Z1104 22) 30),Z6966,(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,Z2093,(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩,⟨⟨(R Z296 u86 86),Z5845,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1407 u92 92),(R Z7321 u16 16),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u109 Z2317 109),Z3761⟩,⟨⟨Z483,(R Z6266 u16 16),Z483,Z483⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z7619,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,(R u49 Z2526 49),Z4556⟩,⟨⟨Z761,(R Z6736 u24 24),Z761,Z761⟩,Z1966,(R (R (R Z2837 u87 87) u120 120) u127 127),(R Z5065 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5642 u63 63) u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1244 84),Z7023,(R u84 Z1244 84),(R u84 Z1244 84)⟩,Z2201,Z3412⟩,⟨⟨(R Z347 u87 87),Z6010,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1506,(R Z7349 u16 16),Z1506,Z1506⟩,(R u45 Z2333 45),Z3847⟩,⟨⟨(R u43 Z522 43),Z6340,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1769,(R Z7679 u24 24),Z1769,Z1769⟩,Z2575,(R Z4755 u78 78)⟩,⟨⟨Z822,(R Z6806 u24 24),Z822,Z822⟩,Z1987,Z2965,(R (R (R Z5137 u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5166 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z960 u20 20),(R Z6885 u16 16),(R Z960 u20 20),(R Z960 u20 20)⟩,Z2048,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u84 Z184 84),(R (R Z5742 u63 63) u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1310,Z7189,Z1310,Z1310⟩,(R u107 Z2237 107),Z3506⟩,⟨⟨Z388,Z6092,Z388,Z388⟩,⟨(R u30 (R u22 Z1536 22) 30),(R Z7428 u24 24),(R u30 (R u22 Z1536 22) 30),(R u30 (R u22 Z1536 22) 30)⟩,(R Z2457 u16 16),(R Z4148 u78 78)⟩,⟨⟨Z604,(R Z6466 u24 24),Z604,Z604⟩,Z1850,Z2681,Z4876⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5248,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1039 84) u92 92),(R Z6930 u16 16),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,Z2067,Z3158⟩,⟨⟨(R u65 Z239 65),(R (R Z5788 u63 63) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1353,(R (R Z7297 u16 16) u92 92),Z1353,Z1353⟩,(R u124 (R u107 Z2274 107) 124),Z3637⟩,⟨⟨Z405,Z6214,Z405,Z405⟩,⟨Z1599,(R Z7570 u24 24),Z1599,Z1599⟩,(R u113 Z2510 113),Z4464⟩,⟨⟨(R u30 Z688 30),Z6630,(R u30 Z688 30),(R u30 Z688 30)⟩,(R u109 Z1924 109),Z2777,Z4994⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5598,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1114 22),(R Z6974 u24 24),(R u22 Z1114 22),(R u22 Z1114 22)⟩,(R Z2100 u120 120),Z3320⟩,⟨⟨Z300,(R (R Z5862 u63 63) u127 127),Z300,Z300⟩,⟨(R Z1411 u92 92),(R Z7326 u16 16),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u109 Z2321 109),Z3774⟩,⟨⟨Z489,(R Z6278 u16 16),Z489,Z489⟩,⟨(R u128 Z1671 128),(R (R Z7648 u24 24) u92 92),(R u128 Z1671 128),(R u128 Z1671 128)⟩,(R u49 Z2530 49),(R (R Z4586 u63 63) u127 127)⟩,⟨⟨Z773,Z6758,Z773,Z773⟩,Z1972,(R u56 Z2846 56),(R Z5116 u78 78)⟩⟩,⟨⟨⟨Z141,Z5653,Z141,Z141⟩,⟨Z1278,Z7031,Z1278,Z1278⟩,Z2205,Z3433⟩,⟨⟨(R Z351 u87 87),(R Z6038 u16 16),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1513 u94 94),(R Z7373 u16 16),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u45 Z2338 45),Z3866⟩,⟨⟨(R u107 Z547 107),(R Z6402 u24 24),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1775,(R Z7695 u92 92),Z1775,Z1775⟩,(R u113 Z2602 113),(R Z4761 u78 78)⟩,⟨⟨(R Z827 u78 78),(R Z6822 u24 24),(R Z827 u78 78),(R Z827 u78 78)⟩,Z1991,(R Z2972 u60 60),(R Z5142 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5172 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1016 84),Z6911,(R u84 Z1016 84),(R u84 Z1016 84)⟩,Z2054,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨Z189,Z5754,Z189,Z189⟩,⟨(R u30 Z1314 30),Z7198,(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R u107 Z2241 107),Z3561⟩,⟨⟨Z392,Z6118,Z392,Z392⟩,⟨(R u30 Z1542 30),(R Z7432 u24 24),(R u30 Z1542 30),(R u30 Z1542 30)⟩,(R u128 Z2477 128),(R Z4166 u78 78)⟩,⟨⟨(R Z615 u92 92),(R Z6476 u24 24),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1874,(R u113 Z2714 113),Z4896⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5267 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1089 u86 86) u87 87),Z6940,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,Z2077,(R u128 Z3195 128)⟩,⟨⟨Z262,Z5797,Z262,Z262⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z7303 u16 16),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,(R u124 (R u107 Z2278 107) 124),Z3680⟩,⟨⟨(R u65 Z449 65),(R Z6236 u16 16),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1619 u87 87),(R Z7574 u24 24),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u113 Z2515 113),Z4480⟩,⟨⟨(R Z747 u16 16),Z6674,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u109 Z1936 109),(R (R Z2784 u86 86) u120 120),(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5610,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1161 23),(R Z6978 u24 24),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u109 (R u107 Z2139 107) 109),Z3351⟩,⟨⟨(R u23 Z320 23),(R Z5966 u16 16),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z7330 u16 16),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,(R u109 Z2325 109),Z3799⟩,⟨⟨Z505,(R Z6286 u16 16),Z505,Z505⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7667 u24 24),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2551 113),(R (R Z4648 u63 63) u127 127)⟩,⟨⟨Z808,(R Z6773 u16 16),Z808,Z808⟩,Z1979,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z5125 u78 78)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5671 u63 63) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1284,(R Z7111 u24 24),Z1284,Z1284⟩,(R u43 Z2223 43),Z3460⟩,⟨⟨Z357,Z6046,Z357,Z357⟩,⟨(R Z1517 u94 94),(R Z7384 u16 16),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u109 Z2358 109),(R Z3980 u78 78)⟩,⟨⟨(R u107 Z556 107),Z6418,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1781,Z7823,Z1781,Z1781⟩,(R u113 Z2613 113),Z4828⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6826 u24 24),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1995,Z2979,(R Z5149 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5181 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1022 84),(R (R Z6920 u16 16) u24 24),(R u84 Z1022 84),(R u84 Z1022 84)⟩,Z2058,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u65 Z221 65),Z5761,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1320 30),(R Z7234 u24 24),(R u30 Z1320 30),(R u30 Z1320 30)⟩,(R u43 Z2247 43),Z3599⟩,⟨⟨Z396,Z6154,Z396,Z396⟩,⟨Z1575,(R Z7451 u92 92),Z1575,Z1575⟩,(R u49 Z2490 49),(R (R (R Z4186 u63 63) u78 78) u127 127)⟩,⟨⟨(R u45 Z622 45),(R Z6484 u24 24),(R u45 Z622 45),(R u45 Z622 45)⟩,Z1884,(R u113 Z2725 113),(R Z4911 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5283,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1094 u87 87),Z6953,(R Z1094 u87 87),(R Z1094 u87 87)⟩,Z2084,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z277,Z5818,Z277,Z277⟩,⟨Z1364,(R (R Z7308 u16 16) u24 24),Z1364,Z1364⟩,(R u109 Z2313 109),Z3756⟩,⟨⟨Z472,(R (R Z6248 u16 16) u24 24),Z472,Z472⟩,⟨(R (R Z1623 u87 87) u127 127),Z7605,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,(R u113 Z2521 113),Z4532⟩,⟨⟨Z752,(R Z6719 u24 24),Z752,Z752⟩,Z1956,(R u56 (R u23 Z2797 23) 56),Z5045⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5617,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1165 23),Z7009,(R u23 Z1165 23),(R u23 Z1165 23)⟩,Z2169,Z3373⟩,⟨⟨Z333,(R Z5984 u24 24),Z333,Z333⟩,⟨(R u30 Z1471 30),(R (R Z7339 u16 16) u24 24),(R u30 Z1471 30),(R u30 Z1471 30)⟩,Z2329,Z3830⟩,⟨⟨(R Z510 u78 78),Z6326,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1754,(R Z7673 u24 24),Z1754,Z1754⟩,(R u113 Z2555 113),(R (R Z4692 u63 63) u127 127)⟩,⟨⟨Z812,Z6786,Z812,Z812⟩,Z1983,(R u113 Z2928 113),(R Z5129 u78 78)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z5697 u63 63) u127 127),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1301,Z7160,Z1301,Z1301⟩,(R u107 Z2228 107),Z3489⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z6058,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u30 (R u22 Z1527 22) 30),(R Z7411 u24 24),(R u30 (R u22 Z1527 22) 30),(R u30 (R u22 Z1527 22) 30)⟩,(R u45 (R u43 Z2383 43) 45),(R Z4052 u78 78)⟩,⟨⟨Z565,Z6430,Z565,Z565⟩,(R u107 Z1818 107),Z2628,(R (R Z4858 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6863,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2021,(R u124 Z2986 124),(R Z5155 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5160 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z924 84),Z6871,(R u84 Z924 84),(R u84 Z924 84)⟩,Z2044,Z2992⟩,⟨⟨(R u84 Z179 84),Z5712,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1307,(R Z7181 u16 16),Z1307,Z1307⟩,(R u107 Z2234 107),Z3500⟩,⟨⟨Z383,Z6080,Z383,Z383⟩,⟨(R u30 (R u22 Z1533 22) 30),Z7420,(R u30 (R u22 Z1533 22) 30),(R u30 (R u22 Z1533 22) 30)⟩,(R u109 (R u107 Z2421 107) 109),(R Z4142 u78 78)⟩,⟨⟨(R Z590 u16 16),(R Z6450 u24 24),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1833,(R u124 (R u84 Z2669 84) 124),Z4868⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5242,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z6927 u16 16),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,(R u56 Z2063 56),(R u109 Z3150 109)⟩,⟨⟨(R u65 Z232 65),Z5774,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,Z7279,Z1341,Z1341⟩,(R u124 (R u107 Z2271 107) 124),Z3632⟩,⟨⟨Z401,Z6182,Z401,Z401⟩,⟨Z1584,(R Z7505 u24 24),Z1584,Z1584⟩,(R u113 Z2507 113),(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u109 Z663 109),(R Z6554 u92 92),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1889,(R u56 (R u22 Z2749 22) 56),Z4989⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5305,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1105 22),Z6967,(R u22 Z1105 22),(R u22 Z1105 22)⟩,(R Z2096 u120 120),Z3317⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z5846 u63 63) u127 127),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1408 u92 92),(R (R Z7322 u16 16) u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u109 Z2318 109),Z3762⟩,⟨⟨Z484,(R Z6270 u16 16),Z484,Z484⟩,⟨Z1659,Z7623,Z1659,Z1659⟩,(R u49 Z2527 49),Z4560⟩,⟨⟨Z764,Z6742,Z764,Z764⟩,Z1967,(R (R (R Z2838 u87 87) u120 120) u127 127),(R Z5067 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5645,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1251 u86 86) u87 87) u120 120),Z7024,(R (R (R Z1251 u86 86) u87 87) u120 120),(R (R (R Z1251 u86 86) u87 87) u120 120)⟩,Z2202,Z3413⟩,⟨⟨Z348,Z6014,Z348,Z348⟩,⟨Z1507,(R (R Z7355 u16 16) u92 92),Z1507,Z1507⟩,(R u45 Z2334 45),Z3848⟩,⟨⟨(R u43 Z531 43),Z6350,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1770,(R Z7682 u24 24),Z1770,Z1770⟩,(R u49 Z2576 49),(R Z4758 u78 78)⟩,⟨⟨(R Z824 u78 78),Z6810,(R Z824 u78 78),(R Z824 u78 78)⟩,Z1988,(R Z2968 u60 60),(R Z5138 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5167 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z970 84),(R Z6889 u24 24),(R u84 Z970 84),(R u84 Z970 84)⟩,Z2049,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨Z185,(R (R Z5746 u63 63) u127 127),Z185,Z185⟩,⟨Z1311,(R Z7190 u24 24),Z1311,Z1311⟩,(R u107 Z2238 107),Z3553⟩,⟨⟨Z389,Z6094,Z389,Z389⟩,⟨(R u30 (R u22 Z1537 22) 30),(R Z7429 u24 24),(R u30 (R u22 Z1537 22) 30),(R u30 (R u22 Z1537 22) 30)⟩,(R (R Z2458 u16 16) u64 64),(R Z4152 u78 78)⟩,⟨⟨(R Z612 u92 92),(R Z6470 u24 24),(R Z612 u92 92),(R Z612 u92 92)⟩,Z1853,(R u113 Z2708 113),Z4878⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5257 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1040 84) u92 92),Z6933,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,(R u56 Z2068 56),(R u30 Z3176 30)⟩,⟨⟨Z244,Z5789,Z244,Z244⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z7300 u16 16),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,(R u107 Z2275 107),Z3639⟩,⟨⟨(R u1 Z414 1),Z6218,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1601,(R Z7571 u24 24),Z1601,Z1601⟩,(R u113 Z2511 113),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨(R Z693 u16 16),Z6638,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u109 Z1925 109),(R Z2781 u120 120),(R (R Z5001 u63 63) u127 127)⟩⟩,⟨⟨⟨Z87,Z5603,Z87,Z87⟩,⟨(R u30 (R u22 Z1115 22) 30),(R Z6975 u24 24),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,(R Z2101 u120 120),Z3324⟩,⟨⟨(R u23 Z308 23),(R (R Z5868 u63 63) u127 127),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1419,(R Z7327 u16 16),Z1419,Z1419⟩,(R u109 Z2322 109),Z3793⟩,⟨⟨Z495,(R Z6280 u16 16),Z495,Z495⟩,⟨(R (R Z1672 u92 92) u94 94),(R Z7662 u24 24),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,(R u49 Z2531 49),(R (R Z4588 u63 63) u127 127)⟩,⟨⟨Z774,(R Z6766 u16 16),Z774,Z774⟩,Z1973,(R u56 Z2852 56),(R Z5117 u78 78)⟩⟩,⟨⟨⟨Z159,(R (R Z5662 u63 63) u127 127),Z159,Z159⟩,⟨Z1279,(R Z7041 u24 24),Z1279,Z1279⟩,Z2206,Z3434⟩,⟨⟨(R Z352 u87 87),(R Z6040 u16 16),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1514 u94 94),(R Z7374 u16 16),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u45 Z2339 45),Z3868⟩,⟨⟨(R u107 Z548 107),(R Z6404 u24 24),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1778,Z7719,Z1778,Z1778⟩,(R u113 Z2603 113),(R Z4763 u78 78)⟩,⟨⟨(R Z829 u78 78),(R Z6823 u24 24),(R Z829 u78 78),(R Z829 u78 78)⟩,Z1992,(R u124 Z2973 124),(R Z5143 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5173 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1018 84),(R Z6917 u16 16),(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R u56 Z2055 56),(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z194,Z5755,Z194,Z194⟩,⟨Z1317,Z7200,Z1317,Z1317⟩,(R u43 Z2243 43),Z3581⟩,⟨⟨Z393,Z6120,Z393,Z393⟩,⟨Z1572,(R Z7434 u92 92),Z1572,Z1572⟩,(R u128 Z2480 128),(R Z4168 u78 78)⟩,⟨⟨(R Z616 u92 92),(R Z6478 u24 24),(R Z616 u92 92),(R Z616 u92 92)⟩,Z1875,(R u113 Z2718 113),(R (R Z4903 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5269,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1090 u86 86) u87 87),Z6941,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,Z2079,(R u128 Z3196 128)⟩,⟨⟨(R u22 Z263 22),(R (R Z5806 u63 63) u127 127),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1360,(R Z7304 u16 16),Z1360,Z1360⟩,(R u45 Z2299 45),Z3684⟩,⟨⟨Z455,(R Z6238 u16 16),Z455,Z455⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z7575 u24 24),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,(R u113 Z2516 113),Z4492⟩,⟨⟨(R Z748 u16 16),Z6690,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1939,(R Z2785 u86 86),Z5022⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5611,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u23 Z1162 23),(R Z6979 u24 24),(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R u109 (R u107 Z2140 107) 109),Z3352⟩,⟨⟨Z328,Z5974,Z328,Z328⟩,⟨Z1466,(R (R Z7336 u16 16) u24 24),Z1466,Z1466⟩,(R u109 Z2326 109),Z3800⟩,⟨⟨(R Z506 u78 78),Z6298,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7668 u24 24),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2552 113),(R (R Z4672 u63 63) u127 127)⟩,⟨⟨Z809,(R Z6775 u16 16),Z809,Z809⟩,Z1980,Z2893,(R (R (R Z5126 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5678,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1286,(R Z7112 u24 24),Z1286,Z1286⟩,(R u43 Z2225 43),Z3464⟩,⟨⟨Z360,Z6050,Z360,Z360⟩,⟨(R u30 (R u22 Z1521 22) 30),(R Z7388 u16 16),(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,(R u109 Z2360 109),Z4008⟩,⟨⟨(R u107 Z557 107),Z6420,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1782,Z7833,Z1782,Z1782⟩,(R u113 Z2614 113),Z4836⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6833,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2017,Z2982,(R Z5150 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5182 u63 63) u78 78) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1027 84),(R (R Z6922 u16 16) u92 92),(R u84 Z1027 84),(R u84 Z1027 84)⟩,(R u56 Z2059 56),(R u124 (R Z3102 u92 92) 124)⟩,⟨⟨(R u65 Z225 65),Z5763,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1321,(R Z7235 u24 24),Z1321,Z1321⟩,(R u43 Z2249 43),Z3613⟩,⟨⟨Z397,Z6160,Z397,Z397⟩,⟨(R u23 Z1577 23),Z7475,(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u49 Z2496 49),(R (R (R Z4188 u63 63) u78 78) u127 127)⟩,⟨⟨(R u45 Z634 45),(R Z6486 u24 24),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1885,(R u113 Z2726 113),(R Z4915 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5293,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u30 (R u22 Z1100 22) 30),(R Z6959 u24 24),(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,Z2086,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨Z286,(R (R Z5827 u63 63) u127 127),Z286,Z286⟩,⟨Z1365,(R Z7316 u16 16),Z1365,Z1365⟩,(R u109 Z2314 109),Z3758⟩,⟨⟨Z475,(R (R Z6254 u16 16) u92 92),Z475,Z475⟩,⟨(R (R Z1624 u87 87) u127 127),Z7607,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,(R u49 Z2523 49),Z4546⟩,⟨⟨Z753,Z6723,Z753,Z753⟩,Z1959,(R (R Z2834 u120 120) u127 127),(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5623,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1166 23),Z7011,(R u23 Z1166 23),(R u23 Z1166 23)⟩,Z2175,Z3375⟩,⟨⟨Z335,(R Z5990 u92 92),Z335,Z335⟩,⟨Z1503,(R (R Z7340 u16 16) u24 24),Z1503,Z1503⟩,(R u45 Z2330 45),Z3831⟩,⟨⟨(R Z511 u78 78),Z6328,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1755,(R Z7674 u24 24),Z1755,Z1755⟩,(R u113 Z2556 113),Z4704⟩,⟨⟨Z813,Z6787,Z813,Z813⟩,Z1984,(R u113 Z2937 113),(R Z5130 u78 78)⟩⟩,⟨⟨⟨(R u84 Z175 84),Z5700,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1302,(R Z7173 u16 16),Z1302,Z1302⟩,(R u107 Z2229 107),Z3493⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z6062 u92 92),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u30 (R u22 Z1528 22) 30),(R Z7413 u92 92),(R u30 (R u22 Z1528 22) 30),(R u30 (R u22 Z1528 22) 30)⟩,(R u45 (R u43 Z2393 43) 45),Z4080⟩,⟨⟨Z579,Z6434,Z579,Z579⟩,(R u107 Z1819 107),(R (R Z2652 u20 20) u60 60),Z4859⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6865,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2026,(R u124 Z2987 124),(R (R (R Z5156 u63 63) u78 78) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20613 ok20613)
