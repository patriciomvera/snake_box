import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s20580 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819747494782369822) (lf 90117) (lf 90117)) (node (lf 16040386703) (lf 1062924286098341896) (lf 16040386703) (lf 16040386703)) (lf 7315693637) (lf 3211577)) (node (node (lf 5033517067) (lf 7084369471799921393704) (lf 5033517067) (lf 5033517067)) (node (lf 4228276267) (lf 96767761121328) (lf 4228276267) (lf 4228276267)) (lf 130307900154029) (lf 3309933)) (node (node (lf 14832377997) (lf 918834385984782390) (lf 14832377997) (lf 14832377997)) (node (lf 5302198343) (lf 140751448440880) (lf 5302198343) (lf 5302198343)) (lf 9445818464106941382832) (lf 13087014942)) (node (node (lf 57728186064937) (lf 9372081028500401651824) (lf 57728186064937) (lf 57728186064937)) (lf 680007) (lf 17249067249) (lf 1144046255204073507))) (node (node (node (lf 872488965) (lf 139649520484382) (lf 872488965) (lf 872488965)) (node (lf 16174686377) (lf 1153049057083326472) (lf 16174686377) (lf 16174686377)) (lf 7047274535) (lf 3522881)) (node (node (lf 918828891447050372) (lf 1134999473396383784) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16980091053) (lf 104464342564920) (lf 16980091053) (lf 16980091053)) (lf 69826438324303) (lf 3187075)) (node (node (lf 319523) (lf 9372080996614564446262) (lf 319523) (lf 319523)) (node (lf 13893197963) (lf 1153055657642852412) (lf 13893197963) (lf 13893197963)) (lf 16980549861) (lf 139649520484387)) (node (node (lf 1044931881915957384) (lf 936826796945555464) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1810587) (lf 3326211) (lf 138546786844696))) (node (node (node (lf 11074183301) (lf 1144019866924613662) (lf 11074183301) (lf 11074183301)) (node (lf 12013838485) (lf 801728704132038670) (lf 12013838485) (lf 12013838485)) (lf 16175145191) (lf 3440975)) (node (node (lf 1204243) (lf 1135012670757371968) (lf 1204243) (lf 1204243)) (node (lf 1581121) (lf 130855843659886) (lf 1581121) (lf 1581121)) (lf 17114718439) (lf 107213658325016)) (node (node (lf 15369347237) (lf 9372026958916594040896) (lf 15369347237) (lf 15369347237)) (lf 130306960629901) (lf 16980599019) (lf 927848738507571264)) (node (node (lf 97318390243469) (lf 1062937482117349384) (lf 97318390243469) (lf 97318390243469)) (lf 1040479) (lf 3408153) (lf 139649520484376))) (node (node (node (lf 2751668233) (lf 138546787287070) (lf 2751668233) (lf 2751668233)) (node (lf 34638307581975) (lf 140748495519780) (lf 34638307581975) (lf 34638307581975)) (lf 15906726059) (lf 3514795)) (node (node (lf 31337759285257) (lf 138550008840276) (lf 31337759285257) (lf 31337759285257)) (node (lf 1597507) (lf 792724797640802342) (lf 1597507) (lf 1597507)) (lf 132507192107185) (lf 107213658325022)) (node (node (lf 31338833174565) (lf 112156629172300) (lf 31338833174565) (lf 31338833174565)) (lf 130855844045002) (lf 9445872510601273245884) (lf 1135019269370642508)) (node (node (lf 11879669903) (lf 936842190108573704) (lf 11879669903) (lf 11879669903)) (lf 1925351) (lf 3211559) (lf 139646433034264)))) (node (node (node (node (lf 548875) (lf 92365419511838) (lf 548875) (lf 548875)) (node (lf 1071961176731369614) (lf 7231970428395444469768) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 6778560549) (lf 3359035)) (node (node (lf 13624254603) (lf 864783492264230952) (lf 13624254603) (lf 13624254603)) (node (lf 1548349) (lf 114361021759536) (lf 1548349) (lf 1548349)) (lf 132507057627309) (lf 3285391)) (node (node (lf 846764701211852940) (lf 927841585239539766) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 57729259970569) (lf 1153024870645727282) (lf 57729259970569) (lf 57729259970569)) (lf 16443662515) (lf 139651063988254)) (node (node (lf 92919941079177) (lf 114358336872456) (lf 92919941079177) (lf 92919941079177)) (lf 581655) (lf 141304224686273) (lf 1144052852273938499))) (node (node (node (lf 2483134469) (lf 927841584031383582) (lf 2483134469) (lf 2483134469)) (node (lf 132504104607917) (lf 6936615359831718608908) (lf 132504104607917) (lf 132504104607917)) (lf 16040927463) (lf 3227973)) (node (node (lf 5301854223) (lf 100067101442102) (lf 5301854223) (lf 5301854223)) (node (lf 8523358271) (lf 134151156957240) (lf 8523358271) (lf 8523358271)) (lf 13503584177088541573198) (lf 3416479)) (node (node (lf 1368227) (lf 1135012667535720512) (lf 1368227) (lf 1368227)) (node (lf 59929625468997) (lf 140751448604740) (lf 59929625468997) (lf 59929625468997)) (lf 8523800679) (lf 927848737836482614)) (node (node (lf 11611234443) (lf 936830095480487944) (lf 11611234443) (lf 11611234443)) (lf 137453719077018) (lf 3383707) (lf 864783491727163416))) (node (node (node (lf 1105927) (lf 6443040798) (lf 1105927) (lf 1105927)) (node (lf 16443023509) (lf 6936768483318561112078) (lf 16443023509) (lf 16443023509)) (lf 132506789388457) (lf 3359063)) (node (node (lf 1220629) (lf 11543412808) (lf 1220629) (lf 1220629)) (node (lf 35738222010417) (lf 140753461575790) (lf 35738222010417) (lf 35738222010417)) (lf 1974385) (lf 107215269134360)) (node (node (lf 10847144904496058220550) (lf 113256140750920) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 8707854109071898132620) (lf 2072701) (lf 1135014321366990912)) (node (node (lf 130304007577741) (lf 6493992579054663139336) (lf 130304007577741) (lf 130304007577741)) (lf 193520556818524) (lf 3408159) (lf 1080963973643681816))) (node (node (node (lf 92368171745412) (lf 139646433230878) (lf 92368171745412) (lf 92368171745412)) (node (lf 12282380454) (lf 114360350670886) (lf 12282380454) (lf 12282380454)) (lf 16846250155) (lf 3260771)) (node (node (lf 1261038683667218440) (lf 139649520484448) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1663171) (lf 1153024869840420902) (lf 1663171) (lf 1663171)) (lf 132507191877809) (lf 13087637534)) (node (node (lf 26940786663433) (lf 1144026463994642508) (lf 26940786663433) (lf 26940786663433)) (lf 132505178595533) (lf 14093884496544365527102) (lf 1135020368882270286)) (node (node (lf 16040468647) (lf 7231916385199915925512) (lf 16040468647) (lf 16040468647)) (lf 1925315) (lf 3195179) (lf 113256140750872)))) (node (node (node (node (lf 1597573) (lf 100067101294622) (lf 1597573) (lf 1597573)) (node (lf 62126769446953) (lf 936856483759947784) (lf 62126769446953) (lf 62126769446953)) (lf 16443613413) (lf 3195197)) (node (node (lf 1155085) (lf 864783493874843688) (lf 1155085) (lf 1155085)) (node (lf 1581245) (lf 1098975076840013872) (lf 1581245) (lf 1581245)) (lf 9298240007368016167116) (lf 3482023)) (node (node (lf 990895282853150860) (lf 1080963973643927606) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1477237857281671176) (lf 140750105313336) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 68727329415253) (lf 107213658783784)) (node (node (lf 128104447402121) (lf 140750105600060) (lf 128104447402121) (lf 128104447402121)) (lf 1007709) (lf 3187075) (lf 100059182252056))) (node (node (node (lf 4630814725) (lf 1135007169977434142) (lf 4630814725) (lf 4630814725)) (node (lf 11289920813158002606098) (lf 855771899526365196) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1908841) (lf 3375433)) (node (node (lf 1006739465) (lf 100067101638710) (lf 1006739465) (lf 1006739465)) (node (lf 4228309023) (lf 114361827065916) (lf 4228309023) (lf 4228309023)) (lf 16175194347) (lf 3408255)) (node (node (lf 1315106069458231330) (lf 9298077853035035983936) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 12249124504285601103884) (lf 1099008065410072684) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 2105577) (lf 107214598307894)) (node (node (lf 97318390292621) (lf 792721504474628104) (lf 97318390292621) (lf 97318390292621)) (lf 6241820749) (lf 3326221) (lf 100067101294616))) (node (node (node (lf 9597689991) (lf 112155823800350) (lf 9597689991) (lf 9597689991)) (node (lf 134153036398740) (lf 1062963871201722388) (lf 134153036398740) (lf 134153036398740)) (lf 1925227) (lf 3440987)) (node (node (lf 10182981044251920580612) (lf 112161729445964) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1441187618913452080) (lf 792723698129174564) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 62129722695729) (lf 113262784528408)) (node (node (lf 15503532199) (lf 131948912312392) (lf 15503532199) (lf 15503532199)) (lf 61028197556239) (lf 14020088513050138345532) (lf 13087014984)) (node (node (lf 130304812884109) (lf 1153011673687425032) (lf 130304812884109) (lf 130304812884109)) (lf 876647) (lf 3522847) (lf 918839882200645656))) (node (node (node (lf 11275411590) (lf 864785697729937448) (lf 11275411590) (lf 11275411590)) (node (lf 35737953443865) (lf 801734202898137130) (lf 35737953443865) (lf 35737953443865)) (lf 68727060930637) (lf 3211625)) (node (node (lf 1269907) (lf 864791188845625398) (lf 1269907) (lf 1269907)) (node (lf 97926681079912863791333380) (lf 846773490995888176) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 141303419347153) (lf 107214597963806)) (node (node (lf 57727112241161) (lf 9372026966613175435342) (lf 57727112241161) (lf 57727112241161)) (lf 16107839692) (lf 141304358887615) (lf 131954482479188)) (node (node (lf 12819194023) (lf 1153018270757289992) (lf 12819194023) (lf 12819194023)) (lf 1597603) (lf 3178801) (lf 139646433132568)))) (node (node (node (node (lf 1597579) (lf 11543412766) (lf 1597579) (lf 1597579)) (node (lf 11879686313) (lf 1062963870396416008) (lf 11879686313) (lf 11879686313)) (lf 16443547813) (lf 3350935)) (node (node (lf 112711552835723) (lf 1144006672785145896) (lf 112711552835723) (lf 112711552835723)) (node (lf 16980123837) (lf 855781796473192498) (lf 16980123837) (lf 16980123837)) (lf 9298240007367613317292) (lf 3228021)) (node (node (lf 10551960982613777367054) (lf 1135007169977778230) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 5167996939) (lf 140751448539196) (lf 5167996939) (lf 5167996939)) (lf 1675407238955302996) (lf 11544059988)) (node (node (lf 128104984289417) (lf 936825697433911304) (lf 128104984289417) (lf 128104984289417)) (lf 1007643) (lf 3252619) (lf 113254932398104))) (node (node (node (lf 13221568645) (lf 105558753935390) (lf 13221568645) (lf 13221568645)) (node (lf 1089971177395601554) (lf 1153024868095590412) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 13282160193960349040712) (lf 3342667)) (node (node (lf 149534520999944) (lf 918839888643194944) (lf 149534520999944) (lf 149534520999944)) (node (lf 12953575607) (lf 140750240350270) (lf 12953575607) (lf 12953575607)) (lf 17114734831) (lf 3539327)) (node (node (lf 11611218085) (lf 1080969471202066496) (lf 11611218085) (lf 11611218085)) (node (lf 114912724033677) (lf 1153052362329145452) (lf 114912724033677) (lf 114912724033677)) (lf 1024123) (lf 1144014369366499382)) (node (node (lf 130303739125925) (lf 855771899257929736) (lf 130303739125925) (lf 130303739125925)) (lf 1810637) (lf 3178773) (lf 11543412760))) (node (node (node (lf 1122313) (lf 1144026463994478622) (lf 1122313) (lf 1122313)) (node (lf 34638441930791) (lf 90170691354660) (lf 34638441930791) (lf 34638441930791)) (lf 7449960491) (lf 3408225)) (node (node (lf 2080579607) (lf 1135020367338766414) (lf 2080579607) (lf 2080579607)) (node (lf 141300197630113) (lf 1044925280483213348) (lf 141300197630113) (lf 141300197630113)) (lf 1657386792527921200) (lf 138549404860440)) (node (node (lf 15503646887) (lf 1144046255204073544) (lf 15503646887) (lf 15503646887)) (lf 12322920488879339913230) (lf 9445872513900345131228) (lf 112161125466188)) (node (node (lf 8707709974640019669132) (lf 8560036922513145774088) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 106994141370981130044981282) (lf 3260709) (lf 113254932742168))) (node (node (node (lf 2885787659) (lf 94569275064360) (lf 2885787659) (lf 2885787659)) (node (lf 4228358187) (lf 114360619106346) (lf 4228358187) (lf 4228358187)) (lf 13429788193594314358860) (lf 3178861)) (node (node (lf 10403094669) (lf 9371810780636921724982) (lf 10403094669) (lf 10403094669)) (node (lf 112163408068740) (lf 1153024870511509552) (lf 112163408068740) (lf 112163408068740)) (lf 132506789224625) (lf 112163272884254)) (node (node (lf 31338833158153) (lf 1144052852273938516) (lf 31338833158153) (lf 31338833158153)) (lf 64327135043605) (lf 140754603065534) (lf 138549404860512)) (node (node (lf 16040583339) (lf 855758700152291336) (lf 16040583339) (lf 16040583339)) (lf 7852597349) (lf 3162419) (lf 1135039055815114776))))) (node (node (node (node (node (lf 90119) (lf 864783491727163422) (lf 90119) (lf 90119)) (node (lf 16040583311) (lf 1071931485487300616) (lf 16040583311) (lf 16040583311)) (lf 7315693605) (lf 3227961)) (node (node (lf 9597722763) (lf 819747497601056808) (lf 9597722763) (lf 9597722763)) (node (lf 11585104751533025017882) (lf 846773497706807344) (lf 11585104751533025017882) (lf 11585104751533025017882)) (lf 132507057823917) (lf 3342701)) (node (node (lf 12684796045) (lf 8855355989767643299894) (lf 12684796045) (lf 12684796045)) (node (lf 6912811079) (lf 1153049059767681072) (lf 6912811079) (lf 6912811079)) (lf 9445818463007429755056) (lf 131952334995486)) (node (node (lf 57727649128457) (lf 74772361183240) (lf 57727649128457) (lf 57727649128457)) (lf 974931) (lf 17249067201) (lf 1144046255204073539))) (node (node (node (lf 2483101701) (lf 864791188308672542) (lf 2483101701) (lf 2483101701)) (node (lf 16174817457) (lf 1153052355618258952) (lf 16174817457) (lf 16174817457)) (lf 7449927719) (lf 3547567)) (node (node (lf 1171471) (lf 1144006672785342504) (lf 1171471) (lf 1171471)) (node (lf 1564735) (lf 107762877497400) (lf 1564735) (lf 1564735)) (lf 69826438291535) (lf 3219847)) (node (node (lf 352291) (lf 918839882200711232) (lf 352291) (lf 352291)) (node (lf 8634004080183119200394) (lf 140751448555582) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2072821) (lf 139649520484419)) (node (node (lf 1044931881915941000) (lf 1152999579059339272) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 2056395) (lf 3350935) (lf 139646432690200))) (node (node (node (lf 13221666949) (lf 112155286896670) (lf 13221666949) (lf 13221666949)) (node (lf 16443138213) (lf 846764700405825550) (lf 16443138213) (lf 16443138213)) (lf 132506789404841) (lf 3457359)) (node (node (lf 3422724115) (lf 1144019870012129344) (lf 3422724115) (lf 3422724115)) (node (lf 35738356260921) (lf 17181573280) (lf 35738356260921) (lf 35738356260921)) (lf 16040911055) (lf 11544059928)) (node (node (lf 8412490009117514285188) (lf 9372081002112122585152) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8707854109071898132676) (lf 17114816755) (lf 107215269298240)) (node (node (lf 130304007577765) (lf 1098966279136378888) (lf 130304007577765) (lf 130304007577765)) (lf 778271) (lf 3424537) (lf 864791188308672536))) (node (node (node (lf 4899151881) (lf 139646433132574) (lf 4899151881) (lf 4899151881)) (node (lf 105015642841255) (lf 792724804620124198) (lf 105015642841255) (lf 105015642841255)) (lf 16846282987) (lf 3539297)) (node (node (lf 1261021641035644936) (lf 139649520484436) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 565315) (lf 8560081975002093977638) (lf 565315) (lf 565315)) (lf 132507192074449) (lf 11543011358)) (node (node (lf 22542605918217) (lf 1080976068271833164) (lf 22542605918217) (lf 22542605918217)) (lf 114363102478478) (lf 2089087) (lf 1144026468625399884)) (node (node (lf 16040468651) (lf 792708304966385672) (lf 16040468651) (lf 16040468651)) (lf 1990887) (lf 3227943) (lf 112155823800344)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080956277062172702) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176731336846) (lf 936852085713371144) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 15906709733) (lf 3391803)) (node (node (lf 11476787339) (lf 7527136365566029725736) (lf 11476787339) (lf 11476787339)) (node (lf 8389140541) (lf 1044931881311469616) (lf 8389140541) (lf 8389140541)) (lf 139104127590573) (lf 3342703)) (node (node (lf 990895282853200020) (lf 8855364996966898057270) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1477237857281687620) (lf 1153025970157371442) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 16846315699) (lf 878307491728326696)) (node (node (lf 128104447402149) (lf 140746615840776) (lf 128104447402149) (lf 128104447402149)) (lf 974871) (lf 17248952513) (lf 1144052856904466556))) (node (node (node (lf 4630618117) (lf 100061195714590) (lf 4630618117) (lf 4630618117)) (node (lf 132504104607913) (lf 792721504743063564) (lf 132504104607913) (lf 132504104607913)) (lf 15638257831) (lf 3260741)) (node (node (lf 13892706443) (lf 918834391085056054) (lf 13892706443) (lf 13892706443)) (node (lf 35738356211743) (lf 17181179960) (lf 35738356211743) (lf 35738356211743)) (lf 13503584177088541540430) (lf 3506557)) (node (node (lf 1400995) (lf 1144019866924679232) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 1062977069367787624) (lf 59928551661581) (lf 59928551661581)) (lf 8523800631) (lf 100062001020963)) (node (node (lf 15772000427) (lf 1153002877594271752) (lf 15772000427) (lf 15772000427)) (lf 6510321749) (lf 3178765) (lf 92365419511832))) (node (node (node (lf 2617319431) (lf 131948912115742) (lf 2617319431) (lf 2617319431)) (node (lf 103366039732372) (lf 1153024868229808142) (lf 103366039732372) (lf 103366039732372)) (lf 15638241449) (lf 3424599)) (node (node (lf 46730922074131) (lf 11543511112) (lf 46730922074131) (lf 46730922074131)) (node (lf 1441187619047702584) (lf 747687701855387684) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 62129856946281) (lf 13086818328)) (node (node (lf 88859811120682653817520134) (lf 131948912214088) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 8707854107422429315212) (lf 68727329366077) (lf 1144021520621748288)) (node (node (lf 103915460010125) (lf 738665109437841416) (lf 103915460010125) (lf 103915460010125)) (lf 23623114846) (lf 3440927) (lf 1135007169977434136))) (node (node (node (lf 9195012228) (lf 1135039055815114782) (lf 9195012228) (lf 9195012228)) (node (lf 12752183462) (lf 1044926383753330726) (lf 12752183462) (lf 12752183462)) (lf 15772246187) (lf 3309923)) (node (node (lf 1261038683667202056) (lf 1135039059036438640) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1613893) (lf 1153019372550635562) (lf 1613893) (lf 1613893)) (lf 141303419347177) (lf 100059182293022)) (node (node (lf 57727649128487) (lf 9372081008709192351820) (lf 57727649128487) (lf 57727649128487)) (lf 14027440332) (lf 14093884494345342271550) (lf 1144027568137027662)) (node (node (lf 12819243151) (lf 936845488643506184) (lf 12819243151) (lf 12819243151)) (lf 1925283) (lf 3244331) (lf 1144027563506122776)))) (node (node (node (node (lf 1138823) (lf 105564659515422) (lf 1138823) (lf 1138823)) (node (lf 7583703081) (lf 8707745983091911983112) (lf 7583703081) (lf 7583703081)) (lf 15906676933) (lf 3244349)) (node (node (lf 1207006482449645572) (lf 9298023796645367906344) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16980123837) (lf 140749300826160) (lf 16980123837) (lf 16980123837)) (lf 9298240007368016167084) (lf 3506545)) (node (node (lf 10551960965571011592206) (lf 1135007169977679926) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663051) (lf 17181573176) (lf 1663051) (lf 1663051)) (lf 68727329300565) (lf 105564659515427)) (node (node (lf 97318121808009) (lf 720652915320127496) (lf 97318121808009) (lf 97318121808009)) (lf 761883) (lf 3195139) (lf 105557411479576))) (node (node (node (lf 9463472261) (lf 1144014369366392862) (lf 9463472261) (lf 9463472261)) (node (lf 12282388627) (lf 114359947853836) (lf 12282388627) (lf 12282388627)) (lf 62129454243913) (lf 3408201)) (node (node (lf 3288457229) (lf 1080963977670688822) (lf 3288457229) (lf 3288457229)) (node (lf 8523341879) (lf 1044938478381236284) (lf 8523341879) (lf 8523341879)) (lf 140203907735783) (lf 3441023)) (node (node (lf 10773348921001831055364) (lf 927847081992372288) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912724082829) (lf 140753864622196) (lf 114912724082829) (lf 114912724082829)) (lf 17181868264) (lf 1135007172595253302)) (node (node (lf 130304007577771) (lf 801728703729385480) (lf 130304007577771) (lf 130304007577771)) (lf 8389369941) (lf 3375377) (lf 105564659515416))) (node (node (node (lf 11208302727) (lf 112156629106718) (lf 11208302727) (lf 11208302727)) (node (lf 1499191) (lf 747687708834709540) (lf 1499191) (lf 1499191)) (lf 7449976939) (lf 3473755)) (node (node (lf 1243039678052057092) (lf 112161729544268) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 141300197744817) (lf 8560081973902582349860) (lf 141300197744817) (lf 141300197744817)) (lf 1657386792662171752) (lf 13086916632)) (node (node (lf 100616656707719) (lf 138546787385416) (lf 100616656707719) (lf 100616656707719)) (lf 12322920488879339946054) (lf 141304224768237) (lf 131954482479176)) (node (node (lf 6936768500368374268044) (lf 6494001586253917896712) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 942183) (lf 3178789) (lf 105559559241752))) (node (node (node (lf 11275411588) (lf 918828893258481704) (lf 11275411588) (lf 11275411588)) (node (lf 1405158271937331240) (lf 93469226237994) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 13429788193594314408036) (lf 3228009)) (node (node (lf 1269899) (lf 7527136373262611120182) (lf 1269899) (lf 1269899)) (node (lf 97926681115941660810297348) (lf 882802288551723056) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 141303419347121) (lf 107215269134366)) (node (node (lf 31339370061861) (lf 139646433230932) (lf 31339370061861) (lf 31339370061861)) (lf 696403) (lf 140204578824383) (lf 138551552344148)) (node (node (lf 11476983951) (lf 801715504221143048) (lf 11476983951) (lf 11476983951)) (lf 8929278100447367282850) (lf 3211569) (lf 131948912312344)))) (node (node (node (node (lf 1597587) (lf 11543511070) (lf 1597587) (lf 1597587)) (node (lf 12953460909) (lf 1071971069651173384) (lf 12953460909) (lf 12953460909)) (lf 15369543845) (lf 3375425)) (node (node (lf 11610988677) (lf 92365419872296) (lf 11610988677) (lf 11610988677)) (node (lf 1548461) (lf 114361155977266) (lf 1548461) (lf 1548461)) (lf 1957999) (lf 3277173)) (node (node (lf 86441664369572064459407374) (lf 1144014369366736950) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 99740291179273090748661770) (lf 1153049060572987452) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16980549875) (lf 13087637588)) (node (node (lf 792726454291169416) (lf 720654014831771656) (lf 792726454291169416) (lf 792726454291169416)) (lf 104576584825608356753915930) (lf 3260675) (lf 5637390360))) (node (node (node (lf 10000375941) (lf 105559559241758) (lf 10000375941) (lf 10000375941)) (node (lf 12685041829) (lf 738678309348737038) (lf 12685041829) (lf 12685041829)) (lf 13282160193960349040680) (lf 3375437)) (node (node (lf 1225005487863463944) (lf 105564659679296) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 140200686117047) (lf 114362363936836) (lf 140200686117047) (lf 140200686117047)) (lf 16175194319) (lf 13086515230)) (node (node (lf 11342749829) (lf 1135012667535818816) (lf 11342749829) (lf 11342749829)) (lf 121510062301325) (lf 1040507) (lf 105564055601216)) (node (node (lf 103915460059277) (lf 882793497022201864) (lf 103915460059277) (lf 103915460059277)) (lf 2072797) (lf 3195157) (lf 11543511064))) (node (node (node (lf 1677795335) (lf 1135020364117164062) (lf 1677795335) (lf 1677795335)) (node (lf 31339772698647) (lf 846766900637040676) (lf 31339772698647) (lf 31339772698647)) (lf 16040960235) (lf 3440993)) (node (node (lf 3691192343) (lf 1144027566593523790) (lf 3691192343) (lf 3691192343)) (node (lf 869299194305052832) (lf 140748494667812) (lf 869299194305052832) (lf 869299194305052832)) (lf 132507192107241) (lf 138551552344088)) (node (node (lf 8486322021408760414342) (lf 1144052852273938504) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 100949364644899552838074382) (lf 9445872513900345131196) (lf 112163272949836)) (node (node (lf 8707709976289488437388) (lf 1153012773199069192) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1925349) (lf 3309861) (lf 5637734424))) (node (node (node (lf 2885804043) (lf 1080958479844114472) (lf 2885804043) (lf 2885804043)) (node (lf 4094058539) (lf 1044928582776586282) (lf 4094058539) (lf 4094058539)) (lf 139104396091627) (lf 3195245)) (node (node (lf 12684845197) (lf 100062001168438) (lf 12684845197) (lf 12684845197)) (node (lf 1026932878448541828) (lf 1044949474571255856) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 141303419117745) (lf 113262784528414)) (node (node (lf 57728185999397) (lf 1135039055815114848) (lf 57728185999397) (lf 57728185999397)) (lf 12544308438262509879364) (lf 140204511707326) (lf 138551552344160)) (node (node (lf 16040419471) (lf 882780298319167496) (lf 16040419471) (lf 16040419471)) (lf 7047258181) (lf 3195187) (lf 1144046255204073496))))) (node (node (node (node (node (lf 155655) (lf 92363808899102) (lf 155655) (lf 155655)) (node (lf 1071961176731369638) (lf 1098953083654176776) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 7852564549) (lf 3277113)) (node (node (lf 10403029131) (lf 9297978760649094119464) (lf 10403029131) (lf 10403029131)) (node (lf 11585104751533024952346) (lf 855780696961564720) (lf 11585104751533024952346) (lf 11585104751533024952346)) (lf 139104396091597) (lf 3162479)) (node (node (lf 14832279693) (lf 9298077847537477845046) (lf 14832279693) (lf 14832279693)) (node (lf 4899528711) (lf 1153051258790969392) (lf 4899528711) (lf 4899528711)) (lf 8255348851) (lf 131954482479134)) (node (node (lf 57728185999369) (lf 74773166489608) (lf 57728185999369) (lf 57728185999369)) (lf 778263) (lf 17249050865) (lf 1144046259834699888))) (node (node (node (lf 4630585349) (lf 100060390408222) (lf 4630585349) (lf 4630585349)) (node (lf 106114751766697) (lf 1153055654153191432) (lf 106114751766697) (lf 106114751766697)) (lf 7986798631) (lf 3178821)) (node (node (lf 2080497675) (lf 9372026945722454507560) (lf 2080497675) (lf 2080497675)) (node (lf 4362592311) (lf 13959954488) (lf 4362592311) (lf 4362592311)) (lf 13503584177088541573222) (lf 3375485)) (node (node (lf 417827) (lf 927847081589669952) (lf 417827) (lf 417827)) (node (lf 1679437) (lf 1062963874422947908) (lf 1679437) (lf 1679437)) (lf 2007269) (lf 878307492667850806)) (node (node (lf 1400875) (lf 720657313366704136) (lf 1400875) (lf 1400875)) (lf 1663131) (lf 3449251) (lf 94569274605592))) (node (node (node (lf 13221798021) (lf 113254932742174) (lf 13221798021) (lf 13221798021)) (node (lf 12684927125) (lf 114359947870222) (lf 12684927125) (lf 12684927125)) (lf 15638257833) (lf 3375445)) (node (node (lf 12013707411) (lf 112161729380424) (lf 12013707411) (lf 12013707411)) (node (lf 35738356260913) (lf 140753058922600) (lf 35738356260913) (lf 35738356260913)) (lf 17114718415) (lf 13087637528)) (node (node (lf 10846928731713944436742) (lf 112155823800392) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 8117504253868195217548) (lf 17114816747) (lf 107215269396544)) (node (node (lf 103915728511117) (lf 140748226887688) (lf 103915728511117) (lf 103915728511117)) (lf 193520556818524) (lf 3522841) (lf 100060390408216))) (node (node (node (lf 4899282953) (lf 131948912312350) (lf 4899282953) (lf 4899282953)) (node (lf 104465887019174) (lf 91270202982438) (lf 104465887019174) (lf 104465887019174)) (lf 16040943819) (lf 3162467)) (node (node (lf 1261038683667218452) (lf 131952938975328) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 614467) (lf 1153018272770555942) (lf 614467) (lf 614467)) (lf 132507192074417) (lf 11544059934)) (node (node (lf 57727112241189) (lf 1135019264605585484) (lf 57727112241189) (lf 57727112241189)) (lf 130855844044942) (lf 14093884496544902529118) (lf 113262784577614)) (node (node (lf 12819243175) (lf 6936768480020026228744) (lf 12819243175) (lf 12819243175)) (lf 1892547) (lf 3326247) (lf 112156629106712)))) (node (node (node (node (lf 1106053) (lf 1134999473395925022) (lf 1106053) (lf 1106053)) (node (lf 1450033) (lf 1153024867827154952) (lf 1450033) (lf 1450033)) (lf 15638241477) (lf 3506491)) (node (node (lf 13624500363) (lf 7600923341861002149928) (lf 13624500363) (lf 13624500363)) (node (lf 173731159212093) (lf 1062946279820984368) (lf 173731159212093) (lf 173731159212093)) (lf 130307497500845) (lf 3375473)) (node (node (lf 990895282853200012) (lf 9371873831031705026614) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1477220814650114056) (lf 140751448457266) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 137455330025650) (lf 107213658587176)) (node (node (lf 97318121824393) (lf 17181179987) (lf 97318121824393) (lf 97318121824393)) (lf 12618104422855913029654) (lf 1157564759124345024) (lf 92361661333528))) (node (node (node (lf 2483200005) (lf 100062001020958) (lf 2483200005) (lf 2483200005)) (node (lf 1080969475564863656) (lf 87970325921804) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 16040911015) (lf 3293509)) (node (node (lf 13892706439) (lf 927841590339813430) (lf 13892706439) (lf 13892706439)) (node (lf 69823350956087) (lf 855787294031331388) (lf 69823350956087) (lf 69823350956087)) (lf 13503584176538450182222) (lf 3359103)) (node (node (lf 1466531) (lf 918839882737614912) (lf 1466531) (lf 1466531)) (node (lf 12249124496039062568972) (lf 1071984268622545000) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 17248985321) (lf 100066497658934)) (node (node (lf 1053936882281627786) (lf 738678308946083848) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 6510321741) (lf 3244301) (lf 1134999473395925016))) (node (node (node (lf 2617368583) (lf 138546787188766) (lf 2617368583) (lf 2617368583)) (node (lf 134153036513444) (lf 936853185627668494) (lf 134153036513444) (lf 134153036513444)) (lf 16175145129) (lf 3359067)) (node (node (lf 46730922074117) (lf 131952938975304) (lf 46730922074117) (lf 46730922074117)) (node (lf 1441187619047702576) (lf 8560036937906308562980) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 62129856946225) (lf 112163272884248)) (node (node (lf 12282306727) (lf 138546787287112) (lf 12282306727) (lf 12282306727)) (lf 8707854109071898083468) (lf 14020088513050675347548) (lf 13086916680)) (node (node (lf 130304812884133) (lf 936838891573641224) (lf 130304812884133) (lf 130304812884133)) (lf 843877) (lf 3473695) (lf 1144014369366392856))) (node (node (node (lf 92368171745412) (lf 1144046255204073502) (lf 92368171745412) (lf 92368171745412)) (node (lf 35737953558553) (lf 140748629737510) (lf 35737953558553) (lf 35737953558553)) (lf 1941613) (lf 3342691)) (node (node (lf 1269787) (lf 1144046258291196016) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 1153024870108856362) (lf 46734412161093) (lf 46734412161093)) (lf 132507057856721) (lf 100066497314846)) (node (node (lf 31338833174537) (lf 1135020364117213262) (lf 31338833174537) (lf 31338833174537)) (lf 131955422773452) (lf 115457101795695841518534718) (lf 10939531348)) (node (node (lf 16040583345) (lf 8560081958509419560968) (lf 16040583345) (lf 16040583345)) (lf 1990851) (lf 3309867) (lf 6443139096)))) (node (node (node (node (lf 1204359) (lf 11543314462) (lf 1204359) (lf 1204359)) (node (lf 7583834161) (lf 1153029265873731592) (lf 7583834161) (lf 7583834161)) (lf 15906676901) (lf 3277117)) (node (node (lf 11610988683) (lf 9371810772940340330536) (lf 11610988683) (lf 11610988683)) (node (lf 12953559213) (lf 97867272749106) (lf 12953559213) (lf 12953559213)) (lf 8855504637150434525356) (lf 3178869)) (node (node (lf 10551960982613777399830) (lf 1144014369366638646) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5302231115) (lf 1153025970828460092) (lf 5302231115) (lf 5302231115)) (lf 1675407238955417700) (lf 105564659540032)) (node (node (lf 128104984289445) (lf 630578718380752904) (lf 128104984289445) (lf 128104984289445)) (lf 1007691) (lf 3219847) (lf 4832083992))) (node (node (node (lf 10000343173) (lf 105557948629022) (lf 10000343173) (lf 10000343173)) (node (lf 16308953267) (lf 140748226920460) (lf 16308953267) (lf 16308953267)) (lf 62129454227529) (lf 3424585)) (node (node (lf 3288457225) (lf 1144014372453990454) (lf 3288457225) (lf 3288457225)) (node (lf 8523341855) (lf 140750106132540) (lf 8523341855) (lf 8523341855)) (lf 16175194343) (lf 3473791)) (node (node (lf 10773348921001831055364) (lf 8855365002464456196160) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130305886871693) (lf 1153051262549065832) (lf 130305886871693) (lf 130305886871693)) (lf 2056315) (lf 1135014320695902262)) (node (node (lf 103915460059301) (lf 87970057486344) (lf 103915460059301) (lf 103915460059301)) (lf 8389369933) (lf 3457297) (lf 11543314456))) (node (node (node (lf 11208351879) (lf 1080976068271767582) (lf 11208351879) (lf 11208351879)) (node (lf 34638441930803) (lf 765702107344224292) (lf 34638441930803) (lf 34638441930803)) (lf 7315742795) (lf 3318163)) (node (node (lf 1220755) (lf 113261241073742) (lf 1220755) (lf 1220755)) (node (lf 141300197744801) (lf 1153018272636338212) (lf 141300197744801) (lf 141300197744801)) (lf 1657386792662171696) (lf 13087014936)) (node (node (lf 127005875314855) (lf 139646433230920) (lf 127005875314855) (lf 127005875314855)) (lf 12322848423038629232654) (lf 141304224719085) (lf 138551552344136)) (node (node (lf 8707709976289488486564) (lf 747672308692598792) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 942187) (lf 3195173) (lf 1080969471201902616))) (node (node (node (lf 1138699) (lf 927836092513239080) (lf 1138699) (lf 1138699)) (node (lf 1405154423445192728) (lf 846770199171924010) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 13429734148749317144652) (lf 3309929)) (node (node (lf 10805797013) (lf 864791189650931766) (lf 10805797013) (lf 10805797013)) (node (lf 97926681115943859833552900) (lf 1044931877552980016) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 132507057660081) (lf 10939334686)) (node (node (lf 26940786647049) (lf 1135039055815114836) (lf 26940786647049) (lf 26940786647049)) (lf 64327672045637) (lf 140754603163886) (lf 139651063988308)) (node (node (lf 16040419495) (lf 936846588155150344) (lf 16040419495) (lf 16040419495)) (lf 1876069) (lf 3244337) (lf 138546787385368)))) (node (node (node (node (lf 7158066364012550996100) (lf 131952938975262) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174686381) (lf 1098992667415445512) (lf 16174686381) (lf 16174686381)) (lf 1892455) (lf 3440961)) (node (node (lf 112711552835717) (lf 1144006672785244200) (lf 112711552835717) (lf 112711552835717)) (node (lf 16980091053) (lf 1044932980823097394) (lf 16980091053) (lf 16980091053)) (lf 69826572574827) (lf 3252619)) (node (node (lf 1573025) (lf 9298239977124063477814) (lf 1573025) (lf 1573025)) (node (lf 13893214411) (lf 1153051259596275772) (lf 13893214411) (lf 13893214411)) (lf 2007283) (lf 11544060000)) (node (node (lf 1044931881915957412) (lf 639585917635510280) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1810635) (lf 3285391) (lf 6442696728))) (node (node (node (lf 11074117765) (lf 1080969471201902622) (lf 11074117765) (lf 11074117765)) (node (lf 12685041813) (lf 765699907113009166) (lf 12685041813) (lf 12685041813)) (lf 108807456308923179341512744) (lf 3391821)) (node (node (lf 149536802717704) (lf 105564659777600) (lf 149536802717704) (lf 149536802717704)) (node (lf 17114341567) (lf 127557308776552) (lf 17114341567) (lf 17114341567)) (lf 17114718443) (lf 10938990616)) (node (node (lf 15369314469) (lf 1080969471202164800) (lf 15369314469) (lf 15369314469)) (lf 130306155323533) (lf 17114833147) (lf 107215269199936)) (node (node (lf 130303739125901) (lf 114359947821064) (lf 130303739125901) (lf 130303739125901)) (lf 794719) (lf 3277077) (lf 131952938975256))) (node (node (node (lf 1677795333) (lf 6443139102) (lf 1677795333) (lf 1677795333)) (node (lf 65424767508519) (lf 114360216453156) (lf 65424767508519) (lf 65424767508519)) (lf 16846266603) (lf 3473761)) (node (node (lf 2080563219) (lf 11543511124) (lf 2080563219) (lf 2080563219)) (node (lf 1153027620231151792) (lf 1153024869706203172) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 141303419363565) (lf 139648916504600)) (node (node (lf 1384489) (lf 927853679062138956) (lf 1384489) (lf 1384489)) (lf 131405666967755) (lf 9445872513900345000124) (lf 112163273048140)) (node (node (lf 11879669927) (lf 6494019600652427411464) (lf 11879669927) (lf 11879669927)) (lf 1990885) (lf 3326245) (lf 6443040792))) (node (node (node (lf 5033287691) (lf 1135001675372658728) (lf 5033287691) (lf 5033287691)) (node (lf 4093992987) (lf 140748898172970) (lf 4093992987) (lf 4093992987)) (lf 132507057873069) (lf 3244397)) (node (node (lf 10805747853) (lf 1144014369366540342) (lf 10805747853) (lf 10805747853)) (node (lf 125357547602052) (lf 1062963873080770608) (lf 125357547602052) (lf 125357547602052)) (lf 9445818464107210014896) (lf 13086916638)) (node (node (lf 57727112224777) (lf 1144046255204073568) (lf 57727112224777) (lf 57727112224777)) (lf 12544200348022960848916) (lf 17249067261) (lf 139648916504672)) (node (node (lf 12819161231) (lf 114358336552968) (lf 12819161231) (lf 12819161231)) (lf 7047258149) (lf 3227955) (lf 1144052852273938456))))) (node (node (node (node (node (lf 155659) (lf 927833887449874462) (lf 155659) (lf 155659)) (node (lf 1071953479747289230) (lf 140746615619592) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 7852564517) (lf 3326265)) (node (node (lf 11476770955) (lf 9371765736944066543656) (lf 11476770955) (lf 11476770955)) (node (lf 11585104751532353863706) (lf 882802294725836848) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 139104396091565) (lf 3211631)) (node (node (lf 14832607373) (lf 9371864823832450269238) (lf 14832607373) (lf 14832607373)) (node (lf 57729259987013) (lf 1153052358302613552) (lf 57729259987013) (lf 57729259987013)) (lf 7852679219) (lf 138551552344094)) (node (node (lf 97318121824421) (lf 114358336774152) (lf 97318121824421) (lf 97318121824421)) (lf 974919) (lf 17249050817) (lf 1144052852273938467))) (node (node (node (lf 1409392645) (lf 918834384642424862) (lf 1409392645) (lf 1409392645)) (node (lf 132503030833321) (lf 720654015100207116) (lf 132503030833321) (lf 132503030833321)) (lf 6912794663) (lf 3195205)) (node (node (lf 2080497671) (lf 9372080988917983051816) (lf 2080497671) (lf 2080497671)) (node (lf 4362592287) (lf 127554087092280) (lf 4362592287) (lf 4362592287)) (lf 13503521126143666995278) (lf 3391869)) (node (node (lf 1351843) (lf 105559559307328) (lf 1351843) (lf 1351843)) (node (lf 59928551710789) (lf 1071971073677705284) (lf 59928551710789) (lf 59928551710789)) (lf 8523800691) (lf 107214598111286)) (node (node (lf 1342130965958639626) (lf 666607515399782408) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 2056347) (lf 3547567) (lf 819747494782369816))) (node (node (node (lf 7231862348606289805445) (lf 5637734430) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16443220133) (lf 140748226936846) (lf 16443220133) (lf 16443220133)) (lf 16175145189) (lf 3391829)) (node (node (lf 97866870849683) (lf 113261241024584) (lf 97866870849683) (lf 97866870849683)) (node (lf 35738356228145) (lf 140753327358060) (lf 35738356228145) (lf 35738356228145)) (lf 9372026984762366017742) (lf 107214597963800)) (node (node (lf 10847144912192706764834) (lf 113255335444552) (lf 10847144912192706764834) (lf 10847144912192706764834)) (lf 8707800064226900869260) (lf 1144052860663513322) (lf 1080971125838446656)) (node (node (lf 130304812916909) (lf 6125057697579801018376) (lf 130304812916909) (lf 130304812916909)) (lf 193520556818524) (lf 3359007) (lf 100062001020952))) (node (node (node (lf 40134926082057) (lf 138546787385374) (lf 40134926082057) (lf 40134926082057)) (node (lf 12752183474) (lf 846768000148668454) (lf 12752183474) (lf 12752183474)) (lf 16040943787) (lf 3195235)) (node (node (lf 10330428896601853558792) (lf 138550008840288) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1614019) (lf 1044926379994841126) (lf 1614019) (lf 1614019)) (lf 141303419363537) (lf 11543273502)) (node (node (lf 31339370061863) (lf 1144026463994544204) (lf 31339370061863) (lf 31339370061863)) (lf 130855776895118) (lf 14093884496544902398014) (lf 113262784675918)) (node (node (lf 11879637135) (lf 7010555456314998652936) (lf 11879637135) (lf 11879637135)) (lf 1990891) (lf 3162411) (lf 1144026463994478616)))) (node (node (node (node (lf 1138821) (lf 1144006672784883742) (lf 1138821) (lf 1138821)) (node (lf 4362477609) (lf 936853185225015304) (lf 4362477609) (lf 4362477609)) (lf 15638241445) (lf 3178813)) (node (node (lf 7453250302387237781643) (lf 864783493069537320) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953559213) (lf 1071953479075741744) (lf 12953559213) (lf 12953559213)) (lf 139104127393965) (lf 3457393)) (node (node (lf 990895282450497676) (lf 100062001266742) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1477237857281687560) (lf 855787287454646328) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 2007157) (lf 92364614205475)) (node (node (lf 128104984289447) (lf 140750105501756) (lf 128104984289447) (lf 128104984289447)) (lf 761931) (lf 3162371) (lf 11542970392))) (node (node (node (lf 4630683653) (lf 1080963973643681822) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 846764700271607820) (lf 1466419) (lf 1466419)) (lf 130857454854310) (lf 3342661)) (node (node (lf 113259295359110) (lf 100067101540406) (lf 113259295359110) (lf 113259295359110)) (node (lf 69823350956063) (lf 882808891795603516) (lf 69823350956063) (lf 69823350956063)) (lf 140203907735787) (lf 3383707)) (node (node (lf 1315073083908046852) (lf 918839883542921280) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 12249124504285601153036) (lf 1071986467645800556) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 2105589) (lf 100062001127478)) (node (node (lf 97318390292645) (lf 765699906710355976) (lf 97318390292645) (lf 97318390292645)) (lf 8389402717) (lf 3293453) (lf 1144006672784883736))) (node (node (node (lf 4765048839) (lf 139646433034270) (lf 4765048839) (lf 4765048839)) (node (lf 134153036513428) (lf 1153024868632461332) (lf 134153036513428) (lf 134153036513428)) (lf 1080992019110461608) (lf 3391835)) (node (node (lf 1243006692703223812) (lf 139649520484424) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1441187619047669808) (lf 1153012775078117412) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 62129856913457) (lf 113260637044760)) (node (node (lf 11342766215) (lf 139646433132616) (lf 11342766215) (lf 11342766215)) (lf 1695823) (lf 14020088513050675216444) (lf 10939531336)) (node (node (lf 130303739076749) (lf 8560027915313891016712) (lf 130303739076749) (lf 130303739076749)) (lf 876645) (lf 3490079) (lf 105557948629016))) (node (node (node (lf 92368171745412) (lf 1144052852273938462) (lf 92368171745412) (lf 92368171745412)) (node (lf 31339772715033) (lf 792727003643379754) (lf 31339772715033) (lf 31339772715033)) (lf 68727060930661) (lf 3178857)) (node (node (lf 253979) (lf 1144052855360962684) (lf 253979) (lf 253979)) (node (lf 46734143692805) (lf 1153025969620500522) (lf 46734143692805) (lf 46734143692805)) (lf 132507057856689) (lf 100060054863902)) (node (node (lf 57728185999399) (lf 1144027563506270286) (lf 57728185999399) (lf 57728185999399)) (lf 16107839694) (lf 141304358985967) (lf 13087014996)) (node (node (lf 16040468623) (lf 9002803816279254106120) (lf 16040468623) (lf 16040468623)) (lf 1990819) (lf 3326251) (lf 131948912214040)))) (node (node (node (node (lf 1597575) (lf 112161729380382) (lf 1597575) (lf 1597575)) (node (lf 1369155863667154984) (lf 1044949471886901256) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 16443547845) (lf 3309885)) (node (node (lf 13758472331) (lf 92365419773992) (lf 13758472331) (lf 13758472331)) (node (lf 139101174472877) (lf 846774597218435122) (lf 139101174472877) (lf 139101174472877)) (lf 9298240007368015970476) (lf 3195253)) (node (node (lf 10551960982613777399822) (lf 1080963973644025910) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7181279307) (lf 1153029269363392572) (lf 7181279307) (lf 7181279307)) (lf 1675403390463279188) (lf 113262785298510)) (node (node (lf 128104447385737) (lf 6936606350433440595976) (lf 128104447385737) (lf 128104447385737)) (lf 614427) (lf 3227907) (lf 112155286552600))) (node (node (node (lf 11074084997) (lf 918839882200645662) (lf 11074084997) (lf 11074084997)) (node (lf 16308920467) (lf 6936768482219049484300) (lf 16308920467) (lf 16308920467)) (lf 62129453998121) (lf 3293515)) (node (node (lf 3288440841) (lf 105564659580992) (lf 3288440841) (lf 3288440841)) (node (lf 69823216672799) (lf 114361961283646) (lf 69823216672799) (lf 69823216672799)) (lf 140203907735759) (lf 3506559)) (node (node (lf 1315106069256880132) (lf 105559559405632) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 130306155323589) (lf 1153052362060709992) (lf 130306155323589) (lf 130306155323589)) (lf 8523849851) (lf 1144014369366392867)) (node (node (lf 95119232770189) (lf 846764700003172360) (lf 95119232770189) (lf 95119232770189)) (lf 16980353229) (lf 3522833) (lf 113261241024536))) (node (node (node (lf 91268995678343) (lf 1135019264605519902) (lf 91268995678343) (lf 91268995678343)) (node (lf 31339772796967) (lf 792723705108496420) (lf 31339772796967) (lf 31339772796967)) (lf 7315742763) (lf 3375457)) (node (node (lf 1220741) (lf 113261241172046) (lf 1220741) (lf 1220741)) (node (lf 106115557105825) (lf 114360215601188) (lf 106115557105825) (lf 106115557105825)) (lf 1657386792662138928) (lf 131954482479128)) (node (node (lf 12282290311) (lf 1135039055815114824) (lf 12282290311) (lf 12282290311)) (lf 12322920488879339945998) (lf 141304224653501) (lf 139651063988296)) (node (node (lf 8707709976289488486540) (lf 936839991085285384) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 876579) (lf 3227941) (lf 1144019866924613656))) (node (node (node (lf 1006739467) (lf 94569274966056) (lf 1006739467) (lf 1006739467)) (node (lf 4228358195) (lf 855777398426681386) (lf 4228358195) (lf 4228358195)) (lf 13429788191944845590604) (lf 3342697)) (node (node (lf 10805797005) (lf 8855301946572114755638) (lf 10805797005) (lf 10805797005)) (node (lf 125358017388738) (lf 1062946276330897456) (lf 125358017388738) (lf 125358017388738)) (lf 141303419314385) (lf 13086818334)) (node (node (lf 57727649128485) (lf 1144046255204073556) (lf 57727649128485) (lf 57727649128485)) (lf 64327672045589) (lf 140754603163838) (lf 131954482479200)) (node (node (lf 12819193999) (lf 846751500763332616) (lf 12819193999) (lf 12819193999)) (lf 7315726437) (lf 3326257) (lf 139646433230872)))) (node (node (node (node (lf 1089541) (lf 138550008840222) (lf 1089541) (lf 1089541)) (node (lf 12953460905) (lf 140751448113160) (lf 12953460905) (lf 12953460905)) (lf 7449944167) (lf 3506497)) (node (node (lf 13758734477) (lf 1080956277062631464) (lf 13758734477) (lf 13758734477)) (node (lf 2072765) (lf 103364830920760) (lf 2072765) (lf 2072765)) (lf 69826572574799) (lf 3449251)) (node (node (lf 303139) (lf 9372026953419035902006) (lf 303139) (lf 303139)) (node (lf 13758980235) (lf 1153052359107919932) (lf 13758980235) (lf 13758980235)) (lf 16980549875) (lf 13087637600)) (node (node (lf 1044928033423917192) (lf 6936615357632695353352) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 2056413) (lf 3293443) (lf 131948911771672))) (node (node (node (lf 13221601413) (lf 1135012667535654942) (lf 13221601413) (lf 13221601413)) (node (lf 16443220147) (lf 792721504877281294) (lf 16443220147) (lf 16443220147)) (lf 13282128667113555558440) (lf 3359055)) (node (node (lf 149536802701320) (lf 1080969475228827712) (lf 149536802701320) (lf 149536802701320)) (node (lf 17114325175) (lf 129756332032108) (lf 17114325175) (lf 17114325175)) (lf 16040943823) (lf 13086474264)) (node (node (lf 11611185285) (lf 9298239982621621616704) (lf 11611185285) (lf 11611185285)) (lf 130305886822541) (lf 16980599027) (lf 918841539252813888)) (node (node (lf 103915728511141) (lf 1044923083607834632) (lf 103915728511141) (lf 103915728511141)) (lf 778319) (lf 3375385) (lf 138550008840216))) (node (node (node (lf 40133852209157) (lf 131948912214046) (lf 40133852209157) (lf 40133852209157)) (node (lf 34638307680295) (lf 1044925284241702948) (lf 34638307680295) (lf 34638307680295)) (lf 15906726091) (lf 3490145)) (node (node (lf 3691241495) (lf 131952938975316) (lf 3691241495) (lf 3691241495)) (node (lf 1153027620096835744) (lf 140751448342564) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 132507192107217) (lf 139651063988248)) (node (node (lf 26940786663461) (lf 9371873843126332932172) (lf 26940786663461) (lf 26940786663461)) (lf 131405666967695) (lf 9335178535360133824700) (lf 1080976073842098252)) (node (node (lf 12819243179) (lf 765686707202113544) (lf 12819243179) (lf 12819243179)) (lf 1876163) (lf 3162407) (lf 138546787188760))) (node (node (node (lf 2885902347) (lf 1144008874627416104) (lf 2885902347) (lf 2885902347)) (node (lf 8254890027) (lf 801737501433020464) (lf 8254890027) (lf 8254890027)) (lf 139104127639725) (lf 3260781)) (node (node (lf 12684894349) (lf 918834385179476022) (lf 12684894349) (lf 12684894349)) (node (lf 1026932878448541828) (lf 1071971072335527984) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8892402629997261095088) (lf 10939531294)) (node (node (lf 31339370061833) (lf 1144052852273938528) (lf 31339370061833) (lf 31339370061833)) (lf 12544308438262509879316) (lf 141304359002305) (lf 139651063988320)) (node (node (lf 16040583335) (lf 1044909887320424456) (lf 16040583335) (lf 16040583335)) (lf 7852630117) (lf 3178809) (lf 94569274605598))))))
set_option maxRecDepth 524288 in
private def p20580 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21f42c4850281a70b4c50e800513d6049c12289a913fa034c01e81cb02862dcc2078a11142e0de40c0887681a708ec4fa824513520b4c50e81271332009c0da8b7314220b8c2028379039a0bd4069832b143210542308143001e06b2069c999036a2dcc50882d3143a09144d4802706f208ec4fa80c313c2034c03c8245135208ec4fa80c305a62874283812513fa179c2fc81a704620d3422c8257141e286c0ff89d6839b141c315859d0d36145a0dac245135208ec4fa80c305a62874283812513fa00140da81cd027e05044f08a1908ae01e41ff81a70bce17ac2c885990cf217f4118834d04ae283c4eb8307064a0cac5088b8f85ce0bfa183ca1908ea07fc5a042d385a60c1c5c781b7133200144f5824313ea09dc50781f7092d2e4635185f2971f0c1c20c81270286090c01e89f5000a27ac13b8a0f03ee2daa5c4c27b14150c1e123830714152e0e2c885e7034d2de650d8683840626822d1c5a30d0521ce35085de8d2f19e423a466d864a024a308c4dd143d178e2cc85e28b770f642d1866c8b73117422f83a88b4b085c282c5df0d4217c2256c5e1087f1a8c2f44005800a2e0c002814b069b09e414089f50476282a069c5910b72034a0a5c1dd13c100160028a1d05a60d345078005143a09dc0a5434d800a28741238a0b03be0c1e4f0824316f50b4e1238a0a837f17e435085fe8297090c4fa400593ae0d344d481bf13fa049c0a58259141e001450b8195081e2dcc0a18a11007a0de41a384ef143e0b4c11640cf971a16aa002c1bf10e627d44fe8259141e08ec5058121084205bc00285490a96286450f841509e6124c228846113c207ac4d0807b16d217842ca85e9034d00161fc834d1352189428c86950b22177c4fe83f9069a26a40b78421000a10fc31285190d361674315843b04ba096c12c80cf05f60c1c50842fb85ce011420d82fa860f0d344d48625037e27f40b783f91312261c171802f060e0bd41c686490c9616a42d286570c821acc2568a1906520f1446e44ad8d0a1994264842107f204844c48415092a114422d846107b2286c4f0850516d2159c256831506a9033e1a689a9064a126450882e3005e0bd2002c3f910e627d41a689a90cde19c42c885950bbe16ec308867b0d2e146428a837907aa2844173804508360bfc192823b000a11dc50c400594160cfc4cc828d004e27f40b78421024209b406780050291052e1a689a9029618961bc86248297275c0a5862594221266173804508360bf20a5c499032a285c21083f902ba04841a689a9005e1894264843b0cde19c42c885950bbe16ec0a5800501a518961a689a9005e12640ca8a17084206fc0ae812116f20b8c1fc86250cde1a5417a843b0a320c942388549172112661a689a9037e27f45b98a1105c6101401783790932285c210816f171214642a48b8f0bbe1644312866f05ea10ec19284c908e22e461ed8a18971f27f40b78421171704840a34b8982de1084090869516f316442ef814689330d344d481bf16e628441bc840510e627d4093840f0286003c01e899917120d1c5c58b8f13c2152403c8499064a2de21a3c999068e28425c7c1bf16e628441a689a906f2103c43989f5024e050c01e89991712003c20281211716278403c8b79064a12542288519034e1a545c6c6a10bcd2e2e23081ac9713266450884ef068f28641a3832b11a121ce090834d135206fc4fe80c30a0e095c11885f90b221a544398b73142210141bc851690e727f412b81210a0e0d344d480c3046217ec2ca85e102ba065450b8421028d0d360df812700820d3450c84150286065412282410492285c50589f5143a0fe44398549143e13cc249846104f627825c3c5e10d4617ea5c1c1e5141d21ce2838125170627f21a6c34d133203f44de434d869a278402081bf13fa09141208249141627d450e854b024a141c1ff887316e62e0e0ae8187032a275c50b82570a2a1a542c885df0bf2052c455c005046121ce4fa809108da06fc4fe812714220d1c19588730286061c4eb825704d222aa439c1bf13fa103c09e8a1710e605bc0ee89d6869b2dfc1228a0a868f0d341ce834696fb2d6c08741bf96fa284420d81c3143206fc50581c1133206bc4f0813f16fe09ec4fa8243143a0ffc50e854b1352009c03c845717062e1623b80930d0216be32a85ae97070b9c5c0c32505f52dfe1208b7a96fb07044cc81af13c201e40e18a19037e282c200832b16f22dee13d89f496f300ac1718241048626a450e837901260bd45bbc5ad0c531a743144b7580f2024a5b9c127008a106c0a14b718cfa2dbe34e85d688d7100c0168136811b11ac04681ac96db107c21d4b6b9332125e05989a083a307441edc49707b612625b4c123009a05225b3c2ed14212d9635785c696c7012c210814896c30b8c01882f5143a0de44d44b5f853604fc06b825088c7118c263414b8842052a5aec2e7082e0bfa231c46508c60ea25adc0f101e600725acc65916af1aa43234b558d5219625a9c91708e224621c2c38b070a159a5a8c31d0685274e4e989e302de27b25a7c5c70d5e16fa5a6c5671697173c33086b69693115c239448b883e1164253447f88fe122c1f94b4785562d0a5a2c3bd07560f1a5a1c0df02292d0650d8a19099a27aa1e5c3bd07952cfe1d68b3d877a0f12042c08501120ea259dc11f0265) (ReplayFast.packedGroup 6 0x716026811f038a05241e683d10262124c2ca41c5823e177c2f086a10d46174c2f48131079e1652022ca0f0086011200fc131048e04bc2018a1d003e2862021c005139a047c0e381c51432010c4cc45998d1218522cac07b034d16464fe8005139a047c2b0c1b3036228644cc8403005204dc2e986a10bbe142600289cd03ba077c4eb8a0f02c216a2249cb8d0ba511e600289cd143a101c24983db08260c945b08a1088d3195431643f990e6174a1a0c11f026d0cd619a834107510fd650d81ef1341010e22b80791706010a1eac45708ed08de2658236839b01ec0e6434d8baa2e4410b41cd800a273408f81a708b209e40e68a1a860f00b4081c0291352040c4cc401f882200144e6801f006200a450882ff1331091e08f840702610916211845908d108de22984728087174c00289cd0052283c08f804313ae04dc097840302be28644f581c7008b09e450540438ba600144e68029141e010c50b8281008a27d2083c4db089d01162158129000a273408f8137025e0fd420184070812057450c8a1d1422142417383f308fa113a021c5d3000a2734014811f07fa04da004c04316b9001611b810713c2001422c8008800b011411b818b142e001420f800994360d340e64005800a282c11d89f5008a08dc0c58a17020e27840918245048e26a450e850707f20c1c2c885e70cca069c00483d8860f011411b818b142e0fe434a8306800b011411b818b142e27f40ae800513d60b241ea8243143a0fe41a68a0f08f2286c2678217087617d428cc69d0ce511e60ff8236869b041c1a689e087ab041c1ea4237820e275c4f08123008a05744fe823708f227d412b81470bc216542fd8b89020e278409182451352030c11885070ac111a609185df0bce052420ec003034d0f4e1648216846f011409c83d3008a041c4eb89e10246057411b841d141608ec12289f51352166406180030a3110764eb842314360f4408389e1024610740d3834d00f61a0c507441d800a27ac4fe82c9046e01140ae85e70b2217fc1394237824e011400281a1081e275c2118a1b083a0f444fe810713c2048c4f5825704b227d411d8243141628741648469003608dc1f9845b1432152c2f881a70bce1644307828c8be3283c50d81070be22782234c10713fa0f341e889d70846286c12c8a0f13c2048c23485910bce069c2f8c07b0d0511a600289fd008a068420789d704ae27d411d8a0b04862874129860f0cde00144f582c9008a0574093828d0a9608e450c83e708d1171613c8a0e88f3041c4f0823b08f1166608389d713c2048c022815d07a20f4c0d385e90bd616542cc89fd0bc217f412b88ab0289163e2f585e316d114661188b870289125e2c7800a820f01140ae800513d627f408382c9058e282c5078245048e08ec4d48a1d13ea030c2838125092e275c12b82310bf616542f08519028d125e4fe800513d6041c16381f1141d041e24b8a0f020e00144f5887d0242125c50789fd008a057400289eb03f207dc4d0867f0bbe16442f882170bf22d0224bc9fd008a057443d85910bbe125c2d489d6892f171424b869b008a1894022818b142e00144c389ea8c4b05344594497808a062c50b85c505461a6c4fe800513d609544fa823b0486282c50e81f3092e189450c84d10a9622fc475858705b9125e4cc8005092e27aa4c3c1f5099e286a2e2c00513d621f443d85910bbe17144fe804502ba00142308467143613fc0c589d702420964211814690f721ec00289eb10fb021c0458b6a90f717c4022815d000a27ac2fc85c508ce2d0410b45c58d3617122fcc5f90d3704e4022467f8b52013450785190291164e2c9800a8c571a74309451988461462312c0870bf311842e2c127035916a60908259028e0514211804d143607ec4d045a7883e133c21d44698a92124c50f84c909ba13ac50d8b6d142d041e0f889d6811b021c08380fb011a06b423483a885ff0b9c19f82fe8b3b0b8c202837905e915861238a1c8ab703a42d385c4808b01144fe451983f2286a1eacb7b13c10b4e2fe869d0bd506d62ad839f0ac1034e1ea8a1e808b00144f582d3143a034c02089a9008a28441bc81b5142e14c450f41cb8856113a0dac181027e21da069c1cb036a06e44f080d308f3282c50f8279141e0f564de82d502390c1e31285168397072c02282e7060e05045c0800513d6034c50582c905a6287450c854b07fe0a3430986150b32167434c867f08ee0f5428a43478cfe167430a828c839700144f580d314160b4c50e8a190a960c1c0a083ff03962664508832b068e167433f8479099213445a08a1706ef10a422743479422072c4cc8a1905a628741ff800513d6034c50582c90a960d1c4d4824113ea141c34d8514868f0cac01582e30a960ffc1bc828d05ea18a4309430783960b4c50e8b73036a284402089a906f20d1a0e5c0d3141600f40da81b713c2072c5bf89a88397034c505803d036a073c1698a1d1432152c0a083ff036e278422b8123012226244c381cb06f20ddc50882e705fe0c9423b86790b22179c0d3827d04fe020403d839b0c9a16a42d980b8839700144f580d314160b2401e81b5039e072a0e6c1ff141d072e1698a1d01a6282c50c854b07fe146434c85990c260a320dac00513d6034c50582c905a628740938143081e105450b8a1909a206042a5887b10e2)) (q (ReplayFast.packedGroup 6 0x274e31185b68c7f1abc31f49cd8a4615724d4c06100ca1ed2347c6910d1d26862be857693332b8c0c289d281f70a9c06c82cb01f608fa4c4c2b50fff0f043ff42d787820b5a2c4c58904460b724c3c31d07510f1e1de83af0a6e0f1a455c2b515711ffe5a681148aff15fc3ff41c58a76071243fc31d06e121f614582ca90f7045407d82ce90f3132c2a6460b8d52182a43bc37305da0dea324c6af0c920e3216cc39905b11886311862090eb0eec14f810a90e31ad4321c6910c851ffe29e85768f4b018c074464787860adc32343c78ace0fd41e341c5856a0712356c063003d16a643c85a910fe1ffc43b86a78756148223dc44108f619a629f855c88f7111c23d83f28c0b18141ec86890cd11a6e1c480e28d33018c0714559878214ac159856688f711ec2a085588c8f14dc3238b428d070a0c11782668cff126c104461f8c3e198432f83c68ba3188c2e84673874e1572336c65b0b871a7c2e1464796960b620e2c0ef038918ce30d861f0d5e19842e3865f022a0e4c1e345f98aae2cf212fc2ad04be0c1a28ac5150c261a7434c45a98bf221c42c187a510ee21e41d583bd078a195c35785c70ffe03bc06c81150b520a8c2bc462d81b204541e285578aae171a2e7c5450a860fca235c5cf08d60b32315c0df047d0f261d783bd0cae0f22312caa105922a1230ac3bb053e1572307c6610cbd17f65a780e48bf7036411f45f98bf21ffa039c4b90af101c6038800d00e5051e22381468bf31e9406c88790be30f2c32b86af0b8e08fa083c4290816041a2f4c4bd09820fca2f3c0630619177e28e852507e5175e25c85748b8b171c35785c18cae0f2a2d4c0ef0786044c05484c510e9164629c828b0a9d158625784b307e514261e085088aaf1abc32b41c587820712290c53b0a370f0415a80ef0a130f1c32b86af038b171c35681c481a70f0406944798cbe11ae330861e883b14dc5a282d907eb195c19ac6af0d590c1e1e0852b055a159a16cc3c10a560adc2b342d78ace097e35686af0c360b2a069c3af01a61a9c3548659078d091635486a6847f0f0c15380ef022908f632386a90c6507461b9837f039b2d645a241c78c8e1aa42e041c5822a0e2c2b341bb96aa1a9a0a3c44107e615142578574826f1aa435381338a72153a081c51b0a420fca07fc6610b9d03ee2e386af0c35034e29b854e811b00c4099404583560fca00fc0d3141e00b44fa828113c201140f9801f011a2dac4f5408d81a6283c01689f5050227840958277141606ec046404581a6283c01689f50502278400f89eb000a273408f89d704be057c07d89a103f6286c2118045028d03ee00f89eb000a27344eb815f005a27d40698a0f04be047c02680450289007e0698a0f005a27d407d86a30baa0a044f081dd13ae27f400289cd02c2007a07dc5e113fa034c507802d13ea142414089e0808b11ac2ef402d800a273408f89fd005a27ac0b981030ba61a842ef804513ae03ec50780ff13c207dc33f89a081ff03ec507804513ae040c2e986a113fa00144e6802d13d605cc12281c516f103ee02289d70206174c35085e70bbe27f400289cd005a27ac0b9811f04b216a40a3814513c20f4420e4045808a283c08185d30d42179c00289cd023e07c40ff81fd0b222782022c1030ba61a842f38005139a00b44f5811f008a266405989a1040207cc50d89e108b203ea022c02d13d627f41638005139a05cc08f81030ba617542ed86a10d4619542f385f30c5a085c264813713c203fc4d0820114362d0422c8279099e069c5058a17143e00042968557143a074411e8325067e01144d440ff8206174c35085e7137a073407f8a0a826f00b409681f5168204d62308087037a06b2081c9fd000a273401689eb02e6007a022c59d142100b601681df13c2011400289cd03ca07ac0e389d6808b00b44fe8005139a05840f289d6808718ac2eb402d941e27f4081815d005a282c00f85d30d42177c13c8044805b00144e68a0f020600b450b83fd033e057409a85d30d42179c0218a19000a273408f81dd03ce27844d084570b2903ee03c81a68087040c0ae8005139a283c0168a1707fa04d42eb869d0b5a067c02181dd13c203ec4cc802900f2287c27985570cda0f6a07dc10302ba00144e68a0f005a285c1fe81350bb619543168043047e08f450f84f30aae0f6c23c80fb08ba0cd209ac005139a047c183402d82ba27f40c789d704b204d4505802d000a273408f8147028a108c02683f4826b27f400f85d30d42177c13c85a913c1040e50781350206282c16c8136820727f400289cd02c2275c0bd8a170856040c50c84ef0297102c2274135941e052c4f082791416010c4de82d710e20aa450f887f0b0208b2016c5df0d42174c00289cd023e08fc11e8a1d1352101c016813488d71a842e9801e85b326f416c8a1e8297007c2e986a10bbe158209bc9fd00860b0c00289cd10e2058413c814b13ad040e00289cd080627f408f816113ae079c4d081dd13c2115c03d81a70bd61a742eb813708d6040a2b0c50913f90c1e1838134808b14244f04043808627f400289cd023e01142b089e0808b27f400289cd0b8a01144eb45c5941607942e24591943626841e7c4590b29007e00289cd023e007a021c3cf13ae16444f081e500850f3e2c889e113fa00144e6804582c201140f581c79342) (q (ReplayFast.packedGroup 6 0x195c19a8ba70796184e32b8b6501b221fc5d546038c26185c30185af175e09ca5e0c29117452efe2e78574977b2e1c4714bbb81b21a8e29586a297731ee43e086a70f1d2ede0a6819c827b04f40ce4ba984de2ea25dacb8711dd2ece32b8b650cf52ec606f8b450cae21fe5b280ef10fd2df61dc809716f92ebe1098061017a02fc03b8092975b02e4089809101da043a5d5cb8711692ea603083c50cce03644084ba7904215644084ba58152044a579c37915e52e8e10f82dc96ff0aec2e7857696f30ae416e4b6180c2199a317c62f0bb92d46226853293eb104c5c749a181be1a8a4c4c5390c311a6e34d81129187105c17b419f829a067a460c6ab0c1e2cf245fc03f05f122f6054811691770eac1768a1891730bf420983488c670c0431948b786d22d4234bc3d90d2d146e29b851a90eb15f429e8574902714ac4fa47b388960fca38ac31d06cd1c4e321865c8d370e241aa467b856203bc3304641893e12f61ac835707120e5c0894103898212f4081459f88b61252219c053033901f603e88ba883b126c2b2407d917a1ecc1d58b3d0cae2d9403e841d01da204c5a682a3056a171c461441d8f6622dc03188bd07562cf432d85c3083a2dfc071441d80fa04740648874838b00fc5c7407d9176230403e8813117a1ecc1d98ba301b207140e380cd0196032459e865916ae0dec33189d30cb2091432b8b650f6603641d983c5116e0bb445c83b916c219ea0e2c7b301b213241d981c502ba143c28988b7089a14cc2c088bd11862cf41e2841d0cb609cc31a85c30c0e0ad41828653078e14a421d437f860202a42198640838f071c1bf44338c6a0c3a03ec8bd00fa204a182c311061e0de434d407d8f6623041d98b3d0cb2198c4e9865b0b8618d4122865716ca2e8c45f83bd023a03642ad80e30192032c06688b700fa19ec1d083b902122de44d0407d96ca0ecc1b987150e260a245b085110a260de4188830d0a7203bc21983050c321544089807d08aa167a33dc7b301b204740e2815d0e2a1c4c088810b0122262405c8273014a029c33d4ba38f66018c45b4ba1871203a25cfc46d09f92e7601c806a9737112c5c746a381de1a8a5ccc05100d518ce0548632972f190c2e649d78a1e275a5cac5370ac9143611a850c94170e542b242d996ca0cd416c8a0a972700d4035423d862208f41bd46418b961904319446f88de15325c8c65717132d945c3c2b5170703bc5a64b8187120c325bcc0330142004c035464d887619343384b6b80720be25accb5906f52d8e32b8b6502252d1e1fa8b3c94330df45ab8659167927d629b83c093d711c426a49a19172230445f83db08e227024c4c0ed102621fe1588114818f08cc06346af863a0d82354c30106b11a8e29d82b10ffd1a861cb83548c9f0ff459d459f8b3e193a016c02d000a093234fc40d171d071e0e380e28d3b054c135435186a21862269c47109a51a460a681a08d1703a42e1865b07951a2618a83528d0b10c40d1467b892e17fa33bc14d04c9165e03b83050b2d19ae20682f68b2f165c2d6466784de2daa332c50f08da1532319c3bf16f111ee2c2847a8c3f0ef43194595877a187a0a3c581028d07461d581d0811b1024046423787ee08da2b3c1210b2908c60b88b62822f0f0c08b414582420512092c125046105260908148834f048c0d342f185c60bc2179c2e305e50bd617182f48263047c0984355877e0d521bfc37306fd0dee1b9837a87830f042b3411b8786046a089c3c3022504661e181188ad30f042b44565878215922b6c3c10ad90d6e1df835a86b30efc1ac4353877e0d4a1abc3bf06ad04be08f812e8b2f1a742cb46038d3a180a326c6a30c99164e35185928c4f1a8c31345d58d46175231ec6a30cf516d634885b4871b1a7c1c646378d5218da31cc6a90c79186635786388c131abc30445a18c32168232ac6190d15194e30c86768c5f1864317431b8caa0c6a2dec6890b790f6635083d8892f1a8424b46518d421a121ecc66507b1193e33583d88c9b199c1ec439b8ca60e6a325c651073518e6326839a8c6f193c1cd438d8c960e3218dc6370635168631c831a80171684005459b8b36002a2cbc59700151a4e29d80ef1311198606f8115878604522b5c3c10ad516761e18b46805f00bc2ce43cf82460f3a17bc2e705ed0bf617382fc8287049c0a1415b8252056a191c2e906450be617382f8835b04ac0d6465f805a27d211cc12d0471171e29e89a08aff0aec2bf4135825604d22dbc5450a8612cc0a385df0a6507163d988bd0b6e22ec5a286570d5e07142e38812838b160446181c51025188e04880be8b6f22f43d988bf0796198c31185b70cbe198434985a9042608b4030807113d6286443f836e96ff0364409447b8776148c14f847b0a65171e2e381c501de230c5a682a300e52dee11a83f296f3044c1cb835496d7036c1e2c3bd01d219b41e2455b968a156c3314b61851204ca5aac60b0b912d3e207844e969b0f0c06c81149687170c0744b418c360b32571c5410a7e0fca55cc3a1074e157a31ac69f0c6928762c2853d0bad156629d8558943322fc10988b706de019421b80bd09ae028c24d8366942f0244197437d86e60df243dc3c310f5283e180830e86170bb4185459f801619542cf462d878618b2505c3c3056e2d0a4f0c18513a1275e1b980c906fd) (ReplayFast.packedGroup 6 0x2cea1e6c3cd07a211d25aac079034d2bbe22d849085fb103401c82fc8aaf0e2459e855702292b8e1dc809f021d0d4e24f8b470aca0e1c59e871306a52b3601c869e944f289c56c8acd02da273a513ca2702c205e44ec4a2793fe058c57349a98d1e19724cdc413082e06d2476c25111d7031411c48df882a050a46dc22505b9235e13d8aee91a702cc2fc8112919b0d5c464c38f1679231e05a8a46916f0dac281c50306be13f216cc2d9167922ce1d78b3c872b0e541a94111816a292a084c10907420442456c6530bb922a653f8a8304f629ba43fc2ef0cc121e65aa8282902f18bc17847b586be0db2391c4710a721542175c2eb0235151624d82bd0af106b60d681fb0a8a15ea390cb6f0b591c6e24381da8bfb03642fe8b4c8e33048c046404380860a321bec2ed06f91b1611281da8d87289c4cd80b7147d1a8e2d184748c47121445b45bb876e12141a145b78aee16dc2bc4589843e1a42280c08b0039016e2dd805b00150bae5cb835884570bac03e822b0c46140414c86a30b121ef2351c5010d461c6c38c847b11bd1a8e14c86a30b130ae42c446a3875615fc40e88ed0bf22e1a280c44b0a02188e38e88e50e3e11ea280c5010f721e3c3d886230f8114062808819115e2eec4714623968a0b6616c86568a031404311881c8a031404311c5870532148c29981b5089a13b42d48071135200b2280c8ed06230bbc5c3422b80fa0bac11587b90f761ef43c783ab062214843e043118b160eac177867b0f620aec3da8579167a126c25b86570f6e18fc18080a906b108ae03e82eb062208ac280862310391406188850111c22374471865f875e1482280c07d05d60c44115850111ca0a4403e858b04462de2280c5010c47162c309c2230572165a2b0c66313a602f2280c3ab0ac108ae03e85011036206440f8811104220741d5852b0b162ea41e385a9054608ac2cb45018a0203641e1807d06e6184c47288e71162232c474858b0766018c29b852b056e2e1c07785c90b9603fc31b8b570b860e3435b831301d20c042b6826f11ae126c2d48361089a0da429988d30a1e21da2b0c52111d9140647088dd115e238c29582b7078d0c4603e82eb0b060c4415d85790a0212e440e45018b0615e428084b911bd14062c185770a8615e42b085011689158638f88e50e3a15840a385250a65140606c85790cae196c3318b650b86274c07781130152140403180e30192188a280c8cd096e231a188c07d0b060bac188881b10321b943748811102a20741d580db00c6199c59e85a90cb2196c115844d16ae170c148853301c6143c28e852501920dec2b082ed0aea140427e88170c8f0e7c1d3833d021d0c4618888e111ba22bc30bc3af0bf219ea188c07d0b060c44459860384460af42cbc29105b9146e25b8360862301f418880d90b0619ec2e485cb16ca09142e18657168a1c7c38e88e711960ecc29c806301d209bc2d4822b089a14cc287851d0a4a15342b08b9e862323ac472867b076617e2177c55716890bae03e82eb05de1eec46e88cb1036146c03e88b10afe23a406c8063053215242c38b8701de0ad429d85c90b96173430586350b8616d407180e901920334291824f0a6608bc21882830622165c146454f888a2b8a28dc81b01b2112c35188e885df0bac03e851b0afe2ee4175807d0a3615fc177881910fe238a177c07d05d6146c2c3829904a615245a2865b0cc618d44e9854f00c60ae416e821f0b5201c421b8a07141a0c4414682ef0b2f0bb4301454f8cae2d942bf8ba71029146e28d85358f721ec41d58b3d17661e3a28dc61708970af42e342eb85d601f43dd88dd11ce232c031881b0a3622c422588e90a6e03641d98b8701de0ad42e485cb01fe1ffc12286350b861adc1c380e30ad20c34187837910f1112e40d87bb11ce0ae446e83b30e3a1c7c2c185770af214d42a785c90b96173412286350b861a3c225454f81de036408980a9098a235a28dc06300fa146c47480ef0c8d146e06c85830cf6172c2e685c30b6a2eba225c583057615dc2bc826b0a8a126c2168b7f0bbe14cc218844b09ae16a4106806705ba0c14144854e85d701f417587b90f7e1e3c1d58b450cae19745b2868f0cf61ec428d86c50d86160c15d85770af209ac2a2849b085a0a442ef82dd0a66083421884d685d701f445482eb103223241e580d90cae2d9431f863311aa2ef42c182bb17210bae2648b450cb6198c32e863513a61a3c4568597102a018c15c826b04ce053411785a900e210dc109865f0622136405f837106de0bac236809107720c741a54597968a198c4e9865b0b8618d432b8b6507560dcc06c8ba700c6038c06680cb057209ac5da8b65170e18fc06c8b65174e18cc1de84c90e461c8446d80ef0a72044c30c80a3062605341b185a906e20c942cb4ba7970e233a456c583057615e4135829103d20b72454c8a9103222bc5d983ca915301f45a28657066a22a45d3807d1152184e3098b4491532d1433189d30cb6170c32b863f16ca160c4548063115a204406d8baf81c6032415e8623852215dc16e839f074e0834311810e915b0364319867b115a03bc5a682a317212eae15e8b91898a15e2454c8150cf622a228dc51b0f812df60ab801c90ff2e441e5413b849e0944119813b16fa00722cbc063086e084c5d7830f017a165c05f46178796)))) (q (q (ReplayFast.packedGroup 6 0x29c30046138b8204745b28c03198e19ec2c586130f99331e2c58b830546088c2cb4cc5819618062c984970c0216ac661c2730426024c05f4c0381de0cd45b2853b18053306610822a996b037c65a4cbb815232ec59e82a30cae15ec5b2863f097b126c25e4cab815232aa641cc830cc532fe244834a997b045c08c8399070932ee59e86a10cad32e621b84d88cdb19b40714cb785d20b9c1a5456b8a6e15421cac56b070e0e52307c60f11651a462268690872716fc2e18b650cb60e4a658c061196103fe30780ff07272cf41c98b4c8fff036415b852b05b20e441c987fe996b14ac3ff4cb380ce199a02fc05f019a038a658c26f01d1106e06c866313a6196c2e1865716ca106c07446a18c7e2d940548119022e0e243504c5f81b20462628c58b05b9305e60b8b3e898314f462f8103098231421a4c3b9013e12341b78348983f04b460f4c318a720ebc45981bb0aa10dee1d5837a8d17018c345464181521902055c0ab186132be29087ae874b0ee41d280f7069532b65c38914975b02a425e40c781aa031a20dcbad01c508161dc809f091a076c20d834a8117022c1024ba385722e8a464c06301790d562e68b650c86195c4648354995715d42bb849b05461c4e466811707260e5c59e871306ad32a615d85788d370c54054869a994f044c466c5cd16ca190c32b88cc8a370c741b4851a94f709ec53d4ca5856223d2651c0231943100c59d4c9b99362aaa64fc4030261327602c81a099372a4c1648ab4993319542f24c979352135a64ac13f03a5324e0b48bd685870b0c1638a8299232b0c2b88ab6991f1894556415b80aa056a30cc5370c313236158862c99170e94086462d875e18b245cc8b906891a561ec86949913053460d4c8781de1832642c9a111fd320e31082cc990303bc45e4c7f88120d02235c215059d0456235811498fb053415f826a98f70ecc2c84c7988f222ca63bc3b9013e043263ac489013e0d22639c6550bb931c625c8c5e98df131462f4c6d81b2044a635c4bb09f931a61538c67857e2ab2476c29f11d93196107889e98c706dc61a411b96ca037c07782b11312046c1898c24942f07540e9846d142d318630e82ce98bf0afc2bd4c5d857e01ca62dc29b11d9309e10c8c2698b308646274aa1829a088460d438187860c540548aa102260e0462bc6370b91315615f857898a70c545d34c518abe143423f4c4f829a0c82087c39f074e043a626c36709ce0d8a20cc1930831312e0f8819c9893018c4e2464b80e227121c6c38d0c95311e34e806a988b03844e148ed827209421c7c8ed04990cc6093812b03a50cb6196838f0661310e15a82b11235310609c81d2850f03bc29c8286987f084c44e46c582721b12179c03108120bcc23485db1675231e4e288c715252df610d8b7c97eb01440344419883207045fa4c3d836230d261dc0d9174930e60e483da87bb0f741f38490986f086c16d49898786262261ac087014130ce25d8364986302b400e4c2f89fa12ec1b544338866068a616cb8711f930ae09f81da985311f41f94433886601aa063c0f1018d2df615c82da8413082c5be8208984f04e45db4c2581460d9a611c29b00f92d661768b591679308610d82dc983f049c1254bad81b203240708bac983b0e441e04c178cae2d945c1469381b21a4a5cbc8bf182e0be2598c28b01f52c9610785a895430c540548113172e0d5243dc0ef054e21ea528cb3114a20de4592444995422a7c13c8a728887110c22485ce983712e415f820a9833026c14d8c1781ae0422079c0f3012a0432190c1390335023e0798321011d3056096812904d11c8e153872298230144602c03300d92e9e1b983b10c6d262607789888de308442d446ed8dda1bc400e437d87620df2391c2a5055220ca0d6c3b50e45022e04581ac91b70a3c46d45a182f62e9a18dc2e506350c1e17285a085270a4c608411f8a6e0c1a046c11f011928661d58a18872b127c1ca85688a1314dc15785088c1b0a0c306860b01fe1ac460244d9967a197434784d886a714ec1a94c1385161c8a312c62505860b145404c118b0e303e29181b485bf162c16f4c0d87760432605c09102112cb638f875d0772027c1a54b2b96562bec2668b2c9813064c0a14c0784362de2602c0ef18070ad41e0838b022922f615a88bc8b770da417382e90b7530060ca8bf685df0bbc08a4bff8e7e0bb43a147638ec61d5c176877497fb16042ba47b3888a1eca2e2c3f50ab112d62e2811887230e441cc862c85ff00fc20982fe896312d425883f28463035400e4121824208c25fdc8ad08752fe61d6852091bf00f446f4bf7881e2fd601e814297e7103c0cb803702852f9e0c88be697e30c5429b835297df2fbc49082b110dd2fbe15a82b310612fb6029806897d7014c028820696fb06a45be4841856221025f4c3cf09260d02169c2d302492f9e2158be580a6056a5f1c457034d2f862298474934314ac4d04bdf87f22f2a5eec15103392f6e40182b511292f6615382a9101d2f5e0258bc697ab09645c54bd380f6069a5e8c459034d2f3e2678bcd883e10f25e5c04d178d2f260268148978f108c0a44bc589020fca5e1c04d084205225decb8717730eb42fc4bb58ca617925d9c051015d2ebe014812e9753124c0d34ba782ee05f44f14b9f80462cea5c8c40316fe2dc423a4b7f8052) (ReplayFast.packedGroup 6 0x3641e5865716ca2e9426b88d8969b2d3440f4b9381de21fa5bbc58118b9179e17685e6969b1a9c4704b4198062d021fcc3f917ad0e5619a863f093e0e5208cc49f06ae02a408c43f987f22e7a1bfc06306fd188e094812703390ede1db86229697278c4ea815f1395156e012855a964f17ec33d87b0838f03240e34a7581b632c211ec3b104791a7e19c869e943703844dd491f8ca2129a12bc2571715072e0c781ca8a83108453a4495806e30221edc03913e902161ed849507761504042491d94360c2459343578ba21ae42e686430152127c1ab49178d62172429d8385047d18be317808c80bb298c52b81631361016e02e805a922314ec2b445778aee2d12485c28b18f20b3245fc53f0a19226606e8124905f0bb451988bf1575040e081887488cb1194417454f8a460a7c0da86151132153c29947c98a4614f42be861488cb2444232891707561f2448e85230c2a14f4290891e88cb1f2448e84650afa247a232c90b122d0c8e232832291ef170c63048ab81de0a9c31647c9922e24441d988ab11ee2cf432b8b650f9217ec41748ab922e22ac48f882f12171f245c38b650cae2d14488490381de18b2455c2bd1156247c2c18579098a242a455c82f0f9222ac48b830712050d8e1b883629157245c41788ab0cbe2472481cbf9120522ae41785871155242e417890b01521f2406c8579122e126c0778ca696730ee4645834a95cb04b409482648ab70fec2ad4683884611643414a7790e62e345b483d10acd29d60a48bb50875297e20584908117053464484b9011529662918b50822b0a9c08a4a0b805227be22b80790126273606781a692db28ac05889b08d572ddc04942eb825204ac10340e784de0184073427596222b740b08ae8847b0bb411e41bf860202a4175412584ea06fc092468988062dfa2b2c63f066a1a241c385648c1f183c35541bb83762cfa34ac53b01de0ad43064359890e16141ac45178d2a145a2d5c0ef054e16aa4acc1390f6606724a7c19100d9192e1d785950c95233615f85c68aef15dc32b48bd84da097a44cc525081614ca312cc8f0c4a0b0c54f458f8b1e159a43ec45717a521c63c18aad04ee0a0453a47b7881a07123c1c27704f629da3c0cbdf16751ce60dc8bf28e6f2a4c52380b314691b3e009800f00d11a862668be0824b141c092469d8bca17bc341c1490006069a325c26d0aad191e031864a8c670c941768b971375045607781148c27058c0ba8ae48c0f28341848b168c0717540464601899e134459c45e986562e421ccc49f0aed0e5e1cb83988b830ee418e836918e916de1fd812105e2189c2f0438987120c3a2d8c16717a916ae32b85978c121a0a2bbc63f066a0d5a2b6c2af0a6e15a45a58b4c892f12dc29e8bfc8733295c52c818114bd0e5e1cb817702e62a9a1cbca8b02f62a021acc29d181d0d5e1ac8357070e282a1adc4970b81046608c811707120e2c1cb839906b621c42b6457580420fdc195855b86120bc22abc2a510f9150e07782a7022d12f615784bc8a1314f42be84c50ae91366056871485430ee424782a10abd135e2c18baa897b0cd45b28cbc892f18fc5b28bac86930c1c24b800b023a1b443678583057a0b942bb85790746150c2f483490f6d125e005811d0b0617040548b650c7e1a8415184bd0af1106e35085c0860f0474005844b001604742c18bab060d0f5e1d7850886ab16042db4321876a304a183c30716ca195c005811d0b060c8459e8b45075e25b2190c0a90a8a2332183c11d0016160c5c182a30b2e0b0410d822a85cb160c301421f80e2007a09dc2b501de02a445e855706a9017e087861480170474160858900160f2c32b8b650cf61f3415c805f0ffa161c14c8cc080bf002c08e86130b121fec3f083cb0cae2d9433d87cd0fe20eac1b9865d0d1e196c31a863f0dbe03bc1608989062608ac10d805f027632bc109843709ae0c3c24d83890c66044c61287ea82770a5415c821b05ba1a746278b930275017e02c8065189e1eba005c11d0b120ee406c83cb0cae196c3318b650b86274c33d8b830546002c2c3829900be038c06482dd041a02fc048810f1399017e0318061185a2e8c44c400b823a184c2c4800b01de03641e5865716ca044c05380a50cf6198c4e9865b0b860b04192821f01d2038c172895b0f121e1c4bc805f19890b9608e86130b12002c160822b052a0f2c1d780d90cb6170c07180c901d203bc32b8b65022602940548b83054619ec33189d305820c94190849706e603344c482e508360f5c18385b10c0e330a24bc295075e253c3ba821b05ba04ec0388c3f113a279421b89ed09b214b42a589ee8277307c34e813b0ab50c861e5865716ca32b439b87390835087e33d811d058201640318061185a226410f814d064208aa005c0ef01b216241e5865716ca044c05380a50cf6198c4e9865b0b8618d432c824505820c944bb89590f021e0c1d580630d16017c07180c90196125c00585ab0bfe0a44139815d00e2007c30089810b0e0a4c29186470c29180606c805f00c60dcc0778b6502260294054853913120c1c22a854d060a024c0c080be8b13300c2e0441d842610dc05e830f014610722adc2b9043e2edc2c4869d006e01aa20ec387083a0d9a20dc0d90cc6274c32d85c307720c942ad80e30836032c0668600827714b409d4601814a)) (q (ReplayFast.packedGroup 6 0x1bee2658be08de72a244de80b714651bb61fe817d167512b603c816309591b462078195089d1b2e210858e850321c454b41bb962a2c241408aec835b06ec0d646c181de323235dc1e315d9165615482cb8b2a0b2a354c4cd08a60cac23a4691851614e41548c868ccf05ac5e1460d88462e2a12bc16704ad0f3623486810cea0f3421e45cd89c61ed22ddc5e10baa193a012c309004916de01985ab80a6253a2cec3cd087515fe2118bcb1932129a2a2c4bd0cad12b622c84ac8a0b116403c84ad97ae12b40d344c780c62852021c0430681009601285b6862300c418843d588060f52260c0a90e2512161d68b5886a310241a8444b838230021f2c1cf11bd0bae2dd801884130bac104429d853a13021a8c03105e90c565498aab02ce29b2188c409102e02320b8cad902e22b2a02ec05d062a0c44529431582d2059c5a5431182e62992177c2ef062226640c0817f13b10c4617789d515c2060c57342ef85de0c440b4816b13fd0c4617789e302e22bd2177c16702de05b44f642e188460af610b850517150ac60c0817b139109561148c50837f0eb45f8413b856221fa076c36f1585037e1b788b881170b84360406f857e0884045401b87720b9c174809f197d0066037801901da006c06f8749075e04ec59e865716ca31f4392867b0de504ee3648311167a198c4e9870b00c2199c3928b770e8e084c05e80a90de5006e00c8011002e01ac00d86cb037e00642c182bd1781006e008801700d600642c183ed00360bbc17282bd18fa04ec1b7823900c61c9c5918b1304aa2c32177c011002e01ac09d82e180c6018438641bf8d82019409d40ed803201bc18880ed0e8904ee17286d081db160c2a287010daa036407780a90226173432186a90ea1037e00c806f0622171c43a82a30936037c3a286d50afe1cc438080db01de06fc3a840df803201bc188857d0a7a112c65586f28033006409d82e10622037c2ce83cb0cae300c38386f90dd202be247829280330c442ce80df075e148417086f902760c442ce80df075e14841f683e90a92151c29d831107721afc59e865b0c6a195c00b8019015e0b9c00882e900d61bdc0318a0f05de162c4e28a1f075203b41a884df07490bbe37b831105ce0fa41f284c70e0a0dbc24f891c8277037c03783110b3a1d0c1d5813a85c3037c18883ad00de0b842ce813b82761bca170c0df062216741d6831506a60b8409d870485c30c9418880df0b3a004400b858b05c22d44034836b05de1b043658065143d0bbe1d6813b143e018c37b42e18622037c1d6859d0a76143c24280ef05c20bba242c3ad0dfa2d6437b43018db6018c3aa40df862201bc2ce87450daa037c3b7877b05261c0429d8c8106020d5c3ae84850eed037e2d5831101be16721fdcaad0f062a6206fc6d500de1d1418880110032005c0578701015232042e886b907f601ac06f87508b570ecc3b7459d8dbe1dfc3ba8b450cae2d9438484a381de30ea250c0ed0c590fee15a858b0a421ca43bb43d7857a30821c0cb470ab10d461df898b13460d44511430181de0ec417042ef862a03bc1df86d30dbe2e9c2e48c8085c303641c040df80c6268a037c0df00de1b5207dc2a90e51037e03786bf01de037c29c828b075e0f5c36f8b3d0cae03ec5b2859d0d8d03ee15f85aa81bf01bc35f80ef054e1b6c2c486d30dbe0bbc2e380df057e1b1a037c06f06220fec25182a9051614e407d869104e20b84077860d0c5a08bc388814d04d10b8634882710a720a2c07d82a905c21aec38086e111660f1c32b865b0cc60e2c2948527066a18d42e186210ad21ca416686f709421c141068301029a113464e469185520a2c59882cb18f21c02251c709054e03bc316877e87f71cd4154853b0df60c4417080110036006400b86bb0dfa1c045a286570cb60cd431a85c30ad20f042ac8729070a128c25085270dda1c1437b830100b2019c37082210d210c061808a0f01d20c341fd82710c991cd637d806f0e111bee188806f054e17ec5b285d10cae1ae437d87290efe2d143ba47298a76127c2b446fb8bf62d9432b83cb0ef61ddc1ac871e80df0c441df82e705d21bec29c828b00de0a9c2fd80ef0b9218b4122876f06e60ecc31b8551062a11b4596406f8df61c0407d82e7075e22cc32c82450b221bf432d85c30022005c37b8c7d0dc201bc138806713f60de407540fb8022006c00c801701f61bb4325870081f70a2c15380ef01f618b413687308df71bec39482a50f921c1c3bd8b930ee51ca63e487348df7233438380d9047e2d9432b8773168a1dea368c36f003d0d0e17382e907720d0a255c2ed14290c463b384ab06221daa255c7670df61b44255874101de0a9c31687c90ed11c5e1558b928d8b0a3c36244ab89561da43e4876b0ece0c463b286fb06221b42255c6fb0ece03bc2558729056218b436844ab8ece197c3b584ab05220aec16e821b0e2d12ae2c1876b0cbe1d9a254c453080611cc5b88b9e845b053411643d189520f44255437f81b20dfa5cbc48318512d5632a85ee969b06bc24a4af788ae2d5247bc3b9021923be0598a4a91cf084c1378af691c302cc4c948d9935e26cc13d89b68acb127c2b24577893e15da45fc0df042a21ea40fc8f701d1147e28f88be8f7f239c46c807d0f7e207c2fd8b650cae2d1447048d9969a23bc40f80ef0f7e) (q (ReplayFast.packedGroup 6 0x6145884137963a112c58d81c1007a30f40508aed0106115c52585a9030e1b2c574403b8072001c5068af9007605fc588403b807604dc58c428f884210f4329869c826f2be45068111116e0dc201dcb1d16322be401d8a0c81a3031c00e403b822200f4093808306e20dac2e680a109920d3c58f845300762ba40c580550e8207f4063828f003a111c385403b992632643764007941a00e448b8b19000e30bc1b84007826e00e456e8af902ea2c746518b190ba619445c68873131e26443db8b17000e0c4417983ad064e2d1432b837106d61324271834f163e324c2548ae908722bb45e8807f0c320f42003c0390f6e2c5c56e802315f205d458e8ca3163217742d185d90b7a174c5c68403123e2bb40ea845710fa292c04180a106e200ec26484e3149e11d458f82ed17a2001c03180d0923f2be40ba8ca30ba621cc1b884e3163e324c5748439816a10e248bcb1d15ba283458c891f1946245c2e984b3007e194458d8c3d15da2c641b8836b099213a41a7848b163d247e56e8a0d02f22c4248bcb171632100c506808d0bba194c1b884c909f213a458d8b1f06122f3224ac4150386125237fcb1f0dfe2bb247fcba9011923165f48a4a902f29dc2e9808c85e300ac17845e981620c0e0f38a4a807317a401c8b6b162d00e62f4803915f228e440b8302917f090c5844817806e02cc355cb9914950c0e48b84c9060628e401c8af915ba102435485dd0ca62c6427684df16362c7c0bb8b6c8d532b74204802b06810c0e51c85e900722c6448b830315f20dac4778503806e0144281819700d90c0e48b8a39007217a402c813703b62c741958af9118a132458c840106d602cc1e5834f1496196c1af85030c6a2c7c21884530d520c3c33c8303123d19d62148197169d17a601c8af9129e28e221cc1f3149500e648b867500710bc635582f08073245c2648439163a2c6427c84e916362c7c229881715ba17a458b803916ba2d440384817832601c22f4ca390bd21eae0bd8b108ebb07bc52544399472245c21c8b1d0ceb13d458c443989922c6427c84e9163e10e42bac34f06d510e62298b1b083e283421c8b1705f62b743ae8ca3123e174a21cc41f07ee0c242ba84690cea10e23bec07900ee1df20e2c41303891df640b8a4a8dff07ec52546458482293a2bfca0d014202d4220c0831495109e58f8ae908a615fa0a4c3fd0881013e213804f0291181645f893d042622422a7c0610ef904de09b88fe85cb09b459842d58f9e01943d4422380c2181209bc2e5122e1bfc1118b7915f2310c16a87ab16a2143c09b8c031342191448088fb0e52243a09bc9690fee153c4bf8b83076a04da37fc7010dfe214c43482230f3a2c4416e82b9105a156413786b1101209145a8847b0a1e219c1da813285cb0b9448b47ab80e228340bf87ab0efb018c44b454f8efa1dfc3fb891b04de153c451495d83d22ba24a7c0b7141925164a282b5054e25024a2c83d055221b2496c0ef18ad24760f48274922f0dc458c48ff823a2ad245cc1f71629033e0678bd08d6b018c31a85c31171190e01984328c8305a456742d5953e2c4416a8b0e856f0adc65a435786ae127c5d286410716190c35a8b949113018c030888891732e0434c42df84520b7a3adc21d0eb50c7e4f280b11491003e007831e914b01640308c5911490c7e18f88b88df70a9c48546ed8846129a34fc3f70df512de01186ec896700fc34f44af896612bc25b801907e5021604a808491c30ad448b46c38d8625b405a88e09133226414148798d0211d23b5c21510f112c6174876a83ff01844da413d8c4612c40ff813c91bf177c5a848d18b0a2962460c06104e203a245fc21518c921de43b824c90f30abc5a0437d86fa212243bc9d70495214610c8c40902f078457645c58b8a2d12206c40d089d14360aa819c891b12345e24447962a0b1c588444197f604c20a3c5810a66110422381470b9e14323f1c1510b9d1ed65dc867a8f072b1c0e48a348eeb134455e47738b8629d21ebc58307ad1c9e117872686a70c4c1a947658eca2cf214cc21b05311dbe05b8a808533161c15c829905b9027604e8c2a8ed70d9c00c4769813a3252147c28f04a91d9e24081ab03ad1d6e24484fc8eb3032434c45178672076a260c4c1125a145c42844c190a213044b382b501de25843ad87590fc62e1c06c862d0b9625942e1858705320eec3b380e30192148c149854f04a215741f2810e8ecf018c4a24137826e1722260c851098224b42c1876711a111e61e5847908d51d9e147821b05ba0f5c15c8c8512cd1d9610a8c828a2f13044b3858912c1130626088ff0a2e23344b2451792c20a9c077862d0fc513063f182ab0a2e258c4b084c10c96259228bc7e304da22fa260c875092e126c260895c81a714dc1d780d311660f1c32b86590a4e14a419a82450ad215ac1ff84530a2d0b5e107827100c20b3416b861d07162d0a317c16513a90d4631783508ebb283456e817d16351d060c5842b02b50d86174836100311cd6621882d056621a2394c3b110ed12c625d801909610efe1df8c528e4f14ec07782b510f22e1a302c063100915862b083ca87f71814139428187f621c4140827914e11c4e389817902fe2b4a389caf502ea2b6234bc3ff0d2d0c861d788c106411c3659f80d916c50b2e15382ca861b18d42e18ba10619) (ReplayFast.packedGroup 6 0xe458f8003000e0c940e481b314722bb43be803b88b2273403f4039963e2c742298003000e0c940278b1b083e132c34f8679171a194401c8099141a033c574803b15da0f3c5e884a7149601d41a78bb28077064c0d7803b0b51033e0ee8aed079e0c0a04cc039163e001c192869f0d0216bc33e86290cf221cc2ad8b170132048457440998006001c192818703ba2dcc57681c1147201e4010809280732c7c00383250d3e19e45c6887300062b7401c8aed079e292c0f38ae902ca1a0a03fc02916e900e600383250d3e19f45b78add096e283433c887300722ba40b28bcb011a292c58b80511739013e58e8b1f0006001c192804f0896103c51c807f141a2d34576807917a217b42d7809300560bf458b407f8006112c51c8007064a008404c819503ba06bc57485a900db05b4588404f963a2c7c0018007064a2b740278a0d00da28e4014807f013327bc576407f95ba001c0018b1f163a013c506806d147200a419281dd03c2292c03b80930b5a2dbc13a868880db0664229806d15da16dc57484231822292c13a858e80db06640d885a903ba09d2027cadd08062c7c001806d15da013c011840303ce2312036c4030072013e574816307f100e60ee80039632013c0018099006e001c19e8a39066e2c5c0158af9064a01fc58f80391636033c5768079012616b42f1806d15d2199c35540cf80fe2c7c0278007067a28e40c58af880ff013c0018007067a28e419b8b1700562be4192807f15da06e411981f711dd01fe03c80cf0125000e0278007067a28e419b8b17000616b45b786a88007000c58f804f000e0cf451c8337162e00ac57c83250166024c525807900fd000e0278007067a2b7451c8337162e00ac57c83250d52174c2ed88730b5e02cc0498a4b000601e457681f315d2057c5e3407f83f62bb2027cb1d026e2c6c1fb8af909a2013c04c8007064a01fc51c8177163e01b4574816b08420444576818b83f623ba0bbcb1d000e0264027813715f22c6c268832508a6107c34f86790b4621cc5c686510bee01b4574816b0cce1a0c30684a5042e292c57682ad117101fe58e8b1b064a01fc1fb8af909a20c940368ae902d610840888aed036e07e4119407f963a2c6c57c8b1f00da2ba40b5841f07ee134403f869e80db00dc029818900d904de57c8137147202640278197006e2fd447741378132013c0e28bf28223115c351869c80ff19f428c843a809f2c6458e8af915ba001c192804f1472076c03f8ae902222c6c26881771722114c22b8b1f03ea2bb203fc02915f2100c003832502be32842e985dd171a168c57b807e8223026456e8af9032204dc2d4407f81661a8437f404f963a2be456e84030132001c1928339162e00c40278b1b09a205dc65085dd0b46194c2ce404f95ba00c458e8af90806263c4c884310b6e2ba40af8ca10622174c2ee8873171a168c3508b1f02222bb45f1804f000601fc588411180b2263c4c881fb149601345e4804f028a109418786310c9209840fc8b14813302645068af91632001c19e819a8133283457c819b16322c740888a0d15f2001c1928339162e100404c8b1b09a2060c30383cd0ab5026657c8b1d01322c7c093840f09c610a40c5423395f2111c16e807c83170ccc19c833b016a2ad4525835f00320e941d485cf08c501fe22b84010ba6176c2ee8873171a11a42d1814517c60bd423b825d04b601fc04083b30a720e3204cc339162e100401e8127064a1a8433c867d10e62e343148c930ab62ba458d842b0316103c5fb844f013206dc1b48aed003221f452580550e8207f400e8233037504465068af9000e04440cd82f3867a2c62088ca0d15f204440cdc0b714710446003832515f22c7456e8403141a008c0ba8ca10bba168c3508b1f038a044456e8af9141a05d42d482010335071604f8006814301b4029808595d200ee0b78b108073138c33a40078072001c0e2803b010a2b740c983e4810b2c6401d81c9038a00cc05080831496022461e8aed09ea0bcc21383d118720db458d899b06ce2c5c0f4803115d210842dd8b688077071401d81cf17e62c6c1f2818915d2105457c803318c602845768083010a292c26486670bca195458c8bf31636105421c8b1f037b15d4245403b838a2c6456e8af9006606f461a803a837b06f401dcaed00762c7c26f8370807700ec58d84cf02ee0dac1ed834f162e122c639871887a3072427a80850141071658c81c509ea0dc20e2c3d1038910e626f859e87a300f40e7857f15f1071658c803b16362b741fe8a0d15f205d41b884df163e071458b8607179e180c338403b89da0dc2003c039000e00cc01d83d10326070436780a087a30f4456e8b19084f0bcc3d58b1a87a32c7458c8033187a2bb422b82f3163600cc61e8aed06e213a458f841f07a230440368a4b00a6163c57443d1806630f4576818d044e2ba4050858f08810bce27c8370807700e40038b1d15f200ec1798b1902ba00cc6318aed07a22c6c0c08b1087a3115c602837106d6304402984c909c60d3c5258ae9163e21f45aa86ec85e72c6458e837106d60d3c2818a4b18d613240cb8c0509c6014c213403b95f22b7401d813782e62c4201dc00700722c6458e8add00660dc41b5834f18d6132456684e3162e2c7c04684530ba6194437685ab15d1001e01c8a0d000e00ec2258b1b026e))))) (q (q (q (ReplayFast.packedGroup 6 0xcee15a8213110d0c7e46b8b0a861b15643b986b282bf057c18686130c810c465128a1506f226aa0afc30d13a2057c4ed430d93e2184c56a430b866e145a181c7a316c220ca17ec2a30c590bd64db89c30a962702179c0d907890b9606c866d16790b7626989a9116501160ed81d702820112144c21305110196032841c85a70454119866503a90b4601b82b3806a08ca14fc12d024e059214dc0ab03250a46289846e813b045404e4289967a10dc64b427589962bfa133c06104261582130c3a10ce5097611a826684b7143c0b4c0c9046500e60b4803884a304541c7402d822a00b2127c11510a1093608a8768849704546284239822a093a119c11504a1082608a824c832b0454125413d844204f20c9c4b10411059608a8876828f0c944174115853e0452090c30d0cb504560908115028e064c11c4115822a14dc0c9828902ca0a6c119825a822b05940c9829b04b604540ca8b2484b70a6c3dd41cb8a1e08ea06ec2a701de14e41d78b4510fe04cc32b86590a222d943048245047e150c14282830aa20374169887c83270a6c1488193028e0a2403e81cb0f8222ac41041cb8a720ebc26482a90a421e3c37186e7039622cc2ca83c70c1e034c32b865b04e20e1c29385290ad6144c19a86350ad2205422986970c9a0c2a0cac1930442065211dc58b16a106560a6844d176e08ec1344193828e06540c98239853623a20c9c19504720654148819305121dac611423985362392119c8bd116106560908233032a0a6c1d78521103908ce0ca829105360ebc144807d05521d920cac14705360a4403e87c111c62d1432b8b650bf620820a3c121028e0594119829b0f760a6c0ca41158512045440d419596ee0652119c14702ca0a6c472829b0a7208e4378823305120afc0c982a701de0b342cb861a84730a6c10a8c7d046722c414482a5059a186c5b2867b0325065640d82e51161051e0b2829b0466051c3df406d8b020654226806c828f0a6c144814704721ee438b8b770f6108e614d8289028e1e3a036c5d70a4a01cc2b9806c828f0ebc3258b3d0266195c2878b650bf61b943748147102108ce14d87bf02ca0a6c11c82890f1e08cc3de4239875e0a243258b3d0cae198c5b286210bf608e41688271102231f42d44239875e2cf432b8b650bf6192c40e881118fa1bc2119c3af05961bec07782a70a720f241088b650c1208fc315812585060374092813283ff083c44c41cb8f7e04ce1d78132838b30540a3419b80ce10dc18241338c1e04ca0cac58116a1064e14d881a831f0dcc1d98636831b06040b38a6a8317230c335853280db1f8c03641378e4604da088c3b30221061e29d8284811f06a4047417791e609bc44541658522308a05bca85146202dc4dc4143936a1dbc5164137826e210447c4137856a0acc411412384e207fa090c29b0f7d045606c811482230ed42604107875a32ca07bcc1f0bbd028608e8108809f013c05040d180c626da067c36f0e2a0dc2061c2490a65028618f8a368133142c11c40858c86068a03ac03717d901b62178bbe809f013c4cb80b3133d013e05a80b71451012e5c6868280731694649402f82ae0342012c8ad179d0086080800781ee0ea2001c02f000e02640038325000600840178039092a2834270804b163607a40128ae8809710a436840398042000c48e8add005e00840018007064a00e4506806d15da0bcc51c802900fe16b45b78b3b07fa2c6c0cc810680732c6456e802f000e0c9419b833d162e28e4204806d15da01fc3908b9e805f00bc506804f006e012c0ae803901422c6a025c00300422c7401c804b163500be01c8b1b000e000c0108b1d005e28e403a80b1149501d600181ef0041013e01c8b1b0042000c56e804f02ca2572027c0070006008458e8039163600bc0278a38805f00bc0f48084805f01d456e8325018628340f48ae9084207040c98b73162e106459081e915d2078c5768c1103da292c5b485e10c4e00bc32281ba818707a45748b19064a0ce4012c025162d01d60f48ae902ca012e0f48ae90842078c57684570b1e1d7201cc0210006139421486d1000e000c010803915d2012c51c8b1d064a2b740368a0b15d901b600181e30041013e19286890bb616bc03f86ba809710a42728b1d08962b740f18aed08ae012c0ae81ef1496159c2f5804f081a2c5a027c03100e9012e2258add03c62bb421484e503de292c53b85d3194602345068b170332103201cc02103d2000a010c003000e0c9401c804f092a28340108b1b00962ba401280ce8097000c01c804f092a28340c383e50bd228e2010c0030072013c24a8a0d082a070c58f8007064a112c0ca8a3902862dcc3be802100822c5c527811115da04dc574804b018617840368bd68187048c17186270b2600bc06188bf164104460278003089628e40f08a4b016228340cc8070809f2b7401c8007064a048458d83fd02222bb40278ae902ca0bcc51c816380fe1c845bf404f8072058c506804f000606343d585a882c7001c19284b70bb616bc234807f0ab62c5c19f8a3882432b7402780390006001c088812104ea04de01c840b000613bc0e5412195da2c7c2d48199031e283457484ad17ae28e42f0833f0baa023458b4111800600e456e8007064a04d451c877d0052024c2d68075019f2c5c04cc337163101d65b78c7e809f) (ReplayFast.packedGroup 6 0x153c10f40a7818e027c3b38ae512fa1dfc4aa8063014e0c7410280cb114601c406283a1086e0ddc4f640cb95ca053433b823512b103164aa877f12fa228c03883a1086e27b4296844f08562d7c055820a814f2554031896f06de0dfc00f8431184e01c2027c00b00360a54027853704360ae457282550daa1fcc07782b518060d5c31d868d0d4a1fa406387ed0766029c3f284710a9a143c5af80ab03260d8c24d831306ba27ac19780b31499029e06380ef0daa2b9405380a30156045c06b813f049a17240ca81a50c160b62053c31d040a027c3b387ed0766031c36a8ae5017a11b42a6850f16be064c02dc4c304ba0fca027c00b052a0f5c3fb400b8b12031402d801b052a0b041fc80ef04360ae45be8255001625ac1e5870d0cb2028c5ab8979009e04e412d895a809f26041e5866313a625ac1d687890f0e229c0308213014e02fc2cc8091051a01c402740c580b603142b1838c818b016c14a83d70ff9016e1d7852100b50306017826a80b7006c15c8ae50436092c1d780c1167a195c5b2865907f2016c06c83c30a7203bc2518113014603143c2897712e2063c1898367097e130c2ef80cb0192229417240cb846608e40a08b7a818b0ebc59e865716ca036408980a30cba1a3c32c82450c72031c06284710a9a143c5af8193093627ac16e821311a602d4218832d05ca309c1bc889c818b0ebc59e865716ca036408980a30cb20f0c260895f031e0c4c1b140c187f2006c06383af052a086c15c8b7d04962b9400588b30cae196429082450dbe1f9c3fd87f108e20dcc29c80ef0a9a26241df850f06261fac5af80ab06c5016e14a80c102a2016a053c06104ce0b9405380a5019a032c2cd40c1801631da05ec09d03ae064c0fa826a80b70a541838c3680af05a434c401b81ce006c1fc891910621624490401b81ce0a5407a87c700b6162c12a801b120223ec0318057121e062c03884aa80b7039c07a87c707f2246c29b872b0e5e1cc4416872d08ca04ec48083b516a61cd408c86931706300c48483830a52149c2e885b30d4a0f6c35c854d06260c6418b89110a1e126c5af8367014602ac48780c1018a0a4402d8139017a084c441413b905a0364395872f12360b0439a81190d262e0c6018909070e14a429385d10c6216cc2df831d0d72244424e88fb00c60c3c3d28065086a0fea07ac0e7052a0ebc09d8537027a22cc32b86590cb60cd45ab863501ea162c12a82a3078e15a41c3849b0a422094031830f086214cc3ad850f104e1ca441540f5827a22cc32c82450cae0cd429b821b075e0b0423285890dde1bac415829101ea209c238854d0a22059415183c70ad214a424e83d90ba617fc0e58801048e09cc09c837115ad072e1098cb9104905964598659048a0ebc29b8465104e11c42a6850f105619743478165019222ec41241659056119411982fb044a0dc452840f5916619641228537075e196c41582910dd61bbc33189d30c6a195c19a82c101ea0a8c1e383950ad20e2c2948527105212741ec831d0bfe209403282730d1503d610d8295077222cc32c82450a6e0ebc32d882b05221974347866313a6170c31a8b5705b6072c236854d0a1e08940b28233018a026407a898707520d4c414422588da04e40dc880104ce084c051867f09a9072e04f832510560a5436281db1002099c1098061017e01dc0e58ae30192074450c819b05e1072e24c83a482a30a8c250413d8b121e4209dc0e707f20a5441987cd0276095416f82a30016305c483413b81b2086c1d783bd052a11941e586570cb219745b282450d1e14e40778b830946044c151890d01460b6c005890708e215342878915174e0c4c1b3849b13d60cec05a813902d20b92073c13b07f2039c4bf852b10ce1a4c3fa40e7844a04ec1fc829501ce09540e5805717760c3440440578b1608a411d844d0272147409e8623033a13f40fe815108fa12c446f401b852a0b7c12a8229013e122400d83310d8a02740ed81d703ee01c424c81a903e20e9457180570461072e43489730cf60c0c2e485cb12d22d5c2e18a7512aa228c0e5872881cf089409d83f904360a1c29b82d302222eec432885d10a611c439a88130d621acc5ab82450b8615342878b5f01ce202409c823301920df2073c26f11ce084c07389f515e50b4e1438537044a036c09d809f177621741d985590d621acc12285c3061a202409c86c508da1534287823301921a6442440e781b6039a143c21b044a04ec1fc829510d225cc1d983030e6a14e41e885c90b96182c5ab82450b8629d4451813902ca08bc14381a503aa0f7447582d286070ecc434809f0e6a0f442e485cb0c162d5c2e18a75114604e41278165034a0b661178286844b04ec3ce83f9027626843fb413b844a04ec1fc886f0b8a2182112c225075e0e02112c13b07f21e8c06d83f90a721e8c43183af052a0c0c40783cb044a04e432c865b16ae09142e182d910b2096c42742d98272027c0ed846d0a9a143c11980c90d32213a09dc3f902760b643ff8bb112f10b66360813b87f20f341d783f905b204ea12dc72904b622ea1fcc29507ad0f361e687ca87b70f0c4968b8287a321a433d891a818b08cc0628208879b1ff44d087a08743084c4be438f82de298a1a7c3ad0756130209dc0ef0fe204ec1a7438d8fea1e842c487fc869f1f1c3c885890f99)) (q (ReplayFast.packedGroup 6 0xeac59e80630cb618d42e1808b013e045405080c903a2038c182819b01b610c438587250272067a045c00b0e7a004400b806b05ce0dc45ff8a108027004400b806b05ce004c3b8875300c6022c1b88b670ebd022e00987530ee21ddc1d5806300be002c04f81150142032417287048027002c08e82150022005c035805f05ce004c3a68063136226ec4de837102460c9404f80a706a2070c4d640138022005c03580130a1e14bc62489c515561d4407081d080270854008801700d6017c08a808b1526312455a801305161d52045c05f015e045406482150022005c03582e70a62048c04589b11376270c1ba80bd0c6600b41b8809f014e264c0e181b3135a26bc5d7872100fd02f63a882e50ded022e008801700d6048c0458139043210ca057c011002e01ac1738123015e269462d808a815f02bc1bc8a1b154502be6228aa8814f0ee465b409d822a0272005c00b00bd02760eb805e8103027c02f407d80320da425d836080df076402fc11500be020429a822b00be01bc3e487bf05820a2c3c7811d18d101be02f80a70f81017e11580a700de208406c823f16ca195c02f406f813a02040378903017901be04e807d00be198c31080af164a0854037881c80bf02045a2805e815f02bc166409d854e0a8c160807d014e208408e809d103a08542e387bf05162a0c116826a813b029c4108b7700fb027403e80cb054a027406280cb00fa09b404080e70c961efc50e84791039039e13680db01020e4c30f80e9059e02d425a40cb813a01f404080cb0f7e22cc32b8b650bf62042065c7c9018b027405388b5014e01f413680db01021a2c46740a7814e017a060c5490516163455a40a7813a01f4154808107562cf432b83350a760e1433189d30cb6170c06080cb0f1e031440e8115042a20540538698818b039c06080c50f1d039e08a84c9013a01f4154808107562cf432b83350a760f0429485690ab2196412280c101960574468844d0f7e0a2c63d8ab30a2610ec337867110e61754306813114ce296c0c48499136e2abc1848814819b045460640cb813a0472062c081013a01f41d58521167a1b9437482a90cc618842d482710b2a0b3c14586f10f7e11ec40e40c18d4e020205fc115021102be14580bc8103206c04e807d010202bc05ec7c90f7d02be3dd80af0bf617243058115054e03bc04082c10a720a2c1418285034a047415f8870815f1eec458826d015e2cc43df40af810222c415587bb04da2874472846b0c362d94593408191d20b0408e80ef0a760adc458809d00fa1eec60185bf0b66036408a871d0e3e02043df847b11ca232c34c8215014f018c0648c0b017d02063dd805f013a01f41d98373051604542a4807d0ac62ad454f858d04e216a42268ab304e216a41578537044205345418a6701de238434a83db0842095c2b6860b0bc2061c21f808117a10276160822a811f0ebc14582ca80d3018c09083ca80bf237440c805f0b12238a02fc05f00fa160c03488af1952126c1ad84d711a901a63e487bf0d821ee202fc05f115e1f2430b87be80bf0a9c46687bf12061ee2027c20d009e2caa02dcafb04ea2bf2027c4cf165d011e54081831369006e1ce8c8a802706d413081c91819002e00585230b0e0a6430a853f052e0a4c1dd8013039e017c4758359015e1524160837103162c3458c8b291666141c14684050a29004e33482508017006c14a804f0036002c009870704360ae40538047101a032c0d5824e808f006c00580130e0e219c3d0886b10c20eac02d886f0572086c29d8b450cae0a5413380a3008e1c1c053886b10ae03342b28065011e216a02dc2bb0b0632a446d849b109a0a2440640138026006c14a804f85720952009c00b00360a5402780130e02219402d821b0572029c06680650352093c40486cf00c2084c4f289e704f2277202dc01b0016004c380804f052a086c15c80468027013c00d800b052a0ebc1fc821b05722df459e865700b6004c1ef83ed07d20ba400c87050922151c01083630d8a028c13386e08027031c57280a7019a019400981a9049e075c0e9806902822bbc0c9829b01460db404e880b00c2001204ec267101e0e64403406595ca030202dc04f00360a5415c821b0016016c382804680b7002c02783f9075e006c14a8b3d0cc6274c32d86350cae0cd415c821b008e0ba400880190e1214ec37b80e700ca1b82023c09f0ece032c0388223003e0dbc18e8205008d013e005879d0036002c1d783f9009e0ae4572879f0f461afc3cb88b30a6e06fc23886590f3209142a6850f018e2d7c04e404f80360a5404f879f0f461afc29b821b05721d9c45986570cb6198c32e83350c6a274c34780c701961e6c3c68213009e1e6418e80650f29013e2bb849f0146135423680bc8017006c14a800b009e0ae41eb825512fe1fd44bd895300c6300c3498631070e0c3c2188437184e2282027c00b00360a5402782b9180e095402d8371018a316461380e70a5a0b42073cc4718b10276055809d0181033609f8b5f03a6076c29281ab0921029e572809b012a030204ec095011d016e14a801b0572095460383d70436013c005809f0ece029c066831d040a011c00b80110ea201ac15a806318b2279c38882130eed011e57280cb00e2016c063809f15ca0a6c06b813f013a011c19b86ae819b00641b780cb018b) (q (ReplayFast.packedGroup 6 0x75e08a81d6856b045417a42b1822a2ae20ddc11503750a0608a8280855f045446c41d1822a0742150c11516710a7608a863282cb04540b2410f822a043a14dc1150c490a6608a82c2852f04542244141822a050214ac11514110a4e08a8aae80df0454037407d822a01f2148c115145d0a3e08a8a66851b04545414289822a26da143c115153d0a1608a8a42850704545784275822a27da139cbd917b509be08a8ab0847304540a0833d00f903ce079857a825f008c02585d3025d068e019806a82f70454559411b822a046a0b8c17b02e1060e0c1826e82fb062c0d14171944e05c431789ca82e305f40b84083940227ec1958994803b00cc041801c8413082459b8b35099a2c0a0fac33303e908263008b050996134458340cb819608d410441a18f52200c44a88910ffe22020a7c4f706dd03160a781a0812f031404b820a83432fac0d0417b944e05ec11c426f93fe16844e5402b805610041958b8484cf078c2bd42618016251212bc36d1585049e093812b00f909560c48be4812f025c47b424f81560d9a0e5c059039502f628f80bc849b16042bc424b81560d920b7c16f0a81091e27c84fb0a6508ee038821b003d08e60b78185138d08c6233845b00f908b614581d881a30454068401d80a200720b6c16d0a0908ae0c083d28453025400e4109830a0ac207ec0fd046501060b08780807b010401e8108844f13e4276816481a30eec29e857d01a21572112c0d9055e207a111c4450a1908860188c7e840b04a4102421f82d60a3a07bc11501ed00be094802e843b0504279806e8437222416a42199512291405a89bc8417035c06a801c802f035406b8016840b020c02a801c83ff148c11941f586ba0c8a0edc17313d901ce2c0807283071c4c0c1817d15a1060e0c18712821b2a2451980b31489016e08a810c809f016c02784d1165507360e6837a83a7074c3cf41d9822a2ad20e9c0c10016074c3fc87d50fde2d1432c82450cae18245b280ef054e0a2c5c9823f0a721bec04781ff18f5074e0e987c90ff5074e3cf8c030cae1fbc5a280c080cb04540e94003822a000a02fc06500bd075e185805e822f045c02f41d58f06017a0e9cc7700bd040e081805e83a3285c02f40ff81fe017a0e7c2a100bd03d607a805e8397316402f41938326017a0e4cc1900bd071638d805e83872d7c02f40bd817a017a0e0c48100bd06fe0e7805e8373070c02f413f827e017a0dbc1b700bd06d60e0805e8367072402f409b8136017a0d8c1b900bd06be0d7805e835706cc02f41a98362017a0cfc1ab00bd066e0d4805e812b025402f41398272017a0cac47d00bd062e113805e830f087402f41698912017a0b2c1db00bd0546241805e8283074c02f413d891e017a022c04500bd04ee08a8aac8183002c060897d0f921fcc4bd813b127a2cc4432413b827624f415388648277045449e826d08ca0a2c060897d023a319a060c93d0ac6045409d897b023a030209dc93d10ca1fcc2fd85230b96170c06c805f027609c444f88ed0eb2254209dc93d10ca0abc3f9852300be03bc06c887b0bfa03244768604821704540854123801620f2090cc5b00bd046e1dd855e809721cc025406582720652008c01100c90116008804481570044055411980220712036c01100d903de00880f6805f0044017411780221232081c011172d03fe008895881eb004414e40f38022110a073c0110f650386008835481a3004408140cb8022177a062c01116b502f6008847e815f00441f9401d80220072050c0a102f605f450340a193c22b6a04fc48700bd022e198805e80fb075402f401981e6017a00bc01102561402009c21900bd0046045801900161d143a88011002e01ac009811d05160454068401380260064053877a8033004c005807d0e7a022c0318011002e01ac00c82e7023a26ec4de836917fd01f605e800b0022005c035808b013e01f408e80ae80fb022c05080bd1166027c33189d30026002c00c82e9189a028c008801700d60b9c08e86f700c601f435680b913761be4278832b138102f6050800b018a0ebc009808b00320ba43ab874b00c622cc32b866316ca274c05e8c4d0146232438482f3058e317a05ec00b018a1d5c0458011002e01ac05e40c581420ebc0088017002601ac045800b07da0fc41ef8581095e12c42bc80a30546047459e865716ca317c057cc490ded02860508013015e004400b806b0116006417380c5092e16143b184c70ead03160088017002601ac045800b0f161d542c080bd823a3122057c01905ce0edc28d878a8143004400b801300d6006417380a1076e0da418083610c220d0a050c0130142029c3b040a181421bf40458011002e01ac00582e7015e018c176811d137502be0098755014f0d6402f40a18116004c005809f0e920bac5de873e813f0abc07f83910d6e15a424d84b1014615141e5408b8026006436a86bf01161b6c24b82eb069e148436f408b8d7e002c364801900261b5404586df00be17043668b3f0cae12f425d80a30961022e00c801300161b541d786bf023a0fb41f883df0b0212bc4c68c5507961b1c08d86568027004c005808b0db61b5c36482150d7e1bec36a408b8026017c04f86cd091e022a04fc0130da61afc1d886d50a421f2436f408b813e029a009c011002e01ac02f800b00261d1c3a287430e7a) (ReplayFast.packedGroup 6 0x59204fc339171d02660a680130272025c07f82230195025e0cf800681170a2c3fa401d94ae26b405a8a3a80032a245608abd14f2000452e4007828208c40038beb0345001e0a08007020a01f407c85b8800f0504003807d02020f841f583e70206045c00e8371158614bc128400780fa117c22e8141000e050404d83eb07c20f9c03e81170206117c118810b01e2093c045836d003e2a245608a7914ba05d400085311579022e04d824f04ad00760a082310336026c04583eb0282025c063801c812f050403e845d08be00840a0809b012e08c40638205003e29e45448ac114ba29a40ba812e812f01f40ca807d02820cf41188097040e0264056836c81330fac0d040978282026c0cd802e811700bc10340898306042438981db139d01ce55f8ac1099a2a2202ec13f005d015604481f4807b14642d3402d87ee087a005c0710015003627881328017050c00680bf01ae035400586c30116006c1dc81f7015602740b480de801b00b405f80d701aa002c36181f7013a0b6c06782c9001900b600586c3136228ac0fb81fd040629bc531816d151d005e0fb8140802b15ec099400b817e035c06a800b0116005404b82da80170a6c05f800b001b0504124803d043600b2005c0bf05361b0c00b8055001a090402e807304d6002a01ec09d028213c427680c2802b003414d86c300aa09ac3618055002a00f405f82410132027c099815f0015027e36182d50af5003614d800d0d86015400a808b04ca02dc09b80ab01c20dbc11d403d817e03341d380f1038a00f412481cf0236027c16e41c5819a03c40e282d903920b7603882db81161b0c055836d0de50b66040813d02c90b5e1458c3085ab07ec0f781408343031c008400b8016068211dc00b0475086e005821a82ef002c0bb4137801604da139c00b04e50b4e0058ca485a3002c44842cf8016222a163c00b106d0b0e00588f2857f002c49742b5801624ca155c00b12690aa6005888c854f002c47a424d801624da125c00b127d08fe005893a845f002c498422d8016200a114c00b111d089600588928423002c3e841ff80161f4a0e5c00b0f85053e00587d68267002c2c641258016250a08ec00b107504660058838822b002c41f40ed80161e4a06ec00b127103460058940819f0764278826e811f0ad427889bc80bf10d40b1400f801e033c047805f143a213202fc0cf0f2a003c04780d10516017c3258133104a143c08c400f801e212c067c00f01a2033c15380dd12ae017c48181d281bb1f2404740cf811e287406780d100be03ec3ef40cf81a20a9c02f828b120603743ed408f80be033c08e808f01a1003e068800f054a0494076805f0f9221341d78114801f003c412812580be03440928215029e03445d886fb1299053e06881250556106c161850901d90496092800f0f89049606880fb00bd03b6076805e823b033c42740ed819e1f8406780d1042a003c47e826d0796198c31082a5059d003e067800f109e034402f800f019e023e07d87e0801f0b2c04780d101da003c02f8321108601941d38c6e811f03b412980d100be1bec15380ef051614e4047821112060f245b28609024a08fa076c00b029e0474284857d01d9053e3ef80d100be213407dc0d90be1033e02f80cf168a162442340cf81a2053c26480fb05860aa41658657066a300c48885590dea126c41281c9018e02ac067824a81f703ec1fa83ca829f053c4a586a71095053e053805f0396053c42641cb81a20a2c00581cb0ac6163400141cb830e017c0e581ff00be1a9c42680d100be0aa448541cb80be072c0ffc94d075e148442341cb83960b2c0ff80d1089a0a6c15c8139189608720ffc1cb089a021609c808483970344107805f0756148440241ad8516000a0bec27100c208920a7c6a712990346005883500be03442c4892a81a3002c0688929106a03bc0a784b90016017c12682fd0f9d053e005805f01a224a41d7883501de22cc32b8b650c7e19ec478814f058632ec34d83a712460d24032414f98de0e9c63e800b023a08ec032837081a3002c39d80d081db1324076413b889a04e40be405f8e9e017c4aa813b01a2254a09dc00b1092249c14582a700be25543ee811d166204ec13682bf11f503d61dd80f480bf1f742b188490016249c4aa80d9029e300c2df88c1112e04e402f81ff045e1a444a9414f92aa1f742fd89a111f603642e585c30192038c0e5854e8023026c114400f9092053c42583af058e20944238b45051619640d68245108616441dc80810a1e070c1b78765001e0a8c008414f80160474116884f030e002c29b8795023a0a2c15481d905ae09bc0e48805029e0b3609c8432845b160411642c78dea21241d788b30cae0cd408f884f058e01b43ca8b6110090b1e165836f058d0b2e005811c858f0a2c13742c3908a1f644a4800b124a17ec5b28657168a251a160c0d90bf22e92019c033006e05920cdc095033500061fe85a70cde19c45c685d517a20004327419b8336050215dc8830576221c2c488008417136410542bb85761f2444242bb9106002c4408801054e240c3d3411585161d9202dc39f074e016a04bc115012d0ae608a8c9a824f04540934231822a08c2113c115044d00f608a803c843b045410e41c5822a071200cc11500310ade08a88a881170454045401b822a006a022c1150089)))) (q (q (ReplayFast.packedGroup 6 0x29a2000c037007200fc53c826f041a01f40a0802d010200c409982791922000404b8a5e806300dc52e802315761024018826f0a92010a01fc0370072061c00e807d007e2b0c26e8000807f00dc01c818700fa13ac5614023806e00e4011803f00fa0cfc0a0403f8046020401f85ed0b5e008c192803714ba00e453c807f146500fe011803914f209bc01f833f146601e40d3845904f20114560403f809a2afa011c041007200dc52e8acd137a008c01f807d157e100c1a085d3171a013601c8a7904de2f8c03d8279148a07ac55b403f80822b344de8039006e297453c803f036628cc0588a4503ce29a425681ef158100fe0208039006e2a240a08025007e2e6a020c039006e010403e82ff0281010655e818700ca003c01b8a5d07fa10dc0208047807e020417c4041807200dc52e8a7900de28cc20982f7064a058a01bc041036a00da022c1ed156d00de01c826f017e090401b4041951204e40124039807201040238065030e2a2408686f3004a07ec0224041807228cc52e8029009a07840d581e303ba291455f8ac114d2100c0208aa4809b00e452e8a33003a2a24086801705aa07cc55b8baf158229a42e9842310e616c45524047807206bc0d88a890de62afc01281970ee901160d88197009d00e60228a89026a06dc012801d007204ac0fd81f303ee2b04039804f14d22adc211806500ba0af40798253026d01160f080398352291400e8a89043200940db813514ba2afc64f85d30baa21cc2f9803914d201345e5814515822a9412c81f9156d00e61378191154a2af43ba822a804b00740058081004a0244022802d84de0b245524025805a0094023803900bb01f400e826f14ba2afc162828b08062adc64f85dd0b4611cc22981f9158100e600e82d1005a002c04082cf167e198c4e9804700ca009403e809100ba291405c81fb158207cc01c8a6880bb028c11680a918660aa2023c02d004a01f400e821500e607ec0fc8a45156e08b40548273098a0aa2012c01d00160204016809108da04d40128065042a0b441678b3f075a297453c86590c7207441968317063223fa012c01d001600b417f8a5d15862aec27584dd011a102455e8025158100b600583e5157e0074005802d012209bc55282c9010201161678147045100b60168abd0a622b0a016c02d001606dc53c402d80160f94218804f005a29a40058095040210b410c805d04a900b622b802c806f29e413d8a9a803b001c02385310629001e0238007003a00dc2d5401d803a01140f981fd052e05fc14489af04f226e2022c0470432007404384f7118d00760238007081e10ac0ae8045003a28fc361821907ca06dc2598a8d14de2a1c22b807b08022f8c2f785a300ea11cc264844e80eb0a34023854b152614b4548401d808e10ac0ae81f3003a056a022c28d000e011c215815d17ce00740db873903e20114542823500e900761468a6f056e09e41318a84800f001c0ae804714ae2a040bc89b1151210ac2db80e0800f011c215801d00fa102c094815d01ca03d410c8007015e2f9c07c8235016903e6539817314a903d6023801d00fa102c0ae842b025207f40ad800704ba02ba072c047003a01f427680878426019200ec15d0016021c02381f3013600740178be6803b00740ba8173136901d613b80e4808f03d40238a8b1502061403a89b081eb03d40c68aa702d6299207aca8b071e2a0203ac39702ba01d2023c39702ba03d40c08047006e05ac5f68a6481eb0e5c553817f02ce26fc03a8a6a809f013c07f40b5850207f415b80b502b203d413d8287050a03e40bf82af0b6e03ea07cc287030205ea05ac28103fa03e405a828504f628f205ac0f9056e040405a82ae82032f9c0808a7b02f504060c08a7304f60a1a07fc4ff00c903ee059829081f30a0415b81fd148202d44d98be7153a060454a40f5948229fc05a800b01e22f944d940f18252055c0d040e583e603940298c05001503965208a7f016a26ca070c165044e052a06fcc1500d9037609d806481af12ec03240d1943a0192067c18700c9032e218823d001d0306107817c817b04e411180c7089a06740a980110282059423080cb020502de0c5806480cf09b406d8061041e207a032c06500ce092c06080bd016e119436081d2816f02dc03380cf0556131405e80ef0182019412583af18de0e8c0e980d9167a195c5b28c250225033e05e80ef01820194033824b075e0b040e9406780ce02f2066c1df04cd00b6268802c8117022c0ff40cb87de032a061c1871835027e01f809e808b049c02240bd8182048c032886b017a119432581d2817b074c00780630246019443580b705160b2c1448c7d00e102de0328133016e02f403281ad10d502f60608065017a25d432f8976817b030405b8b450cae2d942fd81d2816f0344060806504960ebc290812280cb1f2403280b70186195c05e40c381a22e240e940bd816e03045a280dc816f0194033c1d301f60302032c7c903a6217c09180c1168a195c19a886d0186244432b833509360194232855910ea21b2032c49b018619645ab80650cb6170c32b833510ea148c436853b070a03a407280c90242202c033800e80cb030438182711016148c05b813910be003c05e825b05622154165806481871c0c13082a501ea119205bc3e307c2039c0aa842e815b0c6c43c40ab8272) (q (ReplayFast.packedGroup 6 0xbc13487271011015600b80b70c46015203ac01b05960a1c13880750eda026444d407580360b2c0ec8035050e09c400080270052007c149812700aa0a64171870f01a62272039c051138901be14a80290a96284a036c0b701090196067801c807300341d783ad045d006e006801b007207fc076814f17f2084201cc2cb007200040138065001a0a4c3f2800f05da1fb2032c045011500e6165801b0796195c01c80cf003a2d942c486dd0f5e19ec04c87cc80730b2c067801d0796195c19a804500361e8c35e87a10f1a047c04c87908037034416580350036022c0ec401b801a00d4021801b01da08443da81ca803700d406780d1059600740ec828b0db2012c3d6400d8072020400682cb0772006c1a2400d81020032004c00900c9017e06f806480bb13241b84055817a0192028c08f00c9013e1238064809b089c032404b80da0192023c10300c9011605380648087317403240419542019201fcc7100c900de0618064806b1604032403189ee0192014c4f100c900662738064802f1134032401589d60192006c00f059600541dc8027007e0dbc18e834b027a02fc01a806b00a20d9c00b84c50019005e00a80bf006a01ac0288737002a00fc1b7831d077201c40ae80270696019419281b9035606645628a6114fa017c51a40158772009c01f836f063a0d2c23682cb002a005c01486c2802f00fc00a83b90596006405f836f06be005c01b820a802b0b2c1dc805b004e00fc1b7831d069604f40208031002a005e0f5800b0272005a020c03f0772009c1b7831d069604f400682cb00b60104262801480830ee4013803f06de0c741a5813d001a15c438a403f804e05a416582a0807b04e4038403b852605ec143828f080205ba01cc02700570b2c000402983aa27140588a46804f009c014802b0932011c17b815102c900ae0c380268053009c24c818703ad009e24c836f06e2020419b81d700de07840f1871480430b2c0054009804200a40da8995037228040d789df08ae002450282750a9601e401589fb07fe132413d8b4913e61a0412085af134e009c049832505f500a6010818704ea002450289cb080e008403280391402152c01d8a0308a6132c4ff803d13be06a44ca8029068217742d18477064a19ac041403d80ca00e4500803b140627f426589ff0012281413a89cb004208344c18985034a01bc04884b313f608842e9804b171a0ca419383cf017609fc13e85b5073500ee010805d04ea00840f1803e807309d40048a051396101c01081ab0366277c4ca80290682174c5c6803b008200e201dc0210356277c4e58009140a101c0d9899500520d042e98b8d00f200840f781a708b2280a004c0090076277c01081a9008a043c4fe8a0709f60334099401f89f60192004c03b13be00840d48995035e272c014803d0bb616bc00f8009064a010a00fc03d0bb616bc01d89df004206bc4e581a9132a00a400f80830087024c03b81e1133900f601d89df004206bc4e581a9132a00a400f8a0108060d0201dc01f034a00ec037803d082e027c4fe403d803e28044fd89fd00760084021803d09f6281a01ec9ff1396008403284cb140607a40f789d502e2205c4ce403b807a09d200fc0210372008400f81ab13bd007e01089cb0366265403c804d13fe007c0e0845b14062f44249866b009d007e01084ef139606cc4ca8079034a1044022801f0922280c192803a809b272c01081b3132a00a4208804507fa0d0401089cb0366265403c81a50ba6176c5c685af00fe0c94503821d092211440d34045808a280402189ff009a277c50380550996280c010804104e901760f689f880ab008402a8064809b28045038021009a015627d89fc809b010c4ff802100ca132c0f18a02808714b45034021804214c4503403d8486010a010c9fd13fe278c010803d00e6019426781bf1406281c4ca80b30062267201ec02113fe00f417789e3041e2804268806504ea281c2738a03009a0d1c11b404d940209d42a58a0504ea090c4f9827b04ee01344ef403d93fe0084500805513c613440328a0709ce280c1fb84d1042e00f42fa40559402278c13a82c513f201544ca809d016607dc4ce405589a2019450384e714060fdc13a81b70102277c02a86870379015631e828b169100864ff89e3139602240108a0109a2019450384e71406107c0a4402193c601740398065099e280c5038055136a00842b78553026501764f1805d00ca01ce2788a0680bb2654059899d099e0b54501404f844227ea026c1f113f1007e13a89df003e01060f68040809709d42ed85dd0b5e168c03f8995036628042a583d4808709ec4f9404184f227e200fc9fd09c60dc404089e3132a007c04e81fb0095007e4fe8043133a07ec00f823904060102025c0b3133901162aa8a068087278c0598994803f136c4fe835f003d01064fc8275036200fe13c89de807326744ef83cf1405007e1b6801e806f04b409581bb006e09e413b8aea806f04b4095831f037500c6273835f06dd004e0098139012e048428e80f701ce2f72016c2d30cc20a9a011c20909fa0192000cac3154a008c2e98b8d0002007401c803714ba29e40b08a6903d22b040f383cf1489008e01b8a5d0046088455d4001807229e4137827900022a2455b802d03da2b02016c03714ba008c55d8039011a174c53c804b03ca) (ReplayFast.packedGroup 5 0xb44030824d057e0b2c00780710539001609c80b7002e070c2194001800a0004022800f000e006c031800300722cf432d85c30c6a08cc06480e300220e2405b8684800b0034022800f000e006c0318003007200141e2806901b6002c1614005801a006c001804500722cf432d800f000e04e424c80110192000403180050b8618d432c8b5702ee013c0098107044a08a4176831100de1ca2009c00d0006006c0bb806305760a9c1768729060a06044f44011801a006c03185c300061ad407180eb01b605dc005c2ed054d00060388139002600440008071001603f403880b702ca00540ce40138006004403880b702ba2c0401e8b3315be101c1a68130802301c405b800b002200f4026819c802300341b580d7013601ac00880710032065c0094019801e006c038800b008a018c0018039167a196c2e18635003210c41c480568033000c01c8b3d0cc6274c04880b9014602dc0118135040d004603880b7001600640188029006601ac008819d002701c405b81b70189004603880b7005202aa005c05303120acc0354007801a00440a6815d000e033c12982cb001600041b580d700260074018802900660b3200ec003152629b41708ac88027006c007806300e50046003801b001e018c03882cb001601443234007819e006c00780630006011401c8b3d0cc6274c021803f002200dc02082cb000e089403880508023028c05c80910596016a005c0450006049400d8039167a195c5b28b870229000e022800d00360b2c008834f167a195c5b280030016033c00e85fb1019002e02a800d002600441a78b3d0cb618d432b83350016000c489800d120a248400d8bef106230741c385e7001d004e006801b00220d3c59e865b0b86002c00180130e6620c402580d911820aea009c05f0026006a008c00b0006006c48c801100be004e01a800f0596191a008c003001624644bf801b00aa228406088668017000c0058013002225fa009c779019e0b2c025801d1141004600d800300161de4156806700222282005c01b01b609b4345800e8007002c00d864b00260a2c01a80028027002c009801b01b609b414585390aae097c30e88a30b8603a402c80dc8027006c06d826d00c2083c152881e8017002c00980210575009616581c880430b2c0324013802e02dc3118011802203540094011802e02dc09c80dd0c46067402980210a3a00440b28bdd008d00860e1806a80170a2c006811100ea008402a88b30cb22d5c14f80cf018e0b5c16581d9051a002c012801101e2009c01880490075008600d802104e2083c067828280430154067802105960ae2010c01b006a228c010809b012a))) (q (ReplayFast.packedGroup 3 0x42878005000e0ebc4598659048a15341de81cd031e100422a83270159001e00280010a1e000c0038045047e0026242800e800f00340018045045d0016001824d001a001c000800500b2000c15f850f019601b40384007800609340068003057e0ec400280590002143c00d82cb023a02fc06c81c6800b0034001824d057e0004287801b0a4a037416880610196001c0048b8f0009002600d8061144204fc0504007804a003400180dd05a2006c030800100120afc1268525171e003c00d80610002143c176823d1422060400f89e8800b003400182bf003603741688061142a0bb40074001801a006c0008003000a) (q (ReplayFast.packedGroup 1 0x143c0018007023200241634007800a006c00388b30cae2d941658003120603bc2518539054631b40e480a3014a002c01682b5018e035c06781928017) (ReplayFast.packedGroup 0 0x2b001a017400680050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20580 : (runProg 6 (evenMask 217) (s20580,get4 s20580 0) p20580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h40 h64 h78 h79 h87 h90 h92 h108 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u111 := (R u108 (R u107 Z2227 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u124 (R u108 (R u107 Z2271 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2274 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2276 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2278 107) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s20580 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5196 u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1193 87),(R Z6844 u92 92),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u49 Z2528 49),Z3582⟩,⟨⟨(R u1 Z213 1),Z5353,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u29 Z1477 29),(R (R Z7333 u16 16) u92 92),(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2770,Z3816⟩,⟨⟨(R u78 Z712 78),(R Z5682 u112 112),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u43 Z1789 43),(R (R Z7677 u40 40) u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2891,(R (R Z4236 u79 79) u112 112)⟩,⟨⟨Z1007,Z5871,Z1007,Z1007⟩,(R u43 Z2216 43),(R u124 Z3295 124),Z4717⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5221 u22 22) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1234 87),(R Z6877 u64 64),(R u87 Z1234 87),(R u87 Z1234 87)⟩,(R u49 Z2579 49),Z3619⟩,⟨⟨(R Z296 u72 72),(R Z5410 u112 112),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u78 Z1565 78),(R (R Z7354 u16 16) u92 92),(R u78 Z1565 78),(R u78 Z1565 78)⟩,Z2801,Z3866⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5707,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1931 109),(R Z7796 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u124 Z2983 124),(R Z4365 u22 22)⟩,⟨⟨(R Z1040 u92 92),(R Z6742 u40 40),(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u109 Z2317 109),Z3327,(R (R Z4935 u76 76) u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5276 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1341 90),(R Z7057 u16 16),(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u124 Z2659 124),Z3683⟩,⟨⟨Z406,(R Z5471 u22 22),Z406,Z406⟩,⟨Z1625,(R (R Z7385 u16 16) u40 40),Z1625,Z1625⟩,(R u87 Z2831 87),(R Z4060 u76 76)⟩,⟨⟨(R u90 Z927 90),Z5785,(R u90 Z927 90),(R u90 Z927 90)⟩,Z1989,(R u109 Z3139 109),Z4564⟩,⟨⟨Z1133,(R Z6775 u16 16),Z1133,Z1133⟩,(R u45 (R u43 Z2394 43) 45),Z3433,(R (R Z4965 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z5301 u79 79) u106 106),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1377,(R (R Z7306 u16 16) u64 64),Z1377,Z1377⟩,(R u113 Z2714 113),Z3763⟩,⟨⟨Z579,(R (R Z5497 u22 22) u106 106),Z579,Z579⟩,⟨Z1678,(R Z7502 u92 92),Z1678,Z1678⟩,Z2870,(R Z4192 u79 79)⟩,⟨⟨Z991,(R (R Z5823 u106 106) u112 112),Z991,Z991⟩,(R (R Z2043 u99 99) u111 111),Z3210,Z4644⟩,⟨⟨(R u87 Z1177 87),(R Z6812 u40 40),(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u113 Z2511 113),Z3500,(R (R Z5028 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5203 u79 79) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z1198 87),Z6849,(R u87 Z1198 87),(R u87 Z1198 87)⟩,(R u49 Z2532 49),Z3589⟩,⟨⟨(R u65 Z227 65),(R Z5373 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1519,(R (R Z7337 u16 16) u40 40),Z1519,Z1519⟩,Z2776,Z3823⟩,⟨⟨(R u78 Z718 78),(R Z5688 u112 112),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1853,(R Z7704 u64 64),Z1853,Z1853⟩,(R u113 Z2928 113),(R Z4252 u79 79)⟩,⟨⟨Z1018,(R Z6007 u40 40),Z1018,Z1018⟩,(R u43 Z2223 43),Z3305,Z4731⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5251 u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1242,Z6892,Z1242,Z1242⟩,(R u113 Z2602 113),Z3635⟩,⟨⟨(R u8 Z309 8),(R (R Z5445 u22 22) u100 100),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u29 Z1576 29),(R (R Z7360 u16 16) u92 92),(R u29 Z1576 29),(R u29 Z1576 29)⟩,(R Z2811 u23 23),Z3875⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5759 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1960,(R (R Z7822 u40 40) u64 64),Z1960,Z1960⟩,(R u43 Z3016 43),Z4488⟩,⟨⟨(R u87 Z1071 87),(R Z6758 u40 40),(R u87 Z1071 87),(R u87 Z1071 87)⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3341,(R Z4942 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5280 u79 79) u100 100) u112 112),Z88,Z88⟩,⟨(R u90 Z1353 90),Z7109,(R u90 Z1353 90),(R u90 Z1353 90)⟩,Z2667,Z3716⟩,⟨⟨Z459,(R (R (R Z5475 u22 22) u100 100) u106 106),Z459,Z459⟩,⟨Z1636,(R (R Z7396 u16 16) u64 64),Z1636,Z1636⟩,Z2840,(R Z4084 u76 76)⟩,⟨⟨(R Z959 u23 23),(R (R Z5797 u100 100) u112 112),(R Z959 u23 23),(R Z959 u23 23)⟩,Z1993,Z3158,Z4584⟩,⟨⟨Z1137,Z6781,Z1137,Z1137⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),Z3462,(R Z4998 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z5306 u79 79) u112 112),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R (R (R Z1410 u75 75) u92 92) u123 123),(R (R Z7314 u16 16) u40 40),(R (R (R Z1410 u75 75) u92 92) u123 123),(R (R (R Z1410 u75 75) u92 92) u123 123)⟩,(R u113 Z2725 113),Z3771⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z5502 u22 22) u112 112),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7538 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2876,(R (R Z4196 u22 22) u79 79)⟩,⟨⟨Z995,(R Z5831 u112 112),Z995,Z995⟩,Z2078,(R Z3235 u64 64),Z4668⟩,⟨⟨(R u87 Z1181 87),Z6822,(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u113 Z2516 113),Z3519,(R (R Z5037 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5210 u22 22) u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1219,(R Z6863 u40 40),Z1219,Z1219⟩,(R u113 Z2553 113),Z3599⟩,⟨⟨Z247,(R Z5377 u112 112),Z247,Z247⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z7341 u16 16),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,Z2781,Z3830⟩,⟨⟨(R u78 Z723 78),(R Z5694 u106 106),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R (R Z1863 u40 40) u44 44),(R (R Z7740 u64 64) u92 92),(R (R Z1863 u40 40) u44 44),(R (R Z1863 u40 40) u44 44)⟩,Z2952,(R Z4296 u112 112)⟩,⟨⟨Z1025,(R Z6599 u64 64),Z1025,Z1025⟩,(R u45 Z2300 45),Z3318,(R (R Z4925 u76 76) u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5256 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1278 u26 26),(R Z6924 u16 16),(R Z1278 u26 26),(R Z1278 u26 26)⟩,Z2628,Z3652⟩,⟨⟨(R u8 Z354 8),(R (R Z5449 u22 22) u112 112),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u29 Z1584 29),(R (R Z7364 u16 16) u40 40),(R u29 Z1584 29),(R u29 Z1584 29)⟩,(R u87 Z2817 87),Z3882⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z5766,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R Z1969 u40 40),(R Z7838 u40 40),(R Z1969 u40 40),(R Z1969 u40 40)⟩,(R u124 (R u108 Z3095 108) 124),(R Z4496 u112 112)⟩,⟨⟨Z1124,(R Z6767 u16 16),Z1124,Z1124⟩,(R u45 Z2334 45),Z3380,(R (R Z4954 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5286 u79 79) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u90 Z1359 90) u92 92),(R Z7279 u40 40),(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,Z2681,Z3737⟩,⟨⟨(R Z481 u14 14),(R (R Z5482 u22 22) u106 106),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z7424 u92 92),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,Z2853,(R Z4096 u76 76)⟩,⟨⟨(R u87 Z969 87),(R (R Z5807 u100 100) u112 112),(R u87 Z969 87),(R u87 Z969 87)⟩,Z2012,(R Z3182 u64 64),(R (R Z4604 u100 100) u112 112)⟩,⟨⟨Z1141,(R Z6792 u64 64),Z1141,Z1141⟩,(R u49 Z2495 49),Z3467,(R Z5013 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z5317 u22 22),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1430,(R Z7321 u16 16),Z1430,Z1430⟩,Z2748,Z3794⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5663 u100 100),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1754,(R Z7643 u92 92),Z1754,Z1754⟩,Z2880,(R Z4208 u79 79)⟩,⟨⟨Z999,Z5849,Z999,Z999⟩,(R (R (R Z2101 u72 72) u100 100) u112 112),Z3246,(R Z4680 u106 106)⟩,⟨⟨(R u87 Z1185 87),(R Z6828 u64 64),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u113 Z2520 113),Z3545,(R (R Z5046 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5216 u22 22) u79 79) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z1228 87),(R Z6870 u40 40),(R u87 Z1228 87),(R u87 Z1228 87)⟩,(R u113 Z2557 113),Z3613⟩,⟨⟨Z283,(R Z5389 u100 100),Z283,Z283⟩,⟨(R u78 Z1561 78),(R Z7345 u16 16),(R u78 Z1561 78),(R u78 Z1561 78)⟩,Z2786,Z3845⟩,⟨⟨(R Z749 u16 16),(R Z5700 u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u45 Z1899 45),(R (R Z7786 u40 40) u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R (R Z2972 u26 26) u60 60),(R (R Z4346 u22 22) u106 106)⟩,⟨⟨Z1034,(R Z6725 u40 40),Z1034,Z1034⟩,(R u45 Z2311 45),Z3322,(R (R Z4930 u76 76) u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5271 u79 79) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1306 u93 93),(R Z7008 u64 64),(R Z1306 u93 93),(R Z1306 u93 93)⟩,(R Z2649 u60 60),Z3670⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),(R Z5465 u22 22),(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u87 Z1603 87),(R (R Z7376 u16 16) u64 64),(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u87 Z2822 87),Z3886⟩,⟨⟨(R u90 Z920 90),(R Z5775 u106 106),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1982,(R Z7850 u64 64),Z1982,Z1982⟩,(R u45 (R u29 Z3115 29) 45),Z4511⟩,⟨⟨Z1128,(R Z6771 u16 16),Z1128,Z1128⟩,(R u109 (R u78 Z2364 78) 109),Z3412,(R (R (R Z4960 u22 22) u76 76) u106 106)⟩⟩,⟨⟨⟨Z141,(R Z5291 u79 79),Z141,Z141⟩,⟨Z1365,(R (R Z7297 u16 16) u92 92),Z1365,Z1365⟩,(R u49 Z2694 49),Z3759⟩,⟨⟨(R u43 Z519 43),(R Z5492 u22 22),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1671,(R Z7448 u92 92),Z1671,Z1671⟩,(R (R Z2866 u40 40) u64 64),(R Z4114 u76 76)⟩,⟨⟨(R u87 Z980 87),(R Z5813 u100 100),(R u87 Z980 87),(R u87 Z980 87)⟩,(R Z2021 u40 40),Z3205,(R Z4626 u106 106)⟩,⟨⟨Z1146,Z6801,Z1146,Z1146⟩,(R u49 Z2505 49),Z3493,(R (R Z5022 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5322 u22 22) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1468 29),(R (R Z7326 u16 16) u40 40),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R Z2760 u22 22),Z3810⟩,⟨⟨(R u78 Z702 78),Z5671,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1779 u100 100) u106 106),(R Z7659 u64 64),(R (R Z1779 u100 100) u106 106),(R (R Z1779 u100 100) u106 106)⟩,Z2885,(R Z4224 u79 79)⟩,⟨⟨Z1003,(R Z5862 u106 106),Z1003,Z1003⟩,Z2175,(R (R Z3262 u111 111) u123 123),(R Z4702 u112 112)⟩,⟨⟨(R u87 Z1189 87),(R Z6840 u92 92),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u49 Z2524 49),Z3553,(R Z5052 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5198 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1194 87),(R Z6845 u92 92),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u49 Z2529 49),Z3583⟩,⟨⟨(R u65 Z221 65),(R Z5358 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1489 29),(R Z7334 u16 16),(R u29 Z1489 29),(R u29 Z1489 29)⟩,Z2773,Z3817⟩,⟨⟨(R u78 Z714 78),Z5683,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u43 Z1792 43),(R Z7681 u64 64),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2892,(R Z4238 u79 79)⟩,⟨⟨Z1008,(R Z5989 u92 92),Z1008,Z1008⟩,(R u43 Z2217 43),(R u124 Z3297 124),Z4719⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5248 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z1236 87),(R Z6882 u64 64),(R u87 Z1236 87),(R u87 Z1236 87)⟩,(R u49 Z2588 49),Z3620⟩,⟨⟨Z300,(R Z5411 u112 112),Z300,Z300⟩,⟨Z1572,(R (R Z7355 u16 16) u92 92),Z1572,Z1572⟩,Z2804,Z3868⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5753 u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1939,(R (R Z7807 u40 40) u64 64),Z1939,Z1939⟩,(R u124 (R u90 Z2985 90) 124),(R Z4367 u22 22)⟩,⟨⟨(R Z1041 u92 92),(R Z6747 u64 64),(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u109 Z2325 109),Z3328,(R (R Z4936 u76 76) u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5277 u79 79) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1342 90),(R Z7059 u16 16),(R u90 Z1342 90),(R u90 Z1342 90)⟩,Z2661,Z3684⟩,⟨⟨(R u1 Z414 1),(R Z5472 u22 22),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1626,(R (R (R Z7387 u16 16) u40 40) u64 64),Z1626,Z1626⟩,(R u87 Z2832 87),(R (R Z4062 u22 22) u76 76)⟩,⟨⟨Z932,Z5788,Z932,Z932⟩,Z1990,(R u109 Z3143 109),(R Z4568 u106 106)⟩,⟨⟨Z1134,(R Z6777 u16 16),Z1134,Z1134⟩,(R u45 (R u43 Z2395 43) 45),Z3434,(R Z4992 u76 76)⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z5302 u79 79) u106 106),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1397,(R Z7308 u16 16),Z1397,Z1397⟩,(R u113 Z2718 113),Z3764⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5498 u22 22) u106 106),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7507,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2872,(R (R Z4193 u22 22) u79 79)⟩,⟨⟨Z992,(R Z5824 u106 106),Z992,Z992⟩,(R (R Z2044 u99 99) u111 111),Z3211,Z4648⟩,⟨⟨(R u87 Z1178 87),(R Z6819 u92 92),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R u113 Z2512 113),Z3501,(R (R Z5030 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5204 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1199 87),(R Z6850 u40 40),(R u87 Z1199 87),(R u87 Z1199 87)⟩,(R u113 Z2549 113),Z3591⟩,⟨⟨(R u65 Z232 65),Z5374,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1523 29),(R Z7338 u16 16),(R u29 Z1523 29),(R u29 Z1523 29)⟩,Z2778,Z3825⟩,⟨⟨(R u78 Z720 78),Z5689,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R (R Z1858 u40 40) u44 44),(R Z7711 u64 64),(R (R Z1858 u40 40) u44 44),(R (R Z1858 u40 40) u44 44)⟩,(R u113 Z2937 113),Z4276⟩,⟨⟨Z1019,(R Z6025 u64 64),Z1019,Z1019⟩,(R u43 Z2224 43),(R u124 Z3308 124),Z4732⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5252 u79 79) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1245,(R Z6920 u16 16),Z1245,Z1245⟩,(R u113 Z2605 113),Z3637⟩,⟨⟨(R u87 Z342 87),(R Z5446 u22 22),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1578,(R (R (R Z7361 u16 16) u64 64) u92 92),Z1578,Z1578⟩,(R Z2812 u23 23),Z3878⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5760 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1962,(R Z7833 u40 40),Z1962,Z1962⟩,(R u43 Z3018 43),(R Z4493 u112 112)⟩,⟨⟨(R u87 Z1072 87),(R Z6763 u64 64),(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u45 Z2330 45),Z3372,(R (R Z4947 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5281 u79 79) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u90 Z1354 90) u92 92),(R Z7144 u64 64),(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,(R u124 Z2669 124),Z3719⟩,⟨⟨Z463,(R (R (R Z5476 u22 22) u100 100) u112 112),Z463,Z463⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z7401 u92 92),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,Z2841,(R (R Z4088 u76 76) u100 100)⟩,⟨⟨Z960,(R (R Z5803 u100 100) u106 106),Z960,Z960⟩,Z1994,Z3176,Z4588⟩,⟨⟨Z1138,(R Z6783 u92 92),Z1138,Z1138⟩,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),Z3463,(R Z5000 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z5308 u79 79),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R (R (R Z1411 u75 75) u92 92) u123 123),(R Z7315 u16 16),(R (R (R Z1411 u75 75) u92 92) u123 123),(R (R (R Z1411 u75 75) u92 92) u123 123)⟩,(R u113 Z2726 113),Z3773⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R Z5504 u22 22),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1731,(R Z7587 u64 64),Z1731,Z1731⟩,Z2877,(R Z4205 u79 79)⟩,⟨⟨Z996,Z5837,Z996,Z996⟩,(R (R (R Z2097 u72 72) u100 100) u112 112),(R Z3236 u64 64),Z4672⟩,⟨⟨(R u87 Z1182 87),(R Z6823 u40 40),(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R u113 Z2517 113),Z3521,(R Z5041 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5212 u22 22) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u8 Z1220 8),Z6865,(R u8 Z1220 8),(R u8 Z1220 8)⟩,(R u113 Z2554 113),Z3601⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z5380,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1558 90),(R (R Z7342 u16 16) u64 64),(R u90 Z1558 90),(R u90 Z1558 90)⟩,Z2782,Z3831⟩,⟨⟨(R Z746 u16 16),(R Z5696 u106 106),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1890,(R (R (R Z7758 u40 40) u64 64) u92 92),Z1890,Z1890⟩,Z2963,(R Z4329 u22 22)⟩,⟨⟨Z1027,(R Z6715 u16 16),Z1027,Z1027⟩,(R u45 Z2301 45),Z3319,(R (R Z4927 u76 76) u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5257 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z1283 90),(R (R Z6926 u16 16) u40 40),(R u90 Z1283 90),(R u90 Z1283 90)⟩,Z2634,Z3653⟩,⟨⟨(R u8 Z356 8),(R Z5450 u22 22),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u29 Z1585 29),(R Z7365 u16 16),(R u29 Z1585 29),(R u29 Z1585 29)⟩,Z2818,Z3883⟩,⟨⟨(R Z906 u22 22),(R Z5768 u106 106),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1973,(R (R Z7842 u40 40) u64 64),Z1973,Z1973⟩,(R u124 (R (R Z3100 u92 92) u123 123) 124),Z4506⟩,⟨⟨Z1125,(R Z6768 u16 16),Z1125,Z1125⟩,(R u45 Z2335 45),Z3392,(R (R Z4956 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5287 u79 79) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1360,(R Z7293 u16 16),Z1360,Z1360⟩,(R u49 Z2682 49),Z3738⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z5483 u22 22) u112 112),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1660,Z7429,Z1660,Z1660⟩,(R (R Z2861 u40 40) u64 64),(R (R Z4100 u76 76) u106 106)⟩,⟨⟨Z970,(R (R Z5809 u100 100) u112 112),Z970,Z970⟩,(R Z2017 u40 40),Z3186,(R Z4608 u100 100)⟩,⟨⟨Z1142,Z6794,Z1142,Z1142⟩,(R u49 Z2496 49),Z3488,(R (R Z5016 u76 76) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R Z5319 u22 22),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R (R Z1435 u26 26) u60 60),(R (R Z7322 u16 16) u92 92),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,(R Z2756 u22 22),Z3795⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5664,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1755,(R Z7645 u92 92),Z1755,Z1755⟩,Z2881,(R Z4216 u79 79)⟩,⟨⟨Z1000,(R (R Z5856 u106 106) u112 112),Z1000,Z1000⟩,(R u45 (R u43 Z2103 43) 45),Z3252,(R Z4688 u106 106)⟩,⟨⟨(R u87 Z1186 87),(R Z6829 u92 92),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u113 Z2521 113),Z3546,(R (R Z5047 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5217 u22 22) u79 79) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1229 87),(R Z6871 u40 40),(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u113 Z2558 113),Z3614⟩,⟨⟨(R u78 Z290 78),(R (R Z5403 u106 106) u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R (R Z7347 u16 16) u40 40),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,Z2787,Z3847⟩,⟨⟨Z750,(R Z5701 u112 112),Z750,Z750⟩,⟨Z1913,(R Z7790 u64 64),Z1913,Z1913⟩,(R u124 Z2973 124),(R (R Z4348 u22 22) u106 106)⟩,⟨⟨(R Z1036 u92 92),(R Z6732 u16 16),(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u45 Z2312 45),Z3323,(R (R (R Z4931 u76 76) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5272 u79 79) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1338 90),(R Z7053 u16 16),(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R Z2650 u60 60),Z3671⟩,⟨⟨(R (R u8 Z376 8) u40 40),(R (R Z5467 u22 22) u106 106),(R (R u8 Z376 8) u40 40),(R (R u8 Z376 8) u40 40)⟩,⟨Z1605,(R (R Z7377 u16 16) u40 40),Z1605,Z1605⟩,(R u87 Z2823 87),(R Z3906 u79 79)⟩,⟨⟨(R u90 Z923 90),(R Z5777 u106 106),(R u90 Z923 90),(R u90 Z923 90)⟩,Z1984,(R u45 (R u29 Z3121 29) 45),(R Z4554 u100 100)⟩,⟨⟨Z1129,(R Z6772 u16 16),Z1129,Z1129⟩,(R u109 (R u78 Z2365 78) 109),Z3413,(R (R (R Z4961 u22 22) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z5296 u79 79),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1368,(R Z7298 u16 16),Z1368,Z1368⟩,(R u113 Z2708 113),Z3760⟩,⟨⟨(R u43 Z522 43),(R Z5493 u22 22),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1672 u92 92),(R (R Z7452 u64 64) u92 92),(R Z1672 u92 92),(R Z1672 u92 92)⟩,Z2867,(R Z4116 u76 76)⟩,⟨⟨Z986,(R Z5816 u100 100),Z986,Z986⟩,Z2022,Z3206,(R Z4628 u106 106)⟩,⟨⟨Z1147,(R Z6805 u64 64),Z1147,Z1147⟩,(R u113 Z2507 113),Z3495,(R (R (R Z5023 u76 76) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5323 u22 22),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1471 29),(R Z7327 u16 16),(R u29 Z1471 29),(R u29 Z1471 29)⟩,Z2762,Z3811⟩,⟨⟨(R u78 Z705 78),(R (R Z5675 u100 100) u112 112),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R Z1780 u100 100),(R Z7673 u40 40),(R Z1780 u100 100),(R Z1780 u100 100)⟩,Z2886,(R Z4228 u79 79)⟩,⟨⟨Z1004,(R Z5864 u112 112),Z1004,Z1004⟩,(R Z2176 u44 44),(R (R Z3263 u111 111) u123 123),(R Z4704 u112 112)⟩,⟨⟨(R u87 Z1190 87),(R Z6841 u92 92),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u49 Z2525 49),Z3555,(R Z5053 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5199 u79 79) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z1196 87),(R Z6846 u92 92),(R u87 Z1196 87),(R u87 Z1196 87)⟩,(R u49 Z2530 49),Z3585⟩,⟨⟨(R u65 Z225 65),Z5361,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u29 Z1490 29),(R Z7335 u16 16),(R u29 Z1490 29),(R u29 Z1490 29)⟩,Z2774,Z3818⟩,⟨⟨(R u78 Z715 78),Z5685,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u43 Z1793 43),(R Z7684 u64 64),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u49 Z2898 49),(R Z4240 u79 79)⟩,⟨⟨Z1009,(R Z5991 u92 92),Z1009,Z1009⟩,(R u43 Z2221 43),(R u124 Z3301 124),Z4720⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5249 u79 79) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1238,(R Z6883 u64 64),Z1238,Z1238⟩,(R u49 Z2590 49),Z3632⟩,⟨⟨(R u8 Z302 8),Z5414,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u29 Z1573 29),(R (R (R Z7356 u16 16) u40 40) u92 92),(R u29 Z1573 29),(R u29 Z1573 29)⟩,(R Z2809 u23 23),Z3873⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5754 u100 100),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1943,(R Z7819 u40 40),Z1943,Z1943⟩,(R u124 (R u90 Z2987 90) 124),Z4476⟩,⟨⟨Z1042,(R Z6748 u16 16),Z1042,Z1042⟩,(R u109 Z2326 109),Z3333,(R (R Z4937 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5278 u79 79) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1350 90),(R (R Z7062 u16 16) u40 40),(R u90 Z1350 90),(R u90 Z1350 90)⟩,(R u124 Z2663 124),Z3707⟩,⟨⟨(R u65 Z440 65),(R (R Z5473 u22 22) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1627,(R (R Z7391 u16 16) u64 64),Z1627,Z1627⟩,(R u87 Z2833 87),(R (R Z4064 u22 22) u76 76)⟩,⟨⟨(R Z957 u23 23),(R (R Z5790 u100 100) u106 106),(R Z957 u23 23),(R Z957 u23 23)⟩,Z1991,(R u109 Z3145 109),(R Z4572 u112 112)⟩,⟨⟨Z1135,(R (R Z6778 u16 16) u64 64),Z1135,Z1135⟩,(R (R (R Z2456 u40 40) u44 44) u64 64),Z3439,(R (R Z4993 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z5303 u79 79) u112 112),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R (R Z1407 u75 75) u92 92),(R (R Z7310 u16 16) u92 92),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,(R u113 Z2719 113),Z3765⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5499 u22 22) u112 112),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7511 u64 64),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2873,(R (R Z4194 u22 22) u79 79)⟩,⟨⟨Z993,(R Z5826 u106 106),Z993,Z993⟩,(R (R Z2047 u99 99) u111 111),(R Z3232 u64 64),(R Z4652 u106 106)⟩,⟨⟨(R u87 Z1179 87),Z6820,(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R u113 Z2513 113),Z3506,(R (R Z5031 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5206 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1201,(R Z6855 u64 64),Z1201,Z1201⟩,(R u113 Z2551 113),Z3595⟩,⟨⟨(R u65 Z239 65),Z5375,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z7339 u16 16),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,Z2779,Z3826⟩,⟨⟨(R u78 Z721 78),Z5692,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R (R Z1859 u40 40) u44 44),(R (R Z7722 u40 40) u64 64),(R (R Z1859 u40 40) u44 44),(R (R Z1859 u40 40) u44 44)⟩,(R (R Z2942 u105 105) u123 123),(R Z4280 u100 100)⟩,⟨⟨Z1021,(R (R Z6289 u16 16) u64 64),Z1021,Z1021⟩,(R (R u43 Z2225 43) u44 44),(R Z3314 u112 112),(R (R Z4921 u76 76) u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5253 u79 79) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1253 u72 72),(R (R Z6922 u16 16) u92 92),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u113 Z2614 113),Z3639⟩,⟨⟨(R u87 Z345 87),(R Z5447 u22 22),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1579,(R Z7362 u16 16),Z1579,Z1579⟩,(R Z2813 u23 23),Z3880⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5762 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1966 u40 40),(R Z7834 u40 40),(R Z1966 u40 40),(R Z1966 u40 40)⟩,(R u124 Z3089 124),(R Z4494 u112 112)⟩,⟨⟨(R Z1093 u93 93),(R Z6764 u16 16),(R Z1093 u93 93),(R Z1093 u93 93)⟩,(R u45 Z2331 45),Z3375,(R Z4950 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5283 u79 79) u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u90 Z1355 90) u92 92),(R Z7146 u40 40),(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,(R u124 Z2672 124),Z3733⟩,⟨⟨Z474,(R (R Z5477 u22 22) u100 100),Z474,Z474⟩,⟨(R (R Z1649 u16 16) u64 64),Z7406,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,Z2844,(R Z4092 u76 76)⟩,⟨⟨(R u87 Z967 87),(R (R Z5805 u100 100) u106 106),(R u87 Z967 87),(R u87 Z967 87)⟩,Z1995,(R Z3179 u64 64),(R (R Z4600 u100 100) u106 106)⟩,⟨⟨Z1139,(R Z6787 u40 40),Z1139,Z1139⟩,(R u49 Z2490 49),Z3464,(R Z5001 u76 76)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z5309 u79 79),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1419,(R (R Z7319 u16 16) u64 64),Z1419,Z1419⟩,Z2734,Z3774⟩,⟨⟨Z618,(R Z5505 u22 22),Z618,Z618⟩,⟨Z1742,(R Z7604 u64 64),Z1742,Z1742⟩,Z2878,(R Z4206 u79 79)⟩,⟨⟨Z997,(R Z5841 u106 106),Z997,Z997⟩,(R (R Z2099 u72 72) u112 112),Z3237,(R (R Z4674 u106 106) u112 112)⟩,⟨⟨(R u87 Z1183 87),Z6824,(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u113 Z2518 113),Z3524,(R (R (R Z5042 u76 76) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5213 u22 22) u79 79) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u8 Z1221 8),(R Z6868 u64 64),(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u113 Z2555 113),Z3602⟩,⟨⟨(R u78 Z281 78),Z5381,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u78 Z1559 78),(R (R Z7343 u16 16) u92 92),(R u78 Z1559 78),(R u78 Z1559 78)⟩,Z2783,Z3842⟩,⟨⟨(R Z747 u16 16),(R Z5697 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u45 Z1892 45),(R Z7775 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2968 u26 26) u60 60),(R Z4331 u22 22)⟩,⟨⟨Z1028,(R Z6721 u92 92),Z1028,Z1028⟩,(R u45 Z2309 45),Z3320,(R (R (R Z4928 u76 76) u79 79) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5268 u79 79) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1284 90),(R (R Z6931 u16 16) u64 64),(R u90 Z1284 90),(R u90 Z1284 90)⟩,Z2640,Z3654⟩,⟨⟨(R u8 Z359 8),(R Z5453 u22 22),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u29 Z1588 29),(R (R Z7369 u16 16) u64 64),(R u29 Z1588 29),(R u29 Z1588 29)⟩,(R u87 Z2820 87),Z3884⟩,⟨⟨(R Z907 u26 26),Z5770,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1979,(R Z7845 u64 64),Z1979,Z1979⟩,Z3105,Z4508⟩,⟨⟨Z1126,(R (R Z6769 u16 16) u92 92),Z1126,Z1126⟩,(R u45 Z2337 45),Z3395,(R (R (R Z4957 u22 22) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5288 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1361,(R Z7294 u16 16),Z1361,Z1361⟩,(R u49 Z2687 49),Z3756⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z5488 u22 22) u106 106),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1661,(R Z7433 u64 64),Z1661,Z1661⟩,(R (R Z2864 u40 40) u64 64),(R (R Z4104 u76 76) u112 112)⟩,⟨⟨Z971,(R (R Z5810 u100 100) u112 112),Z971,Z971⟩,(R Z2018 u40 40),Z3195,(R Z4616 u100 100)⟩,⟨⟨Z1143,(R Z6796 u92 92),Z1143,Z1143⟩,(R u49 Z2499 49),Z3489,(R Z5017 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z5320 u22 22),Z194,Z194⟩,⟨(R (R Z1437 u26 26) u60 60),(R Z7323 u16 16),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,(R Z2757 u22 22),Z3799⟩,⟨⟨(R u78 Z698 78),(R Z5666 u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1756,(R Z7647 u92 92),Z1756,Z1756⟩,Z2882,(R (R Z4218 u79 79) u100 100)⟩,⟨⟨Z1001,(R Z5858 u106 106),Z1001,Z1001⟩,Z2172,(R (R Z3258 u111 111) u123 123),(R Z4692 u106 106)⟩,⟨⟨(R u87 Z1187 87),(R Z6833 u40 40),(R u87 Z1187 87),(R u87 Z1187 87)⟩,Z2522,Z3547,(R (R Z5049 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5218 u22 22) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1231 87),(R Z6872 u40 40),(R u87 Z1231 87),(R u87 Z1231 87)⟩,Z2575,Z3616⟩,⟨⟨Z292,(R Z5407 u106 106),Z292,Z292⟩,⟨(R u90 Z1563 90),(R Z7348 u16 16),(R u90 Z1563 90),(R u90 Z1563 90)⟩,Z2789,Z3854⟩,⟨⟨(R (R (R (R Z828 u72 72) u76 76) u79 79) u112 112),Z5703,(R (R (R (R Z828 u72 72) u76 76) u79 79) u112 112),(R (R (R (R Z828 u72 72) u76 76) u79 79) u112 112)⟩,⟨(R u109 Z1918 109),(R Z7793 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u124 (R u90 Z2976 90) 124),(R (R Z4350 u22 22) u112 112)⟩,⟨⟨(R Z1037 u92 92),(R Z6738 u92 92),(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u109 Z2315 109),Z3324,(R (R (R Z4932 u76 76) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5273 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1339 90),(R Z7055 u16 16),(R u90 Z1339 90),(R u90 Z1339 90)⟩,Z2651,Z3672⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),(R (R Z5468 u22 22) u112 112),(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u87 Z1607 87),(R (R Z7383 u16 16) u40 40),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u87 Z2828 87),(R (R Z4054 u76 76) u79 79)⟩,⟨⟨(R u90 Z924 90),(R Z5779 u112 112),(R u90 Z924 90),(R u90 Z924 90)⟩,Z1985,(R u109 Z3134 109),(R Z4556 u100 100)⟩,⟨⟨Z1131,(R (R Z6773 u16 16) u40 40),Z1131,Z1131⟩,(R u45 (R u43 Z2383 43) 45),Z3417,(R (R Z4962 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (R (R Z5298 u79 79) u106 106) u112 112),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1369,(R (R Z7301 u16 16) u40 40),Z1369,Z1369⟩,(R u113 Z2712 113),Z3761⟩,⟨⟨(R u43 Z525 43),(R (R (R Z5494 u22 22) u106 106) u112 112),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1673 u92 92),(R Z7460 u64 64),(R Z1673 u92 92),(R Z1673 u92 92)⟩,Z2868,(R Z4118 u76 76)⟩,⟨⟨Z989,(R Z5817 u106 106),Z989,Z989⟩,Z2025,Z3207,(R Z4632 u112 112)⟩,⟨⟨(R u87 Z1175 87),Z6806,(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R u113 Z2508 113),Z3496,(R (R (R Z5024 u76 76) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z5325 u22 22),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1474 29),(R (R Z7331 u16 16) u64 64),(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2764,Z3813⟩,⟨⟨(R u78 Z708 78),(R Z5679 u100 100),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R (R Z1781 u100 100) u106 106),(R Z7674 u40 40),(R (R Z1781 u100 100) u106 106),(R (R Z1781 u100 100) u106 106)⟩,Z2888,(R (R Z4232 u79 79) u106 106)⟩,⟨⟨Z1005,(R Z5865 u112 112),Z1005,Z1005⟩,(R Z2177 u44 44),(R u124 Z3291 124),(R Z4706 u112 112)⟩,⟨⟨(R u87 Z1191 87),(R (R Z6842 u40 40) u92 92),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u49 Z2526 49),Z3557,(R Z5056 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5201 u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z1197 87),(R (R Z6847 u64 64) u92 92),(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u49 Z2531 49),Z3587⟩,⟨⟨(R u65 Z226 65),Z5362,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1492 29),(R Z7336 u16 16),(R u29 Z1492 29),(R u29 Z1492 29)⟩,Z2775,Z3820⟩,⟨⟨(R u78 Z717 78),Z5686,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1840,(R Z7686 u64 64),Z1840,Z1840⟩,(R u49 Z2902 49),(R Z4248 u79 79)⟩,⟨⟨Z1016,(R Z6005 u40 40),Z1016,Z1016⟩,(R u43 Z2222 43),(R u124 Z3303 124),Z4729⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5250 u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1240,(R Z6885 u16 16),Z1240,Z1240⟩,(R u49 Z2591 49),Z3633⟩,⟨⟨(R u8 Z305 8),Z5417,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u29 Z1575 29),(R (R Z7357 u16 16) u92 92),(R u29 Z1575 29),(R u29 Z1575 29)⟩,(R Z2810 u23 23),Z3874⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5756 u100 100) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1949,(R Z7820 u40 40),Z1949,Z1949⟩,(R u43 Z3011 43),(R Z4480 u100 100)⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z6754 u92 92),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u109 Z2327 109),Z3339,(R Z4940 u76 76)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5279 u79 79) u100 100) u106 106),Z87,Z87⟩,⟨(R u90 Z1351 90),(R (R Z7067 u16 16) u64 64),(R u90 Z1351 90),(R u90 Z1351 90)⟩,(R u124 Z2665 124),Z3708⟩,⟨⟨(R (R Z455 u75 75) u105 105),(R (R Z5474 u22 22) u100 100),(R (R Z455 u75 75) u105 105),(R (R Z455 u75 75) u105 105)⟩,⟨Z1630,(R (R Z7394 u16 16) u64 64),Z1630,Z1630⟩,Z2834,(R Z4076 u76 76)⟩,⟨⟨(R Z958 u23 23),(R (R Z5796 u100 100) u106 106),(R Z958 u23 23),(R Z958 u23 23)⟩,Z1992,(R Z3153 u93 93),Z4576⟩,⟨⟨Z1136,Z6779,Z1136,Z1136⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3460,(R (R Z4997 u76 76) u112 112)⟩⟩,⟨⟨⟨Z161,(R (R Z5305 u79 79) u112 112),Z161,Z161⟩,⟨(R (R (R Z1409 u75 75) u92 92) u123 123),(R Z7311 u16 16),(R (R (R Z1409 u75 75) u92 92) u123 123),(R (R (R Z1409 u75 75) u92 92) u123 123)⟩,(R u113 Z2720 113),Z3767⟩,⟨⟨(R Z589 u44 44),(R (R Z5501 u22 22) u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7526 u92 92),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2874,(R (R Z4195 u22 22) u79 79)⟩,⟨⟨Z994,(R Z5827 u106 106),Z994,Z994⟩,(R (R Z2048 u99 99) u111 111),(R Z3234 u64 64),(R Z4656 u112 112)⟩,⟨⟨(R u87 Z1180 87),Z6821,(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u113 Z2515 113),Z3517,(R Z5035 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5207 u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u8 Z1218 8),(R Z6857 u40 40),(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R u113 Z2552 113),Z3598⟩,⟨⟨Z244,(R Z5376 u106 106),Z244,Z244⟩,⟨(R u90 Z1556 90),(R Z7340 u16 16),(R u90 Z1556 90),(R u90 Z1556 90)⟩,Z2780,Z3829⟩,⟨⟨(R u78 Z722 78),(R (R Z5693 u106 106) u112 112),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R (R Z1862 u40 40) u44 44),(R Z7733 u92 92),(R (R Z1862 u40 40) u44 44),(R (R Z1862 u40 40) u44 44)⟩,Z2946,(R Z4289 u106 106)⟩,⟨⟨Z1022,(R Z6597 u64 64),Z1022,Z1022⟩,(R u45 Z2299 45),Z3317,(R (R (R Z4922 u22 22) u76 76) u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5254 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1254,(R Z6923 u16 16),Z1254,Z1254⟩,(R (R Z2626 u99 99) u123 123),Z3641⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R Z5448 u22 22) u106 106),(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨Z1582,(R Z7363 u16 16),Z1582,Z1582⟩,Z2815,Z3881⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z5763 u112 112),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R Z1967 u40 40),(R Z7837 u40 40),(R Z1967 u40 40),(R Z1967 u40 40)⟩,(R u124 (R u108 Z3090 108) 124),(R Z4495 u112 112)⟩,⟨⟨Z1122,(R Z6766 u16 16),Z1122,Z1122⟩,(R u45 Z2332 45),Z3378,(R Z4951 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5284 u79 79) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u90 Z1356 90) u92 92),(R Z7264 u64 64),(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,(R Z2677 u100 100),Z3735⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z5480 u22 22) u100 100),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7410 u64 64),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2847,(R Z4094 u76 76)⟩,⟨⟨(R u87 Z968 87),(R (R Z5806 u100 100) u106 106),(R u87 Z968 87),(R u87 Z968 87)⟩,Z1996,(R Z3181 u64 64),(R (R Z4602 u100 100) u112 112)⟩,⟨⟨Z1140,Z6788,Z1140,Z1140⟩,(R u49 Z2491 49),Z3465,(R (R Z5012 u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5312 u79 79),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1421,(R Z7320 u16 16),Z1421,Z1421⟩,Z2745,Z3793⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5508 u22 22),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1746,(R Z7611 u64 64),Z1746,Z1746⟩,Z2879,(R Z4207 u79 79)⟩,⟨⟨Z998,(R Z5846 u112 112),Z998,Z998⟩,(R (R (R Z2100 u72 72) u100 100) u112 112),Z3239,(R (R Z4676 u106 106) u112 112)⟩,⟨⟨(R u87 Z1184 87),Z6827,(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u113 Z2519 113),Z3525,(R (R Z5043 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5214 u22 22) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z6869 u40 40),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,(R u113 Z2556 113),Z3603⟩,⟨⟨(R u78 Z282 78),(R (R Z5385 u100 100) u112 112),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1560,(R Z7344 u16 16),Z1560,Z1560⟩,Z2784,Z3843⟩,⟨⟨(R Z748 u16 16),(R Z5698 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u45 Z1898 45),(R Z7781 u64 64),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R (R Z2970 u26 26) u60 60),(R Z4344 u22 22)⟩,⟨⟨Z1031,Z6722,Z1031,Z1031⟩,(R u45 Z2310 45),Z3321,(R (R Z4929 u76 76) u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5269 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1290 90),Z6973,(R u90 Z1290 90),(R u90 Z1290 90)⟩,Z2647,Z3668⟩,⟨⟨(R u8 Z365 8),(R (R Z5464 u22 22) u100 100),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1591,(R (R Z7371 u16 16) u40 40),Z1591,Z1591⟩,Z2821,Z3885⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R (R Z5774 u106 106) u112 112),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1981,(R Z7847 u64 64),Z1981,Z1981⟩,(R u45 Z3108 45),Z4509⟩,⟨⟨Z1127,(R Z6770 u16 16),Z1127,Z1127⟩,(R u109 Z2363 109),Z3399,(R (R Z4959 u22 22) u76 76)⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),(R Z5290 u79 79),(R (R Z139 u75 75) u99 99),(R (R Z139 u75 75) u99 99)⟩,⟨Z1362,(R Z7295 u16 16),Z1362,Z1362⟩,(R u49 Z2688 49),Z3758⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z5489 u22 22) u112 112),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1665,(R (R Z7447 u40 40) u92 92),Z1665,Z1665⟩,(R (R Z2865 u40 40) u64 64),(R Z4108 u76 76)⟩,⟨⟨(R u87 Z979 87),(R Z5812 u100 100),(R u87 Z979 87),(R u87 Z979 87)⟩,(R Z2020 u40 40),Z3199,(R Z4620 u100 100)⟩,⟨⟨Z1145,(R Z6800 u40 40),Z1145,Z1145⟩,(R u49 Z2501 49),Z3491,(R Z5020 u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5321 u22 22) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1467 29),(R Z7324 u16 16),(R u29 Z1467 29),(R u29 Z1467 29)⟩,(R Z2759 u22 22),Z3800⟩,⟨⟨(R u78 Z699 78),Z5668,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1778 u100 100) u106 106),(R Z7648 u92 92),(R (R Z1778 u100 100) u106 106),(R (R Z1778 u100 100) u106 106)⟩,Z2883,(R (R Z4220 u79 79) u100 100)⟩,⟨⟨Z1002,(R Z5859 u106 106),Z1002,Z1002⟩,Z2174,(R (R Z3260 u111 111) u123 123),(R Z4696 u112 112)⟩,⟨⟨(R u87 Z1188 87),(R Z6839 u92 92),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u49 Z2523 49),Z3551,(R (R Z5050 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5220 u22 22) u79 79),Z35,Z35⟩,⟨(R u87 Z1232 87),(R (R Z6873 u40 40) u64 64),(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u49 Z2576 49),Z3618⟩,⟨⟨(R u78 Z293 78),(R Z5408 u112 112),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R (R Z7353 u16 16) u92 92),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,Z2795,Z3861⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5704,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1925 109),(R Z7795 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u90 Z2979 90),(R (R Z4352 u22 22) u112 112)⟩,⟨⟨(R Z1039 u92 92),Z6739,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u109 Z2316 109),Z3325,(R (R Z4933 u76 76) u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5275 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1340 90),(R Z7056 u16 16),(R u90 Z1340 90),(R u90 Z1340 90)⟩,(R Z2652 u60 60),Z3680⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z5469 u22 22),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u87 Z1616 87),(R (R Z7384 u16 16) u40 40),(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u87 Z2829 87),(R (R Z4056 u76 76) u79 79)⟩,⟨⟨(R u90 Z926 90),Z5784,(R u90 Z926 90),(R u90 Z926 90)⟩,Z1988,(R u109 Z3137 109),Z4560⟩,⟨⟨Z1132,(R Z6774 u16 16),Z1132,Z1132⟩,(R u45 (R u43 Z2393 43) 45),Z3432,(R (R Z4964 u22 22) u76 76)⟩⟩,⟨⟨⟨Z156,(R (R Z5299 u79 79) u106 106),Z156,Z156⟩,⟨Z1371,(R Z7302 u16 16),Z1371,Z1371⟩,(R u113 Z2713 113),Z3762⟩,⟨⟨(R u43 Z531 43),(R (R Z5495 u22 22) u106 106),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1677 u92 92),(R (R Z7478 u40 40) u64 64),(R Z1677 u92 92),(R Z1677 u92 92)⟩,Z2869,(R Z4120 u76 76)⟩,⟨⟨Z990,Z5822,Z990,Z990⟩,Z2032,Z3209,Z4636⟩,⟨⟨(R u87 Z1176 87),(R Z6808 u92 92),(R u87 Z1176 87),(R u87 Z1176 87)⟩,(R u113 Z2509 113),Z3498,(R (R Z5027 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5326 u22 22),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u29 Z1475 29),(R Z7332 u16 16),(R u29 Z1475 29),(R u29 Z1475 29)⟩,Z2769,Z3814⟩,⟨⟨(R u78 Z711 78),(R Z5681 u106 106),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R Z1782 u106 106),(R Z7675 u40 40),(R Z1782 u106 106),(R Z1782 u106 106)⟩,Z2889,(R (R Z4234 u79 79) u112 112)⟩,⟨⟨Z1006,(R Z5868 u112 112),Z1006,Z1006⟩,(R Z2178 u44 44),Z3294,(R Z4708 u112 112)⟩,⟨⟨(R u87 Z1192 87),(R Z6843 u92 92),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u49 Z2527 49),Z3581,(R (R Z5193 u22 22) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20580 ok20580)
