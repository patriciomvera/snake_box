import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s27894 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 215361) (lf 3589) (lf 3589)) (node (lf 7661177353) (lf 13765139533854) (lf 7661177353) (lf 7661177353)) (node (lf 14595424355460) (lf 7895482428857416) (lf 14595424355460) (lf 14595424355460)) (node (lf 60657319) (lf 31986867236) (lf 60657319) (lf 60657319))) (node (node (lf 27015844487) (lf 199555) (lf 27015844487) (lf 27015844487)) (node (lf 44912271) (lf 7047752515075096) (lf 44912271) (lf 44912271)) (node (lf 10892384841) (lf 16246160021542) (lf 10892384841) (lf 10892384841)) (node (lf 62770895) (lf 32004693096) (lf 62770895) (lf 62770895))) (node (node (lf 4938833749578622995) (lf 13424765463576) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 5588619561984091174) (lf 7049677465744414) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 126675) (lf 6485350165793800) (lf 126675) (lf 126675)) (node (lf 66973367) (lf 34403285030) (lf 66973367) (lf 66973367))) (node (node (lf 41760403) (lf 16518895689786) (lf 41760403) (lf 41760403)) (node (lf 17062723127) (lf 7894517940256822) (lf 17062723127) (lf 17062723127)) (node (lf 115423) (lf 11701117277196) (lf 115423) (lf 115423)) (node (lf 199939) (lf 14318368225336) (lf 199939) (lf 199939)))) (node (node (node (lf 99979) (lf 216397) (lf 99979) (lf 99979)) (node (lf 23800924809) (lf 17477333482536) (lf 23800924809) (lf 23800924809)) (node (lf 10890807817) (lf 17486992433228) (lf 10890807817) (lf 10890807817)) (node (lf 63296201) (lf 26351274026) (lf 63296201) (lf 63296201))) (node (node (lf 71179) (lf 51191843) (lf 71179) (lf 71179)) (node (lf 29655601) (lf 8949357889481752) (lf 29655601) (lf 29655601)) (node (lf 32401366673) (lf 34418286640) (lf 32401366673) (lf 32401366673)) (node (lf 12955629021863984) (lf 7330053738222628) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 40184453) (lf 12803741611038) (lf 40184453) (lf 40184453)) (node (lf 7664849433) (lf 7895064474849310) (lf 7664849433) (lf 7664849433)) (node (lf 59093717) (lf 7330462296989704) (lf 59093717) (lf 59093717)) (node (lf 17625264533688) (lf 17616926699562) (lf 17625264533688) (lf 17625264533688))) (node (node (lf 10069198377858070) (lf 14595394670627) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 50165431) (lf 13219123986490) (lf 50165431) (lf 50165431)) (node (lf 54887) (lf 34396469260) (lf 54887) (lf 54887)) (node (lf 208143) (lf 34409577532) (lf 208143) (lf 208143)))) (node (node (node (lf 39129733) (lf 212315) (lf 39129733) (lf 39129733)) (node (lf 16105366963338) (lf 16517676720186) (lf 16105366963338) (lf 16105366963338)) (node (lf 8177644761352328) (lf 58545194) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65918635) (lf 32795322416) (lf 65918635) (lf 65918635))) (node (node (lf 10611334663) (lf 26213949470) (lf 10611334663) (lf 10611334663)) (node (lf 10774259678340642) (lf 7261744967225368) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 108227) (lf 34421718636) (lf 108227) (lf 108227)) (node (lf 34557252305) (lf 13078728570916) (lf 34557252305) (lf 34557252305))) (node (node (lf 48050839) (lf 13425306530856) (lf 48050839) (lf 48050839)) (node (lf 48583321) (lf 8949360036965416) (lf 48583321) (lf 48583321)) (node (lf 63051) (lf 34395420680) (lf 63051) (lf 63051)) (node (lf 26129806186588) (lf 17624174484522) (lf 26129806186588) (lf 26129806186588))) (node (node (lf 84517) (lf 32263430220) (lf 84517) (lf 84517)) (node (lf 21998972991544) (lf 8458430507424826) (lf 21998972991544) (lf 21998972991544)) (node (lf 124611) (lf 17614234994702) (lf 124611) (lf 124611)) (node (lf 198949) (lf 17620153180222) (lf 198949) (lf 198949)))) (node (node (node (lf 52236935) (lf 202089) (lf 52236935) (lf 52236935)) (node (lf 28598797) (lf 28491950156) (lf 28598797) (lf 28598797)) (node (lf 106063) (lf 15347303339044) (lf 106063) (lf 106063)) (node (lf 15195754063) (lf 64022588) (lf 15195754063) (lf 15195754063))) (node (node (lf 19499129481) (lf 27691655246) (lf 19499129481) (lf 19499129481)) (node (lf 48581269) (lf 6415121812836382) (lf 48581269) (lf 48581269)) (node (lf 61017) (lf 31174217736) (lf 61017) (lf 61017)) (node (lf 125669) (lf 17623367602212) (lf 125669) (lf 125669))) (node (node (lf 24870465161) (lf 14592999467062) (lf 24870465161) (lf 24870465161)) (node (lf 33738815147) (lf 8950596987555880) (lf 33738815147) (lf 33738815147)) (node (lf 128667) (lf 31175266316) (lf 128667) (lf 128667)) (node (lf 9024756340350174) (lf 7331842055243824) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 60649127) (lf 10878116183064) (lf 60649127) (lf 60649127)) (node (lf 36419) (lf 16518473619520) (lf 36419) (lf 36419)) (node (lf 61196997) (lf 38828052) (lf 61196997) (lf 61196997)) (lf 197939)))) (node (node (node (node (lf 4650039322884967428) (lf 198981) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 14107828777) (lf 15414406987806) (lf 14107828777) (lf 14107828777)) (node (lf 101959) (lf 8458844703336520) (lf 101959) (lf 101959)) (node (lf 12674084653025352) (lf 23665860646) (lf 12674084653025352) (lf 12674084653025352))) (node (node (lf 22720877189) (lf 213919) (lf 22720877189) (lf 22720877189)) (node (lf 62740111) (lf 6766964731039768) (lf 62740111) (lf 62740111)) (node (lf 15187877449) (lf 29975148586) (lf 15187877449) (lf 15187877449)) (node (lf 15195757161) (lf 67230830) (lf 15195757161) (lf 15195757161))) (node (node (lf 7400970914441363) (lf 13765812719640) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25684176551) (lf 8457052359783454) (lf 25684176551) (lf 25684176551)) (node (lf 114327) (lf 17614501858312) (lf 114327) (lf 114327)) (node (lf 64869049) (lf 12117460672554) (lf 64869049) (lf 64869049))) (node (node (lf 49100427) (lf 25812572224) (lf 49100427) (lf 49100427)) (node (lf 17062196767) (lf 7261748993757238) (lf 17062196767) (lf 17062196767)) (node (lf 115297) (lf 12113434140684) (lf 115297) (lf 115297)) (node (lf 205711) (lf 34408003640) (lf 205711) (lf 205711)))) (node (node (node (lf 68101) (lf 215375) (lf 68101) (lf 68101)) (node (lf 31317117577) (lf 24465414198) (lf 31317117577) (lf 31317117577)) (node (lf 5911824443228325896) (lf 8953353282838624) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 8460291869348008) (lf 31988440106) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 44898955) (lf 26220194851) (lf 44898955) (lf 44898955)) (node (lf 46486161) (lf 7471889128649752) (lf 46486161) (lf 46486161)) (node (lf 32405562001) (lf 31197024316) (lf 32405562001) (lf 32405562001)) (node (lf 32409246417) (lf 6486041118662692) (lf 32409246417) (lf 32409246417))) (node (node (lf 55915157) (lf 13765120656926) (lf 55915157) (lf 55915157)) (node (lf 21449081638936) (lf 16513910216734) (lf 21449081638936) (lf 21449081638936)) (node (lf 59093705) (lf 17615844040712) (lf 59093705) (lf 59093705)) (node (lf 63091) (lf 15965762910250) (lf 63091) (lf 63091))) (node (node (lf 15281266963606) (lf 15420057501768) (lf 15281266963606) (lf 15281266963606)) (node (lf 66944699) (lf 8457468434743354) (lf 66944699) (lf 66944699)) (node (lf 6381115388755739682) (lf 17623898183692) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 202005) (lf 16381571008572) (lf 202005) (lf 202005)))) (node (node (node (lf 43326085) (lf 213345) (lf 43326085) (lf 43326085)) (node (lf 28598827) (lf 14182019800128) (lf 28598827) (lf 28598827)) (node (lf 20748875) (lf 108092) (lf 20748875) (lf 20748875)) (node (lf 29678157) (lf 31722100786) (lf 29678157) (lf 29678157))) (node (node (lf 27821153931) (lf 24470429750) (lf 27821153931) (lf 27821153931)) (node (lf 48064147) (lf 8950594840072216) (lf 48064147) (lf 48064147)) (node (lf 11967695381) (lf 9638996088840) (lf 11967695381) (lf 11967695381)) (node (lf 9023792654438608) (lf 16239836559396) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 48053911) (lf 14182428744744) (lf 48053911) (lf 48053911)) (node (lf 50688665) (lf 7471891276133416) (lf 50688665) (lf 50688665)) (node (lf 114397) (lf 8319473013542920) (lf 114397) (lf 114397)) (node (lf 26128998774844) (lf 8316179847344176) (lf 26128998774844) (lf 26128998774844))) (node (node (lf 60117669) (lf 16520374444110) (lf 60117669) (lf 60117669)) (node (lf 25954185905) (lf 8459667458015290) (lf 25954185905) (lf 25954185905)) (node (lf 117349) (lf 6486038165872654) (lf 117349) (lf 117349)) (node (lf 208165) (lf 17623912863812) (lf 208165) (lf 208165)))) (node (node (node (lf 52252295) (lf 197999) (lf 52252295) (lf 52252295)) (node (lf 28604941) (lf 14596215711822) (lf 28604941) (lf 28604941)) (node (lf 14918913551) (lf 29973575716) (lf 14918913551) (lf 14918913551)) (node (lf 12886153900119142) (lf 31993683006) (lf 12886153900119142) (lf 12886153900119142))) (node (node (lf 23794621065) (lf 30107574368) (lf 23794621065) (lf 23794621065)) (node (lf 24742807700) (lf 7259546749259806) (lf 24742807700) (lf 24742807700)) (node (lf 42519) (lf 5992631513925640) (lf 42519) (lf 42519)) (node (lf 33353331) (lf 8315216432485414) (lf 33353331) (lf 33353331))) (node (node (lf 14868143221908) (lf 16517144830006) (lf 14868143221908) (lf 14868143221908)) (node (lf 17205419660442) (lf 8951421621282856) (lf 17205419660442) (lf 17205419660442)) (node (lf 25475661) (lf 6203738284902412) (lf 25475661) (lf 25475661)) (node (lf 8989227831901374) (lf 8317829114798128) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 7661178405) (lf 13214578409496) (lf 7661178405) (lf 7661178405)) (node (lf 104131) (lf 8458431312731200) (lf 104131) (lf 104131)) (node (lf 62245541) (lf 17615847186452) (lf 62245541) (lf 62245541)) (lf 210231)))) (node (node (node (node (lf 83589) (lf 206149) (lf 83589) (lf 83589)) (node (lf 24874667685) (lf 12804409029672) (lf 24874667685) (lf 24874667685)) (node (lf 60658375) (lf 8953350061613128) (lf 60658375) (lf 60658375)) (node (lf 12674084653010984) (lf 31718955046) (lf 12674084653010984) (lf 12674084653010984))) (node (node (lf 27022140041) (lf 221565) (lf 27022140041) (lf 27022140041)) (node (lf 16380783056038) (lf 6556820569615384) (lf 16380783056038) (lf 16380783056038)) (node (lf 15192072781) (lf 16385210637354) (lf 15192072781) (lf 15192072781)) (node (lf 15195755057) (lf 6485353923890212) (lf 15195755057) (lf 15195755057))) (node (node (lf 18969802318852) (lf 14594741413912) (lf 18969802318852) (lf 18969802318852)) (node (lf 8668436978558118) (lf 7261196016713758) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 8670640303869078) (lf 7330049980126216) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 67490521) (lf 17615852953642) (lf 67490521) (lf 67490521))) (node (node (lf 29568346252) (lf 14594751899712) (lf 29568346252) (lf 29568346252)) (node (lf 25954186911) (lf 14592978753590) (lf 25954186911) (lf 25954186911)) (node (lf 24202299619408) (lf 17615845089292) (lf 24202299619408) (lf 24202299619408)) (node (lf 222127) (lf 8319479455993912) (lf 222127) (lf 222127)))) (node (node (node (lf 18092549) (lf 212309) (lf 18092549) (lf 18092549)) (node (lf 8175442375036068) (lf 16517139849270) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 28104298121) (lf 34418266120) (lf 28104298121) (lf 28104298121)) (node (lf 29152811) (lf 24742228016) (lf 29152811) (lf 29152811))) (node (node (lf 53302923) (lf 34142485539) (lf 53302923) (lf 53302923)) (node (lf 63267473) (lf 7050088977301528) (lf 63267473) (lf 63267473)) (node (lf 16522794081424) (lf 32807643196) (lf 16522794081424) (lf 16522794081424)) (node (lf 34557255377) (lf 8315628480913444) (lf 34557255377) (lf 34557255377))) (node (node (lf 77335) (lf 14594742986782) (lf 77335) (lf 77335)) (node (lf 94903) (lf 8953344424468510) (lf 94903) (lf 94903)) (node (lf 56988313) (lf 8175436989231112) (lf 56988313) (lf 56988313)) (node (lf 66975475) (lf 7331841249937450) (lf 66975475) (lf 66975475))) (node (node (lf 18979) (lf 17481623703619) (lf 18979) (lf 18979)) (node (lf 34275683999) (lf 7472855764734010) (lf 34275683999) (lf 34275683999)) (node (lf 117443) (lf 24733315086) (lf 117443) (lf 117443)) (node (lf 213273) (lf 16383181627452) (lf 213273) (lf 213273)))) (node (node (node (lf 51726981) (lf 220075) (lf 51726981) (lf 51726981)) (node (lf 16012813) (lf 17480554708032) (lf 16012813) (lf 16012813)) (node (lf 14651005509) (lf 58564688) (lf 14651005509) (lf 14651005509)) (node (lf 32274502884) (lf 31723673656) (lf 32274502884) (lf 32274502884))) (node (node (lf 27824824975) (lf 26221289530) (lf 27824824975) (lf 27824824975)) (node (lf 25146779283) (lf 16513104910360) (lf 25146779283) (lf 25146779283)) (node (lf 6128983214411523092) (lf 22047377416) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 64349875) (lf 8175853064191012) (lf 64349875) (lf 64349875))) (node (node (lf 3361483273) (lf 17480963652648) (lf 3361483273) (lf 3361483273)) (node (lf 8471737899) (lf 7261197358891048) (lf 8471737899) (lf 8471737899)) (node (lf 113307) (lf 22048425996) (lf 113307) (lf 113307)) (node (lf 13449173917023294) (lf 14317294483504) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 10351222039006754) (lf 17483252431956) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 25953923248) (lf 7261750335934528) (lf 25953923248) (lf 25953923248)) (node (lf 27576869) (lf 13488094214158) (lf 27576869) (lf 27576869)) (node (lf 204071) (lf 17623916009552) (lf 204071) (lf 204071)))) (node (node (node (lf 9808654857) (lf 213361) (lf 9808654857) (lf 9808654857)) (node (lf 62743211) (lf 16521166381140) (lf 62743211) (lf 62743211)) (node (lf 6020685853485730830) (lf 16247770109988) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34288819943) (lf 31189946436) (lf 34288819943) (lf 34288819943))) (node (node (lf 12114126772360) (lf 32250060867) (lf 12114126772360) (lf 12114126772360)) (node (lf 32797444244) (lf 7049402587835422) (lf 32797444244) (lf 32797444244)) (node (lf 60951) (lf 6696318960945160) (lf 60951) (lf 60951)) (node (lf 31247927) (lf 8174891259944998) (lf 31247927) (lf 31247927))) (node (node (lf 79387) (lf 13426116558906) (lf 79387) (lf 79387)) (node (lf 17070651) (lf 12806270252086) (lf 17070651) (lf 17070651)) (node (lf 47693) (lf 8314800625960972) (lf 47693) (lf 47693)) (node (lf 34560926433) (lf 8389847126954032) (lf 34560926433) (lf 34560926433))) (node (node (lf 6587436553) (lf 14588967954456) (lf 6587436553) (lf 6587436553)) (node (lf 13578312261) (lf 8951424842508352) (lf 13578312261) (lf 13578312261)) (node (lf 8601235784829092) (lf 23665336356) (lf 8601235784829092) (lf 8601235784829092)) (lf 201017)))) (node (node (node (node (lf 83591) (lf 221513) (lf 83591) (lf 83591)) (node (lf 23800925833) (lf 14178798574632) (lf 23800925833) (lf 23800925833)) (node (lf 8106588688450694) (lf 15421642156108) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 63296229) (lf 23935345706) (lf 63296229) (lf 63296229))) (node (node (lf 7048438653193348) (lf 215423) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 16380781481102) (lf 7260508016634904) (lf 16380781481102) (lf 16380781481102)) (node (lf 32401366729) (lf 15972895346736) (lf 32401366729) (lf 32401366729)) (node (lf 15195218481) (lf 17614509198372) (lf 15195218481) (lf 15195218481))) (node (node (lf 40184467) (lf 17480959458328) (lf 40184467) (lf 40184467)) (node (lf 8668436843023510) (lf 8950045889560606) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 23374361) (lf 17615038731272) (lf 23374361) (lf 23374361)) (node (lf 17625267687640) (lf 8175441552633898) (lf 17625267687640) (lf 17625267687640))) (node (node (lf 57747596) (lf 17480969944128) (lf 57747596) (lf 57747596)) (node (lf 34276212407) (lf 7895892329801782) (lf 34276212407) (lf 34276212407)) (node (lf 17622443342040) (lf 13487825778700) (lf 17622443342040) (lf 17622443342040)) (node (lf 206089) (lf 13494536666172) (lf 206089) (lf 206089)))) (node (node (node (lf 9710085) (lf 210263) (lf 9710085) (lf 9710085)) (node (lf 87595) (lf 25002285114) (lf 87595) (lf 87595)) (node (lf 31327621769) (lf 29967808526) (lf 31327621769) (lf 31327621769)) (node (lf 62248619) (lf 27963465776) (lf 62248619) (lf 62248619))) (node (node (lf 38083205) (lf 26212376600) (lf 38083205) (lf 38083205)) (node (lf 32397157009) (lf 7894513913724952) (lf 32397157009) (lf 32397157009)) (node (lf 42563) (lf 16248990390376) (lf 42563) (lf 42563)) (node (lf 32408720049) (lf 7331015810904100) (lf 32408720049) (lf 32408720049))) (node (node (lf 14433815) (lf 12529507520547) (lf 14433815) (lf 14433815)) (node (lf 48590489) (lf 12529513294888) (lf 48590489) (lf 48590489)) (node (lf 47643) (lf 14311925774344) (lf 47643) (lf 47643)) (node (lf 65918651) (lf 17620147937322) (lf 65918651) (lf 65918651))) (node (node (lf 84643) (lf 28496930892) (lf 84643) (lf 84643)) (node (lf 8740698681) (lf 14593515624506) (lf 8740698681) (lf 8740698681)) (node (lf 118435) (lf 67181582) (lf 118435) (lf 118435)) (node (lf 213279) (lf 34420609084) (lf 213279) (lf 213279)))) (node (node (node (lf 10231303) (lf 207203) (lf 10231303) (lf 10231303)) (node (lf 12864013) (lf 15420044132424) (lf 12864013) (lf 12864013)) (node (lf 5984585725245949964) (lf 62504558) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 62248164) (lf 54566972) (lf 62248164) (lf 62248164))) (node (node (lf 41754247) (lf 26881331267) (lf 41754247) (lf 41754247)) (node (lf 48588437) (lf 8458838260885528) (lf 48588437) (lf 48588437)) (node (lf 8600134121530516) (lf 24731742216) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 30722645) (lf 8177090014781476) (lf 30722645) (lf 30722645))) (node (node (lf 9857679021583380) (lf 13768365740086) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 5660817894048289818) (lf 8950047231737896) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 128723) (lf 24732790796) (lf 128723) (lf 128723)) (node (lf 34560931575) (lf 34405906480) (lf 34560931575) (lf 34560931575))) (node (node (lf 44387975) (lf 16522790363232) (lf 44387975) (lf 44387975)) (node (lf 17618139967664) (lf 8950600208781376) (lf 17618139967664) (lf 17618139967664)) (node (lf 30722629) (lf 17623898707982) (lf 30722629) (lf 30722629)) (lf 203051))) (node (node (node (lf 9293627408781830) (lf 199029) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 50160271) (lf 17486997159024) (lf 50160271) (lf 50160271)) (node (lf 8389164252632206) (lf 15348109172774) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 63299279) (lf 31729965136) (lf 63299279) (lf 63299279))) (node (node (lf 14317311564936) (lf 34142494846) (lf 14317311564936) (lf 14317311564936)) (node (lf 15986880051) (lf 7893827524258846) (lf 15986880051) (lf 15986880051)) (node (lf 111303) (lf 8596275067897864) (lf 111303) (lf 111303)) (node (lf 126647) (lf 8175441015762982) (lf 126647) (lf 126647))) (node (node (lf 81563) (lf 14182433463354) (lf 81563) (lf 81563)) (node (lf 8740697655) (lf 7050093003833398) (lf 8740697655) (lf 8740697655)) (node (lf 49759) (lf 8314938064915468) (lf 49759) (lf 49759)) (node (lf 67494593) (lf 17624176057392) (lf 67494593) (lf 67494593))) (node (node (lf 14103629321) (lf 11566116261918) (lf 14103629321) (lf 14103629321)) (node (lf 28641168005) (lf 14183076239432) (lf 28641168005) (lf 28641168005)) (node (lf 31247911) (lf 26349701156) (lf 31247911) (lf 31247911)) (lf 219451))))) (node (node (node (node (node (lf 5639) (lf 219457) (lf 5639) (lf 5639)) (node (lf 14107824677) (lf 21244188702) (lf 14107824677) (lf 14107824677)) (node (lf 15694935983236) (lf 8458432386473032) (lf 15694935983236) (lf 15694935983236)) (node (lf 8671741968485542) (lf 32792176676) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27017941639) (lf 201607) (lf 27017941639) (lf 27017941639)) (node (lf 62740135) (lf 8455127409114136) (lf 62740135) (lf 62740135)) (node (lf 13040393805) (lf 16385209588774) (lf 13040393805) (lf 13040393805)) (node (lf 66969295) (lf 32005741676) (lf 66969295) (lf 66969295))) (node (node (lf 39660179) (lf 13425302336536) (lf 39660179) (lf 39660179)) (node (lf 5588619561984091158) (lf 12803049026590) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108183) (lf 11425702497288) (lf 108183) (lf 108183)) (node (lf 64868023) (lf 8319477040074790) (lf 64868023) (lf 64868023))) (node (node (lf 41760395) (lf 17480968371258) (lf 41760395) (lf 41760395)) (node (lf 17062723103) (lf 8457467897872438) (lf 17062723103) (lf 17062723103)) (node (lf 114383) (lf 8174475453420556) (lf 114383) (lf 114383)) (node (lf 201987) (lf 15967641958456) (lf 201987) (lf 201987)))) (node (node (node (lf 83603) (lf 218445) (lf 83603) (lf 83603)) (node (lf 31319216805) (lf 12806288077878) (lf 31319216805) (lf 31319216805)) (node (lf 14112033289) (lf 8459670142369870) (lf 14112033289) (lf 14112033289)) (node (lf 63296169) (lf 27961892906) (lf 63296169) (lf 63296169))) (node (node (lf 11279883) (lf 42803267) (lf 11279883) (lf 11279883)) (node (lf 15183667753) (lf 6768201681630232) (lf 15183667753) (lf 15183667753)) (node (lf 32405562057) (lf 16385214307384) (lf 32405562057) (lf 32405562057)) (node (lf 12955628752379952) (lf 8174478674646052) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 78485) (lf 13425303909406) (lf 78485) (lf 78485)) (node (lf 8739115545) (lf 8458014432464926) (lf 8739115545) (lf 8739115545)) (node (lf 56994505) (lf 8174887233413128) (lf 56994505) (lf 56994505)) (node (lf 17624996098232) (lf 13079533877290) (lf 17624996098232) (lf 17624996098232))) (node (node (lf 10069198377858062) (lf 14595394670659) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 25684700831) (lf 7261199774810170) (lf 25684700831) (lf 25684700831)) (node (lf 58983) (lf 8317824282959884) (lf 58983) (lf 58983)) (node (lf 218387) (lf 14319978842172) (lf 218387) (lf 218387)))) (node (node (node (lf 43324037) (lf 218459) (lf 43324037) (lf 43324037)) (node (lf 12867109) (lf 17479749401658) (lf 12867109) (lf 12867109)) (node (lf 8177645701663880) (lf 55402544) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 61707947) (lf 67199024) (lf 61707947) (lf 61707947))) (node (node (lf 18564731638790) (lf 22586361384) (lf 18564731638790) (lf 18564731638790)) (node (lf 10774259140674578) (lf 7472851201331224) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 124627) (lf 34422242926) (lf 124627) (lf 124627)) (node (lf 34557252273) (lf 13491047004196) (lf 34557252273) (lf 34557252273))) (node (node (lf 41758355) (lf 13426111840296) (lf 41758355) (lf 41758355)) (node (lf 94889) (lf 6768203829113896) (lf 94889) (lf 94889)) (node (lf 38427) (lf 8175849306094600) (lf 38427) (lf 38427)) (node (lf 26129806186556) (lf 12668021796912) (lf 26129806186556) (lf 26129806186556))) (node (node (lf 10766853) (lf 34142485580) (lf 10766853) (lf 10766853)) (node (lf 21998972991536) (lf 7895892866672698) (lf 21998972991536) (lf 21998972991536)) (node (lf 124579) (lf 11701385712654) (lf 124579) (lf 124579)) (node (lf 199973) (lf 8390123883911230) (lf 199973) (lf 199973)))) (node (node (node (lf 39657095) (lf 204137) (lf 39657095) (lf 39657095)) (node (lf 16009741) (lf 30102569036) (lf 16009741) (lf 16009741)) (node (lf 14919441935) (lf 14523474927652) (lf 14919441935) (lf 14919441935)) (node (lf 17075330639) (lf 131132) (lf 17075330639) (lf 17075330639))) (node (node (lf 23794622093) (lf 27686640707) (lf 23794622093) (lf 23794622093)) (node (lf 64320165) (lf 6555859302240286) (lf 64320165) (lf 64320165)) (node (lf 45591) (lf 31711090696) (lf 45591) (lf 45591)) (node (lf 125653) (lf 17623904475172) (lf 125653) (lf 125653))) (node (node (lf 24870464137) (lf 14594749278262) (lf 24870464137) (lf 24870464137)) (node (lf 13081846043802) (lf 14591099705384) (lf 13081846043802) (lf 13081846043802)) (node (lf 8811378329097370) (lf 31712139276) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 9024756340341950) (lf 8176266991667248) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 8104935117636742) (lf 11565310955544) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 38467) (lf 17480549963840) (lf 38467) (lf 38467)) (node (lf 61196965) (lf 31714236436) (lf 61196965) (lf 61196965)) (lf 202035)))) (node (node (node (node (lf 69253) (lf 200005) (lf 69253) (lf 69253)) (node (lf 14105727497) (lf 16513918623774) (lf 14105727497) (lf 14105727497)) (node (lf 20746823) (lf 8951425916250184) (lf 20746823) (lf 20746823)) (node (lf 12674084653025320) (lf 24739606566) (lf 12674084653025320) (lf 12674084653025320))) (node (node (lf 27015844485) (lf 215421) (lf 27015844485) (lf 27015844485)) (node (lf 50155151) (lf 7048439709847576) (lf 50155151) (lf 50155151)) (node (lf 15192072783) (lf 15349989276714) (lf 15192072783) (lf 15192072783)) (node (lf 15195757137) (lf 67233908) (lf 15195757137) (lf 15195757137))) (node (node (lf 76309) (lf 13770107686936) (lf 76309) (lf 76309)) (node (lf 24878337687) (lf 8949633572697118) (lf 24878337687) (lf 24878337687)) (node (lf 126663) (lf 6485625043702792) (lf 126663) (lf 126663)) (node (lf 67496681) (lf 6697148158074922) (lf 67496681) (lf 67496681))) (node (node (lf 40708749) (lf 26222827584) (lf 40708749) (lf 40708749)) (node (lf 17062194719) (lf 7895067696074806) (lf 17062194719) (lf 17062194719)) (node (lf 12391577405141072) (lf 7330462833860620) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 206083) (lf 8316593237949496) (lf 206083) (lf 206083)))) (node (node (node (lf 3412485) (lf 216399) (lf 3412485) (lf 3412485)) (node (lf 24876765833) (lf 14180677622838) (lf 24876765833) (lf 24876765833)) (node (lf 5912387943877872648) (lf 58527752) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 120427) (lf 32793749546) (lf 120427) (lf 120427))) (node (node (lf 53287563) (lf 26221245475) (lf 53287563) (lf 53287563)) (node (lf 63267497) (lf 7894101596861464) (lf 63267497) (lf 63267497)) (node (lf 16522794081480) (lf 31703737916) (lf 16522794081480) (lf 16522794081480)) (node (lf 32409246385) (lf 12116655366180) (lf 32409246385) (lf 32409246385))) (node (node (lf 76421) (lf 13770109259806) (lf 76421) (lf 76421)) (node (lf 50688695) (lf 8458426749328414) (lf 50688695) (lf 50688695)) (node (lf 115417) (lf 12662653087752) (lf 115417) (lf 115417)) (node (lf 63083) (lf 16240641865770) (lf 63083) (lf 63083))) (node (node (lf 15281266963598) (lf 16519569137736) (lf 15281266963598) (lf 15281266963598)) (node (lf 34275686047) (lf 8950049647657018) (lf 34275686047) (lf 34275686047)) (node (lf 118501) (lf 22048950286) (lf 118501) (lf 118501)) (node (lf 205077) (lf 34411153468) (lf 205077) (lf 205077)))) (node (node (node (lf 51714693) (lf 215393) (lf 51714693) (lf 51714693)) (node (lf 16012837) (lf 14594336663616) (lf 16012837) (lf 16012837)) (node (lf 54367883) (lf 114236) (lf 54367883) (lf 54367883)) (node (lf 57965) (lf 48265272) (lf 57965) (lf 57965))) (node (node (lf 21378702983) (lf 24465409590) (lf 21378702983) (lf 21378702983)) (node (lf 63794867) (lf 14176633788440) (lf 63794867) (lf 63794867)) (node (lf 15725791765) (lf 8313150821636104) (lf 15725791765) (lf 15725791765)) (node (lf 8495820645179568) (lf 16377276037156) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 48049799) (lf 14594745608232) (lf 48049799) (lf 48049799)) (node (lf 48583321) (lf 7894103744345128) (lf 48583321) (lf 48583321)) (node (lf 113363) (lf 17623360262152) (lf 113363) (lf 113363)) (node (lf 130687) (lf 8386548592046128) (lf 130687) (lf 130687))) (node (node (lf 60115589) (lf 17482447125582) (lf 60115589) (lf 60115589)) (node (lf 34544647865) (lf 8952248670928954) (lf 34544647865) (lf 34544647865)) (node (lf 28627557) (lf 17615845613582) (lf 28627557) (lf 28627557)) (node (lf 197927) (lf 8319482677219408) (lf 197927) (lf 197927)))) (node (node (node (lf 6977933276680327) (lf 205711) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 46487207) (lf 15420849438798) (lf 46487207) (lf 46487207)) (node (lf 6020685853485732934) (lf 15349987703844) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 12885191691914318) (lf 32798992446) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 28089588361) (lf 30102569027) (lf 28089588361) (lf 28089588361)) (node (lf 32797451428) (lf 8948396622106654) (lf 32797451428) (lf 32797451428)) (node (lf 48663) (lf 6203737748031496) (lf 48663) (lf 48663)) (node (lf 31254071) (lf 17615046595622) (lf 31254071) (lf 31254071))) (node (node (lf 7612489329617032) (lf 16518894641206) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 17205014647962) (lf 8459665042096168) (lf 17205014647962) (lf 17205014647962)) (node (lf 49757) (lf 6485213263710220) (lf 49757) (lf 49757)) (node (lf 67501809) (lf 8388197859500080) (lf 67501809) (lf 67501809))) (node (node (lf 5513169417) (lf 13764334227480) (lf 5513169417) (lf 5513169417)) (node (lf 100933) (lf 8951012525644864) (lf 100933) (lf 100933)) (node (lf 64342725) (lf 34398566420) (lf 64342725) (lf 64342725)) (lf 214327)))) (node (node (node (node (lf 99973) (lf 209221) (lf 99973) (lf 99973)) (node (lf 22726658697) (lf 13216725893160) (lf 22726658697) (lf 22726658697)) (node (lf 52792967) (lf 14596199980108) (lf 52792967) (lf 52792967)) (node (lf 12674084652486696) (lf 32792700966) (lf 12674084652486696) (lf 12674084652486696))) (node (node (lf 27022144137) (lf 210303) (lf 27022144137) (lf 27022144137)) (node (lf 16378902432910) (lf 6767926803721240) (lf 16378902432910) (lf 16378902432910)) (node (lf 15192072777) (lf 34418283562) (lf 15192072777) (lf 15192072777)) (node (lf 15195742769) (lf 11429460593700) (lf 15195742769) (lf 15195742769))) (node (node (lf 9716662359303172) (lf 15419375140888) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 8668436978558102) (lf 7472302250819614) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 111193) (lf 8174474916549640) (lf 111193) (lf 111193)) (node (lf 67490489) (lf 12667216490538) (lf 67490489) (lf 67490489))) (node (node (lf 57750676) (lf 15419385626688) (lf 57750676) (lf 57750676)) (node (lf 34276212411) (lf 16517131442230) (lf 34276212411) (lf 34276212411)) (node (lf 24202299617360) (lf 12663189958668) (lf 24202299617360) (lf 24202299617360)) (node (lf 198921) (lf 17623372845112) (lf 198921) (lf 198921)))) (node (node (node (lf 5511685) (lf 214357) (lf 5511685) (lf 5511685)) (node (lf 8174891678910600) (lf 17479212530742) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 31327621829) (lf 58529804) (lf 31327621829) (lf 31327621829)) (node (lf 62773995) (lf 46168112) (lf 62773995) (lf 62773995))) (node (node (lf 7118946179815563) (lf 20438861336) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 25950507665) (lf 13214560583704) (lf 25950507665) (lf 25950507665)) (node (lf 8459670569717904) (lf 67216956) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 34557255345) (lf 17615851380772) (lf 34557255345) (lf 34557255345))) (node (node (lf 8139287) (lf 15419376713758) (lf 8139287) (lf 8139287)) (node (lf 50688695) (lf 6556822717099048) (lf 50688695) (lf 50688695)) (node (lf 111257) (lf 8316174478635016) (lf 111257) (lf 111257)) (node (lf 66975467) (lf 8176266186360874) (lf 66975467) (lf 66975467))) (node (node (lf 20003) (lf 17481641819208) (lf 20003) (lf 20003)) (node (lf 66944671) (lf 7895068232945722) (lf 66944671) (lf 66944671)) (node (lf 117411) (lf 37255182) (lf 117411) (lf 117411)) (node (lf 214297) (lf 34414305340) (lf 214297) (lf 214297)))) (node (node (node (lf 69127) (lf 221537) (lf 69127) (lf 69127)) (node (lf 28604971) (lf 26881333320) (lf 28604971) (lf 28604971)) (node (lf 10891856397) (lf 60931688) (lf 10891856397) (lf 10891856397)) (node (lf 32274502884) (lf 31992110136) (lf 32274502884) (lf 32274502884))) (node (node (lf 54338191) (lf 25812607040) (lf 54338191) (lf 54338191)) (node (lf 32664022707) (lf 17475181254680) (lf 32664022707) (lf 32664022707)) (node (lf 32939281045) (lf 22315813896) (lf 32939281045) (lf 32939281045)) (node (lf 8813030826419378) (lf 7331840444631076) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 7656974857) (lf 13425310200886) (lf 7656974857) (lf 7656974857)) (node (lf 8202774059) (lf 7472303592996904) (lf 8202774059) (lf 8202774059)) (node (lf 114379) (lf 22316862476) (lf 114379) (lf 114379)) (node (lf 13449173914926142) (lf 15966568216624) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 10351220159693830) (lf 16522768597027) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 17618139967664) (lf 7472856570040384) (lf 17618139967664) (lf 17618139967664)) (node (lf 30726757) (lf 16236883769358) (lf 30726757) (lf 30726757)) (node (lf 207143) (lf 8390129521055848) (lf 207143) (lf 207143)))) (node (node (node (lf 9291426234108932) (lf 216433) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 50160295) (lf 17483239062612) (lf 50160295) (lf 50160295)) (node (lf 6020685853350202382) (lf 16385209064484) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 63299303) (lf 31726819396) (lf 63299303) (lf 63299303))) (node (node (lf 14313150027912) (lf 32263446640) (lf 14313150027912) (lf 14313150027912)) (node (lf 93751) (lf 12528171117598) (lf 93751) (lf 93751)) (node (lf 6165082517612825622) (lf 6907425195051016) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 126707) (lf 17615851905062) (lf 126707) (lf 126707))) (node (node (lf 8140307) (lf 13768902611002) (lf 8140307) (lf 8140307)) (node (lf 31291) (lf 7894105623393334) (lf 31291) (lf 31291)) (node (lf 59095765) (lf 17614234470412) (lf 59095765) (lf 59095765)) (node (lf 34560926401) (lf 17623370747952) (lf 34560926401) (lf 34560926401))) (node (node (lf 14105727527) (lf 15413601681432) (lf 14105727527) (lf 14105727527)) (node (lf 5840188786643076100) (lf 8459668263321664) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 29151847) (lf 24739082276) (lf 29151847) (lf 29151847)) (lf 205113)))) (node (node (node (node (lf 99975) (lf 211277) (lf 99975) (lf 99975)) (node (lf 24874667657) (lf 14591115438120) (lf 24874667657) (lf 24874667657)) (node (lf 102985) (lf 16521157978188) (lf 102985) (lf 102985)) (node (lf 32407669417) (lf 24740655146) (lf 32407669417) (lf 32407669417))) (node (node (lf 7048439726935172) (lf 217471) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 90673) (lf 7471614250740760) (lf 90673) (lf 90673)) (node (lf 28105872017) (lf 16246162642992) (lf 28105872017) (lf 28105872017)) (node (lf 15194169905) (lf 6204153822991396) (lf 15194169905) (lf 15194169905))) (node (node (lf 40184467) (lf 13422887981086) (lf 40184467) (lf 40184467)) (node (lf 94777) (lf 13765121708062) (lf 94777) (lf 94777)) (node (lf 25473609) (lf 6486037360566280) (lf 25473609) (lf 25473609)) (node (lf 17625267687608) (lf 8316179042037802) (lf 17625267687608) (lf 17625267687608))) (node (node (lf 81439) (lf 26894702664) (lf 81439) (lf 81439)) (node (lf 50691743) (lf 8459666921144374) (lf 50691743) (lf 50691743)) (node (lf 17622443342032) (lf 14312462645260) (lf 17622443342032) (lf 17622443342032)) (node (lf 208137) (lf 14319173532732) (lf 208137) (lf 208137)))) (node (node (node (lf 18098693) (lf 214359) (lf 18098693) (lf 18098693)) (node (lf 10492234942923786) (lf 14181214493754) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 8177645701663940) (lf 58542116) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 65920747) (lf 31184703536) (lf 65920747) (lf 65920747))) (node (node (lf 19364385924) (lf 21244167710) (lf 19364385924) (lf 19364385924)) (node (lf 16518490706064) (lf 8457463871340568) (lf 16518490706064) (lf 16518490706064)) (node (lf 58963) (lf 16386432490600) (lf 58963) (lf 58963)) (node (lf 34557254353) (lf 8175440747327524) (lf 34557254353) (lf 34557254353))) (node (node (lf 40185491) (lf 12529536101416) (lf 40185491) (lf 40185491)) (node (lf 50688681) (lf 7260510164118568) (lf 50688681) (lf 50688681)) (node (lf 42571) (lf 15961199507464) (lf 42571) (lf 42571)) (node (lf 17488499299514) (lf 8319477576945706) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 85667) (lf 28476217411) (lf 85667) (lf 85667)) (node (lf 8740698673) (lf 15418152491066) (lf 8740698673) (lf 8740698673)) (node (lf 124651) (lf 5992632319232014) (lf 124651) (lf 124651)) (node (lf 215327) (lf 34421659708) (lf 215327) (lf 215327)))) (node (node (node (lf 37556871) (lf 209251) (lf 37556871) (lf 37556871)) (node (lf 28598821) (lf 16519555768392) (lf 28598821) (lf 28598821)) (node (lf 5984586550283113484) (lf 131295) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 63036132) (lf 60870716) (lf 63036132) (lf 63036132))) (node (node (lf 54337159) (lf 26894737480) (lf 54337159) (lf 54337159)) (node (lf 47008405) (lf 8459662894612504) (lf 47008405) (lf 47008405)) (node (lf 8599858840176788) (lf 35682312) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 25579378755668) (lf 8317827504185380) (lf 25579378755668) (lf 25579378755668))) (node (node (lf 9857679021583368) (lf 13770115551286) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 25684698795) (lf 13766463885352) (lf 25684698795) (lf 25684698795)) (node (lf 108187) (lf 36730892) (lf 108187) (lf 108187)) (node (lf 34560925375) (lf 7331429738380336) (lf 34560925375) (lf 34560925375))) (node (node (lf 60641959) (lf 17484863044704) (lf 60641959) (lf 60641959)) (node (lf 34410426544) (lf 14182002497600) (lf 34410426544) (lf 34410426544)) (node (lf 26511909) (lf 22050523156) (lf 26511909) (lf 26511909)) (lf 207147))) (node (node (node (lf 9293627408781828) (lf 205173) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 62750385) (lf 6414433812757528) (lf 62750385) (lf 62750385)) (node (lf 8389164252630158) (lf 28363487270) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 66969323) (lf 31998401616) (lf 66969323) (lf 66969323))) (node (node (lf 14317311563912) (lf 13421544225816) (lf 14317311563912) (lf 14317311563912)) (node (lf 8470687271) (lf 8456777481874462) (lf 8470687271) (lf 8470687271)) (node (lf 126681) (lf 17614233421832) (lf 126681) (lf 126681)) (node (lf 66973427) (lf 8316178505166886) (lf 66973427) (lf 66973427))) (node (node (lf 79507) (lf 14593536337978) (lf 79507) (lf 79507)) (node (lf 8740697631) (lf 13218587115574) (lf 8740697631) (lf 8740697631)) (node (lf 48719) (lf 17614502906892) (lf 48719) (lf 48719)) (node (lf 67486401) (lf 17624981366832) (lf 67486401) (lf 67486401))) (node (node (lf 7663276581) (lf 12528188943390) (lf 7663276581) (lf 7663276581)) (node (lf 30788651653) (lf 14595394672712) (lf 30788651653) (lf 30788651653)) (node (lf 62771943) (lf 27960320036) (lf 62771943) (lf 62771943)) (lf 209815))))) (node (node (node (node (node (lf 34311) (lf 220481) (lf 34311) (lf 34311)) (node (lf 14103628297) (lf 14177456397342) (lf 14103628297) (lf 14103628297)) (node (lf 8036632260609156) (lf 8951013599386696) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 119401) (lf 67192868) (lf 119401) (lf 119401))) (node (node (lf 27022135943) (lf 211325) (lf 27022135943) (lf 27022135943)) (node (lf 50157199) (lf 6415121007530008) (lf 50157199) (lf 50157199)) (node (lf 15187877453) (lf 34418281510) (lf 15187877453) (lf 15187877453)) (node (lf 8953355324476622) (lf 32811051116) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 47000211) (lf 13216056901656) (lf 47000211) (lf 47000211)) (node (lf 5588619561984085014) (lf 7471889933956126) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 114375) (lf 8174200038640648) (lf 114375) (lf 114375)) (node (lf 67497705) (lf 17623904999462) (lf 67497705) (lf 67497705))) (node (node (lf 49102491) (lf 13769707917376) (lf 49102491) (lf 49102491)) (node (lf 8471211551) (lf 8950049110786102) (lf 8471211551) (lf 8471211551)) (node (lf 130783) (lf 8315212942824460) (lf 130783) (lf 130783)) (node (lf 203659) (lf 16242520913976) (lf 203659) (lf 203659)))) (node (node (node (lf 99987) (lf 210255) (lf 99987) (lf 99987)) (node (lf 24874666633) (lf 13218604941366) (lf 24874666633) (lf 24874666633)) (node (lf 14114132489) (lf 8459670947676244) (lf 14114132489) (lf 14114132489)) (node (lf 32407655081) (lf 31183130666) (lf 32407655081) (lf 32407655081))) (node (node (lf 37558923) (lf 26213893662) (lf 37558923) (lf 37558923)) (node (lf 20905770115624) (lf 7049676660438040) (lf 20905770115624) (lf 20905770115624)) (node (lf 30253879953) (lf 29980392508) (lf 30253879953) (lf 30253879953)) (node (lf 32409246441) (lf 8315216164049956) (lf 32409246441) (lf 32409246441))) (node (node (lf 55915157) (lf 13426109218846) (lf 55915157) (lf 55915157)) (node (lf 21449081646120) (lf 8950595645378590) (lf 21449081646120) (lf 21449081646120)) (node (lf 111317) (lf 8315624722817032) (lf 111317) (lf 111317)) (node (lf 128635) (lf 13491852310570) (lf 128635) (lf 128635))) (node (node (lf 10069198377856014) (lf 14595423774792) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 34275686071) (lf 7472306008916026) (lf 34275686071) (lf 34275686071)) (node (lf 52803) (lf 17620140072972) (lf 52803) (lf 52803)) (node (lf 198933) (lf 15969252575292) (lf 198933) (lf 198933)))) (node (node (node (lf 51712645) (lf 207763) (lf 51712645) (lf 51712645)) (node (lf 16015915) (lf 13769702936640) (lf 16015915) (lf 16015915)) (node (lf 8177645701662856) (lf 58548272) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 8812479994762410) (lf 46692402) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 21378702987) (lf 26216570920) (lf 21378702987) (lf 21378702987)) (node (lf 10774259677545490) (lf 7895063669542936) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 108179) (lf 34423815796) (lf 108179) (lf 108179)) (node (lf 32407659185) (lf 14315683870756) (lf 32407659185) (lf 32407659185))) (node (node (lf 48049811) (lf 13770111881256) (lf 48049811) (lf 48049811)) (node (lf 94873) (lf 7049678807921704) (lf 94873) (lf 94873)) (node (lf 63003) (lf 7331836686534664) (lf 63003) (lf 63003)) (node (lf 26129806178364) (lf 7331017421516848) (lf 26129806178364) (lf 26129806178364))) (node (node (lf 10280713976038404) (lf 14596229081166) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 21998972989488) (lf 8458842824288314) (lf 21998972989488) (lf 21998972989488)) (node (lf 100003) (lf 8315213211259918) (lf 100003) (lf 100003)) (node (lf 204069) (lf 17623911290942) (lf 204069) (lf 204069)))) (node (node (node (lf 52240007) (lf 207209) (lf 52240007) (lf 52240007)) (node (lf 28604965) (lf 32250060876) (lf 28604965) (lf 28604965)) (node (lf 10622897679) (lf 15348108648484) (lf 10622897679) (lf 10622897679)) (node (lf 17074804303) (lf 31188373566) (lf 17074804303) (lf 17074804303))) (node (node (lf 28089589389) (lf 28496961620) (lf 28089589389) (lf 28089589389)) (node (lf 64320149) (lf 6766965536346142) (lf 64320149) (lf 64320149)) (node (lf 42567) (lf 67178504) (lf 42567) (lf 42567)) (node (lf 64342741) (lf 17624172911652) (lf 64342741) (lf 64342741))) (node (node (lf 12664958429320) (lf 15417633194038) (lf 12664958429320) (lf 12664958429320)) (node (lf 17205419664554) (lf 7473265665678376) (lf 17205419664554) (lf 17205419664554)) (node (lf 113245) (lf 5851894561392652) (lf 113245) (lf 113245)) (node (lf 9024756338244798) (lf 17618538891312) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 86569) (lf 12527383637016) (lf 86569) (lf 86569)) (node (lf 101059) (lf 7473268886903872) (lf 101059) (lf 101059)) (node (lf 64346853) (lf 67184660) (lf 64346853) (lf 64346853)) (lf 205107)))) (node (node (node (node (lf 71301) (lf 202053) (lf 71301) (lf 71301)) (node (lf 14107824649) (lf 17475991305246) (lf 14107824649) (lf 14107824649)) (node (lf 27041351) (lf 8459669337063496) (lf 27041351) (lf 27041351)) (node (lf 6489131342348980264) (lf 43546662) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 22722978441) (lf 217469) (lf 22722978441) (lf 22722978441)) (node (lf 62750375) (lf 7259545943953432) (lf 62750375) (lf 62750375)) (node (lf 13040392777) (lf 15352405205034) (lf 13040392777) (lf 13040392777)) (node (lf 15195757105) (lf 5992772710976548) (lf 15195757105) (lf 15195757105))) (node (node (lf 11415071251) (lf 26212341784) (lf 11415071251) (lf 11415071251)) (node (lf 33200369319) (lf 7050089782607902) (lf 33200369319) (lf 33200369319)) (node (lf 102039) (lf 11700580406280) (lf 102039) (lf 102039)) (node (lf 67496665) (lf 8174891796815914) (lf 67496665) (lf 67496665))) (node (node (lf 58010253) (lf 14182024780864) (lf 58010253) (lf 58010253)) (node (lf 25954186935) (lf 8950598866604086) (lf 25954186935) (lf 25954186935)) (node (lf 12391577405141072) (lf 8174887770284044) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 207763) (lf 8317005554812984) (lf 207763) (lf 207763)))) (node (node (node (lf 5509637) (lf 203089) (lf 5509637) (lf 5509637)) (node (lf 31321318057) (lf 14592994486326) (lf 31321318057) (lf 31321318057)) (node (lf 5912387943877871624) (lf 29966235656) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29153899) (lf 67195946) (lf 29153899) (lf 29153899))) (node (node (lf 44899979) (lf 27700010019) (lf 44899979) (lf 44899979)) (node (lf 50684561) (lf 8457051554477080) (lf 50684561) (lf 50684561)) (node (lf 15421268398224) (lf 31730751548) (lf 15421268398224) (lf 15421268398224)) (node (lf 34557255401) (lf 7330466055086116) (lf 34557255401) (lf 34557255401))) (node (node (lf 55913093) (lf 26213914654) (lf 55913093) (lf 55913093)) (node (lf 48590505) (lf 8458839066191902) (lf 48590505) (lf 48590505)) (node (lf 59093657) (lf 6697693350490120) (lf 59093657) (lf 59093657)) (node (lf 63035) (lf 34404333610) (lf 63035) (lf 63035))) (node (node (lf 15281266961550) (lf 17481623703587) (lf 15281266961550) (lf 15281266961550)) (node (lf 50163359) (lf 13768879804474) (lf 50163359) (lf 50163359)) (node (lf 120549) (lf 22854259726) (lf 120549) (lf 120549)) (node (lf 206101) (lf 15970863194172) (lf 206101) (lf 206101)))) (node (node (node (lf 43330181) (lf 217441) (lf 43330181) (lf 43330181)) (node (lf 11291149) (lf 15418970390592) (lf 11291149) (lf 11291149)) (node (lf 16108059722890) (lf 58555454) (lf 16108059722890) (lf 16108059722890)) (node (lf 29678157) (lf 25549634616) (lf 29678157) (lf 29678157))) (node (node (lf 38084231) (lf 26220240950) (lf 38084231) (lf 38084231)) (node (lf 49112723) (lf 14588952221720) (lf 49112723) (lf 49112723)) (node (lf 6128983214411523140) (lf 5991119685426184) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 9023792653377712) (lf 16789594470436) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 6414433838244998) (lf 15419379335208) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 95803) (lf 8949634914874408) (lf 95803) (lf 95803)) (node (lf 113355) (lf 8390116636153864) (lf 113355) (lf 113355)) (node (lf 17076903487) (lf 13080339183664) (lf 17076903487) (lf 17076903487))) (node (node (lf 15690632610948) (lf 15421668114516) (lf 15690632610948) (lf 15690632610948)) (node (lf 34544647857) (lf 8953348182564922) (lf 34544647857) (lf 34544647857)) (node (lf 30724709) (lf 12663458394126) (lf 30724709) (lf 30724709)) (node (lf 200999) (lf 8389851421921360) (lf 200999) (lf 200999)))) (node (node (node (lf 70153) (lf 209263) (lf 70153) (lf 70153)) (node (lf 50160299) (lf 16520361074766) (lf 50160299) (lf 50160299)) (node (lf 6020121941324106766) (lf 15972892200996) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34288819947) (lf 67206206) (lf 34288819947) (lf 34288819947))) (node (node (lf 28097979021) (lf 30115962976) (lf 28097979021) (lf 28097979021)) (node (lf 32797451412) (lf 6556821374921758) (lf 32797451412) (lf 32797451412)) (node (lf 60999) (lf 6485212726839304) (lf 60999) (lf 60999)) (node (lf 33353319) (lf 6486041387098150) (lf 33353319) (lf 33353319))) (node (node (lf 14868143221896) (lf 17480967322678) (lf 14868143221896) (lf 14868143221896)) (node (lf 8809174868251802) (lf 8952246255009832) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 24422989) (lf 11288800413708) (lf 24422989) (lf 24422989)) (node (lf 67501793) (lf 17620149510192) (lf 67501793) (lf 67501793))) (node (node (lf 14103629349) (lf 20438882328) (lf 14103629349) (lf 14103629349)) (node (lf 11428729413) (lf 7895893671979072) (lf 11428729413) (lf 11428729413)) (node (lf 64342693) (lf 22323153956) (lf 64342693) (lf 64342693)) (lf 219447)))) (node (node (node (node (lf 71303) (lf 213321) (lf 71303) (lf 71303)) (node (lf 31317118629) (lf 13766481711144) (lf 31317118629) (lf 31317118629)) (node (lf 60661447) (lf 15420836846668) (lf 60661447) (lf 60661447)) (node (lf 63296231) (lf 67193894) (lf 63296231) (lf 63296231))) (node (node (lf 5921439234722948) (lf 211867) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 16380783056014) (lf 7049401782529048) (lf 16380783056014) (lf 16380783056014)) (node (lf 11829656495364168) (lf 28366108720) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 15195230801) (lf 8174203796737060) (lf 15195230801) (lf 15195230801))) (node (node (lf 18977855382532) (lf 16514591809560) (lf 18977855382532) (lf 18977855382532)) (node (lf 8668024526163094) (lf 7894514719031326) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 25473621) (lf 8315212405953544) (lf 25473621) (lf 25473621)) (node (lf 67482297) (lf 6908804147998762) (lf 67482297) (lf 67482297))) (node (node (lf 57750668) (lf 16518487007296) (lf 57750668) (lf 57750668)) (node (lf 50691767) (lf 7473267544726582) (lf 50691767) (lf 50691767)) (node (lf 9022690991124688) (lf 8175437526102028) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 200969) (lf 8390123078604856) (lf 200969) (lf 200969)))) (node (node (node (lf 9705989) (lf 217429) (lf 9705989) (lf 9705989)) (node (lf 8175442375036040) (lf 13219141812282) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 29178038921) (lf 15347297571854) (lf 29178038921) (lf 29178038921)) (node (lf 65919723) (lf 25547537456) (lf 65919723) (lf 65919723))) (node (node (lf 72205) (lf 21917409304) (lf 72205) (lf 72205)) (node (lf 32397157033) (lf 7261195211407384) (lf 32397157033) (lf 32397157033)) (node (lf 16522794078352) (lf 67223100) (lf 16522794078352) (lf 16522794078352)) (node (lf 34557254377) (lf 12666411184164) (lf 34557254377) (lf 34557254377))) (node (node (lf 14430743) (lf 16518888349726) (lf 14430743) (lf 14430743)) (node (lf 24878338713) (lf 6767928951204904) (lf 24878338713) (lf 24878338713)) (node (lf 47691) (lf 17616917786632) (lf 47691) (lf 47691)) (node (lf 66975419) (lf 8177090820087850) (lf 66975419) (lf 66975419))) (node (node (lf 22051) (lf 27700010060) (lf 22051) (lf 22051)) (node (lf 8950050334534814) (lf 8458018190561338) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 120551) (lf 31712663566) (lf 120551) (lf 120551)) (node (lf 220441) (lf 16248963387452) (lf 220441) (lf 220441)))) (node (node (node (lf 3936775) (lf 197987) (lf 3936775) (lf 3936775)) (node (lf 28595725) (lf 14183093541960) (lf 28595725) (lf 28595725)) (node (lf 5984586550283113540) (lf 61974124) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 32274502884) (lf 49839164) (lf 32274502884) (lf 32274502884))) (node (node (lf 41754251) (lf 25807586880) (lf 41754251) (lf 41754251)) (node (lf 8527424342803602) (lf 8458425944022040) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 8600134121530564) (lf 22852686856) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 125557) (lf 8176265381054500) (lf 125557) (lf 125557))) (node (node (lf 9855475836790792) (lf 13218609922102) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 8471209515) (lf 7894516061208616) (lf 8471209515) (lf 8471209515)) (node (lf 128735) (lf 22853735436) (lf 128735) (lf 128735)) (node (lf 13449173378055230) (lf 16241447172144) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 5299825683971458054) (lf 16522781974624) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 34410429624) (lf 7895069038252096) (lf 34410429624) (lf 34410429624)) (node (lf 28625477) (lf 34396993550) (lf 28625477) (lf 28625477)) (node (lf 208167) (lf 17623922301032) (lf 208167) (lf 208167)))) (node (node (node (lf 9293627404848132) (lf 218023) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 46485135) (lf 16522776993888) (lf 46485135) (lf 46485135)) (node (lf 8389164252632262) (lf 16795915315236) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34288819919) (lf 67209284) (lf 34288819919) (lf 34288819919))) (node (node (lf 7330463521249416) (lf 34134106238) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 8470687283) (lf 7260508821941278) (lf 8470687283) (lf 8470687283)) (node (lf 111315) (lf 8174062599686152) (lf 111315) (lf 111315)) (node (lf 130807) (lf 12666679619622) (lf 130807) (lf 130807))) (node (node (lf 8140299) (lf 13770116599866) (lf 8140299) (lf 8140299)) (node (lf 33341) (lf 8457055581008950) (lf 33341) (lf 33341)) (node (lf 115421) (lf 5992769489751052) (lf 115421) (lf 115421)) (node (lf 34560918209) (lf 8390122004863024) (lf 34560918209) (lf 34560918209))) (node (node (lf 7661178377) (lf 16513113317400) (lf 7661178377) (lf 7661178377)) (node (lf 5840189336398889988) (lf 8952249476235328) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 27577895) (lf 43022372) (lf 27577895) (lf 27577895)) (lf 210235)))) (node (node (node (node (lf 75403) (lf 212301) (lf 75403) (lf 75403)) (node (lf 31321313959) (lf 15415749165096) (lf 31321313959) (lf 31321313959)) (node (lf 9816541705) (lf 17483234322508) (lf 9816541705) (lf 9816541705)) (node (lf 61197001) (lf 44595242) (lf 61197001) (lf 61197001))) (node (node (lf 7048439728771718) (lf 219519) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 17064489) (lf 7893826718952472) (lf 17064489) (lf 17064489)) (node (lf 32405562063) (lf 16247773255728) (lf 32405562063) (lf 32405562063)) (node (lf 12955629021876304) (lf 6485628801799204) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 76435) (lf 12528863702046) (lf 76435) (lf 76435)) (node (lf 8739122729) (lf 7261745772531742) (lf 8739122729) (lf 8739122729)) (node (lf 25473561) (lf 12112897269768) (lf 25473561) (lf 25473561)) (node (lf 17625267679416) (lf 8386547786739754) (lf 17625267679416) (lf 17625267679416))) (node (node (lf 8463857167) (lf 14183098522696) (lf 8463857167) (lf 8463857167)) (node (lf 66945727) (lf 8952248134058038) (lf 66945727) (lf 66945727)) (node (lf 17622443339984) (lf 15961736378380) (lf 17622443339984) (lf 17622443339984)) (node (lf 203023) (lf 16243326221372) (lf 203023) (lf 203023)))) (node (node (node (lf 18106885) (lf 218455) (lf 18106885) (lf 18106885)) (node (lf 49108619) (lf 14593531357242) (lf 49108619) (lf 49108619)) (node (lf 7614145052117128) (lf 58543142) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62772939) (lf 31721576496) (lf 62772939) (lf 62772939))) (node (node (lf 73231) (lf 21918982174) (lf 73231) (lf 73231)) (node (lf 91699) (lf 8950045084254232) (lf 91699) (lf 91699)) (node (lf 42515) (lf 34420670056) (lf 42515) (lf 42515)) (node (lf 34557254321) (lf 8316178236731428) (lf 34557254321) (lf 34557254321))) (node (node (lf 41759383) (lf 12529510935592) (lf 41759383) (lf 41759383)) (node (lf 50688665) (lf 7471616398224424) (lf 50688665) (lf 50688665)) (node (lf 63059) (lf 16236078462984) (lf 63059) (lf 63059)) (node (lf 32303725) (lf 17623369175082) (lf 32303725) (lf 32303725))) (node (node (lf 87715) (lf 28505319500) (lf 87715) (lf 87715)) (node (lf 8740696625) (lf 16517668313146) (lf 8740696625) (lf 8740696625)) (node (lf 120515) (lf 11289068849166) (lf 120515) (lf 120515)) (node (lf 218399) (lf 34422185020) (lf 218399) (lf 218399)))) (node (node (node (lf 39654023) (lf 199017) (lf 39654023) (lf 39654023)) (node (lf 16015885) (lf 17481628449864) (lf 16015885) (lf 16015885)) (node (lf 5984586549879670796) (lf 15346766466084) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 122479) (lf 61921340) (lf 122479) (lf 122479))) (node (node (lf 54345359) (lf 37787715) (lf 54345359) (lf 54345359)) (node (lf 64317093) (lf 8952244107526168) (lf 64317093) (lf 64317093)) (node (lf 8600133718083732) (lf 26342361096) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 125683) (lf 17620146364452) (lf 125683) (lf 125683))) (node (node (lf 9857679021582344) (lf 26220206134) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 33738815155) (lf 7261747114709032) (lf 33738815155) (lf 33738815155)) (node (lf 128715) (lf 25538100236) (lf 128715) (lf 128715)) (node (lf 34291441343) (lf 8316592164207664) (lf 34291441343) (lf 34291441343))) (node (node (lf 24606232199) (lf 17486992433219) (lf 24606232199) (lf 24606232199)) (node (lf 99907) (lf 14594320930880) (lf 99907) (lf 99907)) (node (lf 62247653) (lf 22855832596) (lf 62247653) (lf 62247653)) (lf 208171))) (node (node (node (lf 20573393543) (lf 203659) (lf 20573393543) (lf 20573393543)) (node (lf 62743183) (lf 6555171302161432) (lf 62743183) (lf 62743183)) (node (lf 8389164117101710) (lf 29974100006) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 62772943) (lf 67215440) (lf 62772943) (lf 62772943))) (node (node (lf 6040083) (lf 13422886408216) (lf 6040083) (lf 6040083)) (node (lf 15988453943) (lf 8949358694788126) (lf 15988453943) (lf 15988453943)) (node (lf 111255) (lf 5992768952880136) (lf 111255) (lf 111255)) (node (lf 64874167) (lf 13491315439654) (lf 64874167) (lf 64874167))) (node (node (lf 79499) (lf 15418170064954) (lf 79499) (lf 79499)) (node (lf 17062723131) (lf 7261199237939254) (lf 17062723131) (lf 17062723131)) (node (lf 65119) (lf 6204150601765900) (lf 65119) (lf 65119)) (node (lf 17695059853504) (lf 13081412925496) (lf 17695059853504) (lf 17695059853504))) (node (node (lf 6587435529) (lf 12803066852382) (lf 6587435529) (lf 6587435529)) (node (lf 30791797381) (lf 15420031539272) (lf 30791797381) (lf 30791797381)) (node (lf 61197991) (lf 31181557796) (lf 61197991) (lf 61197991)) (lf 211265))))) (node (node (node (node (node (lf 34315) (lf 222127) (lf 34315) (lf 34315)) (node (lf 7663276553) (lf 14589773260830) (lf 7663276553) (lf 7663276553)) (node (lf 15696546595972) (lf 7895894745720904) (lf 15696546595972) (lf 15696546595972)) (node (lf 15194165801) (lf 22860551206) (lf 15194165801) (lf 15194165801))) (node (node (lf 20573393541) (lf 212349) (lf 20573393541) (lf 20573393541)) (node (lf 62750379) (lf 6555858496933912) (lf 62750379) (lf 62750379)) (node (lf 13040393801) (lf 15348110221354) (lf 13040393801) (lf 13040393801)) (node (lf 123505) (lf 67229804) (lf 123505) (lf 123505))) (node (node (lf 47001235) (lf 13426107645976) (lf 47001235) (lf 47001235)) (node (lf 24878343847) (lf 7894102402167838) (lf 24878343847) (lf 24878343847)) (node (lf 126687) (lf 8314937528044552) (lf 126687) (lf 126687)) (node (lf 67497657) (lf 6486041923969066) (lf 67497657) (lf 67497657))) (node (node (lf 49100435) (lf 13770118172736) (lf 49100435) (lf 49100435)) (node (lf 17062196791) (lf 13768342933558) (lf 17062196791) (lf 17062196791)) (node (lf 114335) (lf 17615039779852) (lf 114335) (lf 114335)) (node (lf 204035) (lf 16379960391736) (lf 204035) (lf 204035)))) (node (node (node (lf 6836920372497540) (lf 213327) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 31321313957) (lf 13768360759350) (lf 31321313957) (lf 31321313957)) (node (lf 5912387943877872708) (lf 8953351672225876) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 61182633) (lf 31720003626) (lf 61182633) (lf 61182633))) (node (node (lf 40704651) (lf 26216517667) (lf 40704651) (lf 40704651)) (node (lf 50684585) (lf 12802243720216) (lf 50684585) (lf 50684585)) (node (lf 32401363601) (lf 31193878588) (lf 32401363601) (lf 32401363601)) (node (lf 34557255405) (lf 17615046071332) (lf 34557255405) (lf 34557255405))) (node (node (lf 40184453) (lf 13765120640542) (lf 40184453) (lf 40184453)) (node (lf 21448141328408) (lf 14589757528094) (lf 21448141328408) (lf 21448141328408)) (node (lf 56994457) (lf 8597099701624840) (lf 56994457) (lf 56994457)) (node (lf 65147) (lf 14316489177130) (lf 65147) (lf 65147))) (node (node (lf 15277104901262) (lf 15420049113160) (lf 15277104901262) (lf 15277104901262)) (node (lf 50165407) (lf 7894518477127738) (lf 50165407) (lf 50165407)) (node (lf 54851) (lf 8319473550413836) (lf 54851) (lf 54851)) (node (lf 199957) (lf 16244131530812) (lf 199957) (lf 199957)))) (node (node (node (lf 39131781) (lf 211297) (lf 39131781) (lf 39131781)) (node (lf 12867085) (lf 25807591488) (lf 12867085) (lf 12867085)) (node (lf 104011) (lf 58552376) (lf 104011) (lf 104011)) (node (lf 121453) (lf 25548061746) (lf 121453) (lf 121453))) (node (node (lf 38084235) (lf 24465402915) (lf 38084235) (lf 38084235)) (node (lf 49114803) (lf 8458013627158552) (lf 49114803) (lf 49114803)) (node (lf 109141) (lf 5779876012365832) (lf 109141) (lf 109141)) (node (lf 34557239985) (lf 15964957603876) (lf 34557239985) (lf 34557239985))) (node (node (lf 41758343) (lf 26216536104) (lf 41758343) (lf 41758343)) (node (lf 50688681) (lf 12804391203880) (lf 50688681) (lf 50688681)) (node (lf 6237280849675981850) (lf 17620139024392) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 26129804081212) (lf 8175442357940272) (lf 26129804081212) (lf 26129804081212))) (node (node (lf 44386949) (lf 15420862808142) (lf 44386949) (lf 44386949)) (node (lf 21998972465200) (lf 8951424037201978) (lf 21998972465200) (lf 21998972465200)) (node (lf 8530729332999330) (lf 17615040304142) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 207141) (lf 17624179727422) (lf 207141) (lf 207141)))) (node (node (node (lf 43855495) (lf 209257) (lf 43855495) (lf 43855495)) (node (lf 28592653) (lf 34129116236) (lf 28592653) (lf 28592653)) (node (lf 14918915599) (lf 28362962980) (lf 14918915599) (lf 14918915599)) (node (lf 17074802255) (lf 31725246526) (lf 17074802255) (lf 17074802255))) (node (node (lf 28089589385) (lf 28505350228) (lf 28089589385) (lf 28089589385)) (node (lf 64309909) (lf 7048440515153950) (lf 64309909) (lf 64309909)) (node (lf 61011) (lf 5851894024521736) (lf 61011) (lf 61011)) (node (lf 126583) (lf 8174478943081510) (lf 126583) (lf 126583))) (node (node (lf 14863981684872) (lf 15419383005238) (lf 14863981684872) (lf 14863981684872)) (node (lf 17205419664538) (lf 7895478133890088) (lf 17205419664538) (lf 17205419664538)) (node (lf 25475669) (lf 5992632050796556) (lf 25475669) (lf 25475669)) (node (lf 9024755801373886) (lf 8177091625394224) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 6587436581) (lf 12802261546008) (lf 6587436581) (lf 6587436581)) (node (lf 102083) (lf 7895481355115584) (lf 102083) (lf 102083)) (node (lf 62245573) (lf 8315626333429780) (lf 62245573) (lf 62245573)) (lf 207155)))) (node (node (node (node (lf 75397) (lf 204101) (lf 75397) (lf 75397)) (node (lf 23800925861) (lf 12529531120680) (lf 23800925861) (lf 23800925861)) (node (lf 54366919) (lf 8952250549977160) (lf 54366919) (lf 54366919)) (node (lf 12673603213496360) (lf 31182082086) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 27017945737) (lf 219517) (lf 27017945737) (lf 27017945737)) (node (lf 62738063) (lf 8948395816800280) (lf 62738063) (lf 62738063)) (node (lf 15187876425) (lf 16246161070122) (lf 15187876425) (lf 15187876425)) (node (lf 15195755089) (lf 6203878945082404) (lf 15195755089) (lf 15195755089))) (node (node (lf 11415071237) (lf 14182424550424) (lf 11415071237) (lf 11415071237)) (node (lf 6697699689188502) (lf 13215365890078) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 126615) (lf 6907837511914504) (lf 126615) (lf 126615)) (node (lf 67496633) (lf 8315629286219818) (lf 67496633) (lf 67496633))) (node (node (lf 40446092) (lf 14182435036224) (lf 40446092) (lf 40446092)) (node (lf 50691771) (lf 14180660320310) (lf 50691771) (lf 50691771)) (node (lf 24202299619416) (lf 8315625259687948) (lf 24202299619416) (lf 24202299619416)) (node (lf 209815) (lf 8317830188539960) (lf 209815) (lf 209815)))) (node (node (node (lf 9703941) (lf 211285) (lf 9703941) (lf 9703941)) (node (lf 6486041818646664) (lf 15417628213302) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 27030030985) (lf 16385201724424) (lf 27030030985) (lf 27030030985)) (node (lf 28628523) (lf 23936918576) (lf 28628523) (lf 28628523))) (node (node (lf 44906123) (lf 30115938339) (lf 44906123) (lf 44906123)) (node (lf 63275697) (lf 8949632767390744) (lf 63275697) (lf 63275697)) (node (lf 16520780026000) (lf 31733897276) (lf 16520780026000) (lf 16520780026000)) (node (lf 32409244337) (lf 8174890991509540) (lf 32409244337) (lf 32409244337))) (node (node (lf 109205) (lf 14182426123294) (lf 109205) (lf 109205)) (node (lf 48590489) (lf 8459663699918878) (lf 48590489) (lf 48590489)) (node (lf 111305) (lf 6908799584595976) (lf 111305) (lf 111305)) (node (lf 33355323) (lf 8316591358901290) (lf 33355323) (lf 33355323))) (node (node (lf 7824008685366414) (lf 17481633430600) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 66944695) (lf 7261749530628154) (lf 66944695) (lf 66944695)) (node (lf 124645) (lf 23659569166) (lf 124645) (lf 124645)) (node (lf 211225) (lf 16245742149692) (lf 211225) (lf 211225)))) (node (node (node (lf 51718789) (lf 218465) (lf 51718789) (lf 51718789)) (node (lf 28595749) (lf 16518482026560) (lf 28595749) (lf 28595749)) (node (lf 14649955909) (lf 58558532) (lf 14649955909) (lf 14649955909)) (node (lf 55885) (lf 31186800696) (lf 55885) (lf 55885))) (node (node (lf 41755279) (lf 25002280506) (lf 41755279) (lf 41755279)) (node (lf 63796915) (lf 15413589088280) (lf 63796915) (lf 63796915)) (node (lf 6128138514200037396) (lf 6202638236395528) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 30729779) (lf 34402760740) (lf 30729779) (lf 30729779))) (node (node (lf 78361) (lf 16518890971176) (lf 78361) (lf 78361)) (node (lf 8471737907) (lf 13216708067368) (lf 8471737907) (lf 8471737907)) (node (lf 128733) (lf 17623897135112) (lf 128733) (lf 128733)) (node (lf 13449173917031518) (lf 13492657616944) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 10347921624810502) (lf 16521179750484) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 34544644785) (lf 13769685110848) (lf 34544644785) (lf 34544644785)) (node (lf 27576901) (lf 8316175283941390) (lf 27576901) (lf 27576901)) (node (lf 202023) (lf 8390126299830352) (lf 202023) (lf 202023)))) (node (node (node (lf 9804452357) (lf 211313) (lf 9804452357) (lf 9804452357)) (node (lf 46487183) (lf 15421654745172) (lf 46487183) (lf 46487183)) (node (lf 6020685853485732878) (lf 16246159497252) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 63299307) (lf 27968708676) (lf 63299307) (lf 63299307))) (node (node (lf 28097979017) (lf 32255058032) (lf 28097979017) (lf 28097979017)) (node (lf 32795871380) (lf 6767927609027614) (lf 32795871380) (lf 32795871380)) (node (lf 36375) (lf 11288263542792) (lf 36375) (lf 36375)) (node (lf 33353271) (lf 12116923801638) (lf 33353271) (lf 33353271))) (node (node (lf 14868143220872) (lf 13219146793018) (lf 14868143220872) (lf 14868143220872)) (node (lf 17070651) (lf 6768205708162102) (lf 17070651) (lf 17070651)) (node (lf 47701) (lf 8174063136557068) (lf 47701) (lf 47701)) (node (lf 67501761) (lf 8319478382252080) (lf 67501761) (lf 67501761))) (node (node (lf 7663276583) (lf 14176651090968) (lf 7663276583) (lf 7663276583)) (node (lf 13576213061) (lf 8458843629594688) (lf 13576213061) (lf 13576213061)) (node (lf 60132005) (lf 22860026916) (lf 60132005) (lf 60132005)) (lf 198969)))) (node (node (node (node (lf 75399) (lf 214345) (lf 75399) (lf 75399)) (node (lf 24876765863) (lf 22586365992) (lf 24876765863) (lf 24876765863)) (node (lf 54365831) (lf 16520352668748) (lf 54365831) (lf 54365831)) (node (lf 61197993) (lf 23666909226) (lf 61197993) (lf 61197993))) (node (node (lf 7047339141565572) (lf 213375) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 16380783053966) (lf 12527365811224) (lf 16380783053966) (lf 16380783053966)) (node (lf 30253883081) (lf 29976721456) (lf 30253883081) (lf 30253883081)) (node (lf 15195230769) (lf 8314941286140964) (lf 15195230769) (lf 15195230769))) (node (node (lf 18977856170500) (lf 16518886776856) (lf 18977856170500) (lf 18977856170500)) (node (lf 8668436978551958) (lf 8457464676646942) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 23374409) (lf 8385581150655496) (lf 23374409) (lf 23374409)) (node (lf 61190841) (lf 7331016616210474) (lf 61190841) (lf 61190841))) (node (node (lf 29568346252) (lf 16518897262656) (lf 29568346252) (lf 29568346252)) (node (lf 25954184863) (lf 7895480012938294) (lf 25954184863) (lf 25954184863)) (node (lf 15491736383696) (lf 8316175015505932) (lf 15491736383696) (lf 15491736383696)) (node (lf 204041) (lf 17623909718072) (lf 204041) (lf 204041)))) (node (node (node (lf 18094597) (lf 218453) (lf 18094597) (lf 18094597)) (node (lf 8175442375035016) (lf 13768897630266) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 29180138121) (lf 28357195790) (lf 29180138121) (lf 29180138121)) (node (lf 62248651) (lf 26352846896) (lf 62248651) (lf 62248651))) (node (node (lf 38083211) (lf 20438877720) (lf 38083211) (lf 38083211)) (node (lf 32392958609) (lf 7472301445513240) (lf 32392958609) (lf 32392958609)) (node (lf 43603) (lf 16247776925758) (lf 43603) (lf 43603)) (node (lf 32408720081) (lf 6697697108586532) (lf 32408720081) (lf 32408720081))) (node (node (lf 8138259) (lf 17480961031198) (lf 8138259) (lf 8138259)) (node (lf 48590505) (lf 7049403930012712) (lf 48590505) (lf 48590505)) (node (lf 63069) (lf 13487288907784) (lf 63069) (lf 63069)) (node (lf 65922747) (lf 8317828309491754) (lf 65922747) (lf 65922747))) (node (node (lf 26147) (lf 28476217379) (lf 26147) (lf 26147)) (node (lf 98881) (lf 8950599403475002) (lf 98881) (lf 98881)) (node (lf 118467) (lf 31981100046) (lf 118467) (lf 118467)) (node (lf 210207) (lf 16386402865212) (lf 210207) (lf 210207)))) (node (node (node (lf 10228231) (lf 200035) (lf 10228231) (lf 10228231)) (node (lf 16015909) (lf 14595410405448) (lf 16015909) (lf 16015909)) (node (lf 5984022775292528652) (lf 61980268) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 63036138) (lf 51415100) (lf 63036138) (lf 63036138))) (node (node (lf 54337163) (lf 26222862400) (lf 54337163) (lf 54337163)) (node (lf 48588453) (lf 7895888303269912) (lf 48588453) (lf 48588453)) (node (lf 7755433910044820) (lf 23657996296) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 30729813) (lf 17618535745572) (lf 30729813) (lf 30729813))) (node (node (lf 9857674860046344) (lf 13426115510326) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 5660817894048293914) (lf 8457466018824232) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 114331) (lf 23659044876) (lf 114331) (lf 114331)) (node (lf 6885977045520137278) (lf 16378886649904) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 48059047) (lf 16522768597059) (lf 48059047) (lf 48059047)) (node (lf 34410429616) (lf 8458018995867712) (lf 34410429616) (lf 34410429616)) (node (lf 28625445) (lf 8386956345506830) (lf 28625445) (lf 28625445)) (lf 197931))) (node (node (node (lf 4758337233296296964) (lf 219505) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 62743207) (lf 17484849675360) (lf 62743207) (lf 62743207)) (node (lf 7825252091006094) (lf 34418280484) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 66970351) (lf 31193092176) (lf 66970351) (lf 66970351))) (node (node (lf 14317311564940) (lf 34129116227) (lf 14317311564940) (lf 14317311564940)) (node (lf 7664854567) (lf 7471615056047134) (lf 7664854567) (lf 7664854567)) (node (lf 114393) (lf 8314800089090056) (lf 114393) (lf 114393)) (node (lf 126695) (lf 6697697377021990) (lf 126695) (lf 126695))) (node (node (lf 15482395) (lf 26221254714) (lf 15482395) (lf 15482395)) (node (lf 97855) (lf 8949636793922614) (lf 97855) (lf 97855)) (node (lf 113365) (lf 11426239368204) (lf 113365) (lf 113365)) (node (lf 67494625) (lf 17623907620912) (lf 67494625) (lf 67494625))) (node (node (lf 14107824679) (lf 17475185998872) (lf 14107824679) (lf 14107824679)) (node (lf 5840189336935760900) (lf 8953348987871296) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 29150759) (lf 25544391716) (lf 29150759) (lf 29150759)) (lf 212283)))) (node (node (node (node (lf 83595) (lf 215373) (lf 83595) (lf 83595)) (node (lf 24876765861) (lf 16515260801064) (lf 24876765861) (lf 24876765861)) (node (lf 14114132549) (lf 16522768597068) (lf 14114132549) (lf 14114132549)) (node (lf 61196969) (lf 25545964586) (lf 61196969) (lf 61196969))) (node (node (lf 7048439728771716) (lf 221567) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 29647401) (lf 8456776676568088) (lf 29647401) (lf 29647401)) (node (lf 30253883025) (lf 34415140912) (lf 30253883025) (lf 30253883025)) (node (lf 12955629021876272) (lf 11704338502692) (lf 12955629021876272) (lf 12955629021876272))) (node (node (lf 55913107) (lf 13424767036446) (lf 55913107) (lf 55913107)) (node (lf 8739122713) (lf 7472852006637598) (lf 8739122713) (lf 8739122713)) (node (lf 23368217) (lf 6908249828777992) (lf 23368217) (lf 23368217)) (node (lf 16937801330872) (lf 8597654020845610) (lf 16937801330872) (lf 16937801330872))) (node (node (lf 10069194215795726) (lf 14183106911304) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 34276212383) (lf 7050093540704314) (lf 34276212383) (lf 34276212383)) (node (lf 52837) (lf 16236615333900) (lf 52837) (lf 52837)) (node (lf 206095) (lf 16380765699132) (lf 206095) (lf 206095)))) (node (node (node (lf 37032581) (lf 210267) (lf 37032581) (lf 37032581)) (node (lf 61699755) (lf 15418165084218) (lf 61699755) (lf 61699755)) (node (lf 8177095005538440) (lf 55399466) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62772907) (lf 31990012976) (lf 62772907) (lf 62772907))) (node (node (lf 10611334667) (lf 21244184094) (lf 10611334667) (lf 10611334667)) (node (lf 10770410849977362) (lf 13764316401688) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 109267) (lf 34421659731) (lf 109267) (lf 109267)) (node (lf 32408707761) (lf 17616925126692) (lf 32408707761) (lf 32408707761))) (node (node (lf 40185479) (lf 12804414010408) (lf 40185479) (lf 40185479)) (node (lf 99001) (lf 7893828866436136) (lf 99001) (lf 99001)) (node (lf 42523) (lf 16373517940744) (lf 42523) (lf 42523)) (node (lf 30726717) (lf 17623906048042) (lf 30726717) (lf 30726717))) (node (node (lf 91811) (lf 30115938380) (lf 91811) (lf 91811)) (node (lf 8740172337) (lf 7895480549809210) (lf 8740172337) (lf 8740172337)) (node (lf 120483) (lf 8314800894396430) (lf 120483) (lf 120483)) (node (lf 220447) (lf 34423760956) (lf 220447) (lf 220447)))) (node (node (node (lf 43848327) (lf 201065) (lf 43848327) (lf 43848327)) (node (lf 28604977) (lf 27686640716) (lf 28604977) (lf 28604977)) (node (lf 5984586550283110412) (lf 14522669618212) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 15195756111) (lf 62446652) (lf 15195756111) (lf 15195756111))) (node (node (lf 7258857692533894) (lf 51191884) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 64317077) (lf 8953343619162136) (lf 64317077) (lf 64317077)) (node (lf 45639) (lf 27952979976) (lf 45639) (lf 45639)) (node (lf 64342741) (lf 8319476771639332) (lf 64342741) (lf 64342741))) (node (node (lf 20574972553) (lf 14182432414774) (lf 20574972553) (lf 20574972553)) (node (lf 25684694683) (lf 7895065817026600) (lf 25684694683) (lf 25684694683)) (node (lf 104091) (lf 27954028556) (lf 104091) (lf 104091)) (node (lf 34290392767) (lf 17617733581872) (lf 34290392767) (lf 34290392767))) (node (node (lf 48057991) (lf 17487010528368) (lf 48057991) (lf 48057991)) (node (lf 35395) (lf 15418957797440) (lf 35395) (lf 35395)) (node (lf 64344805) (lf 23661142036) (lf 64344805) (lf 64344805)) (lf 198961))) (node (node (node (lf 22720877191) (lf 215971) (lf 22720877191) (lf 22720877191)) (node (lf 50157223) (lf 6766277536267288) (lf 50157223) (lf 50157223)) (node (lf 107089) (lf 15972892725286) (lf 107089) (lf 107089)) (node (lf 66969319) (lf 31736256616) (lf 66969319) (lf 66969319))) (node (node (lf 13380115) (lf 12528862129176) (lf 13380115) (lf 13380115)) (node (lf 5586648824694721558) (lf 6768202486936606) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 108231) (lf 6203875186985992) (lf 108231) (lf 108231)) (node (lf 66973415) (lf 15965226039334) (lf 66973415) (lf 66973415))) (node (node (lf 95899) (lf 15419384053818) (lf 95899) (lf 95899)) (node (lf 8740695583) (lf 7472305472045110) (lf 8740695583) (lf 8740695583)) (node (lf 48671) (lf 6485625580573708) (lf 48671) (lf 48671)) (node (lf 197891) (lf 13493731358776) (lf 197891) (lf 197891))) (node (node (lf 14105727525) (lf 13215383715870) (lf 14105727525) (lf 14105727525)) (node (lf 15696547384002) (lf 16519547361352) (lf 15696547384002) (lf 15696547384002)) (node (lf 64868007) (lf 31718430756) (lf 64868007) (lf 64868007)) (lf 213313))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8286097197a09588ac6f60998782827a0d5889e0da3ff620f39aa20d888c7121b2cafa1b260f32bea0f1887c506187621b095804d885cb0e0a4830a0d76213178860e177620f0bfa149876caf22b58e4e876462316386c6135861f1878a1e18846cb1b28341882ca9e2a886cd83ecb0e83e62071b88781880c19a07c60871d2a08586fca5a86f61ff0bf832586fc282197a1bd87ec342827878987de09a1e161f3163865e17661ef0479ff587ac10e03e804d073cb0e0bc834e806818a07382320b3603f25fa03d3fbd1123fb61e701f81753f4d12a3f461072bba105849ccf6840507344a9072279610337d8dfe2e34f6f1bf8f6e85f603b25fa03983aca8a840500f2c089462948b293dbcf6e1b8a0e9402d00e402509f42786e284961e344d905743a9055868cafe1c5a1a1877c67a0b261db3a8a11a2c761d72548b35874cb0287160ff800a0fd873c71a1e8472f0bc872d2c5ca362498b1583fc7421b386d2169a0fd872dfae01361c70a4875a7ee61c325088f586fc2460b461bb37c8e3986dce4e8405cdf1f69cdd7f1cb0e7f161a3393a1a27ed61b32838a1e7f1c7227f161633fe900644a90a23db909e858834183de0f609990a60d08f7f4038f7d86bc58e37c87421894fd743f8fd586ad09637bd0fe3d94de737b8de62e361a72baa181830d12a83061a30b7a101828e0a20d061278498781443d1124438e8d867cffa401912a4288f6e427834229c8b1d83bc70283ba111826e09a449619b2c3a08f1d3a08d865ccea23a61932c2873e7ee613f84f8f6d863ce663988b8d862c9863988da53decf7a8498785861cb0a39a87563b4618325f89b185fc272835617b2b58af23fe908e44287862c88d323a35c9b726877e71a61770a49fb926ac97e26a6173428909d85bca320ac5fdb7f682b185ac26683561672c2876604fccee3b3413b04e801604f60b330ca0b1858c9c62c7615f33d8cfe2e3615b36e8dc22e3615733b8ec1854c58e1b1614f39686e23a2614b16386cd851ccda3388b8d850ca660b4613b2bea13984fd12a42360c32bea0c11cbcb0e1cb82920d4613b2c7908e44aa0c33db91268306137299a0ad831cafa831601b0a3a0190c1c306062834d84ccaea0c9612f7ef878284ad09e849d0a240161232978c4239060d32c08a56834611f3939fbe840a11b423a11744a9125844cafa37787023a8610f4239fbd842c2460c961070928325840cafa37787163a860ff11f8b8d83ec7460a49fc583dca3a2c760f33a8a0ef449a0eb44a8ffa1e060e71c18afe831cad6824a0c644389c244490922c7424337787028314233090823201360e32c08aea2cc60df7fb8e89836d11244360d72bf86f60bb8341834caea3bd8b31833d11240a506743f9065832c96e28a89a27fc9fbd831cafa393a0923a89063443911244b4f6341891123d860c30d089e23a860bf1d48ec582ece6a37a8b0a3b787263b160b709e82d17fbdfee44360b337a8b0a30a8b8e3998cda3b060af0a082d182ac58e18960a74288f79828c782827cf6e826d12a3fe60970a08e0218960933938e89823c27a7f14cb72c08cb5822ca462bb89ad3e5c0ea300cf964408f252ffcc022ff8a21821ce6a820ce023b140d30dd8c020344f8b2ee8ca90e2c37a3e243630d883893e2c152120415f0578ac52cfcdea38f43a30d88fde3f991024358f963e283a20e78b3e000838981fcdf281eca5e3138e3d408d08a40860773e78f8181ccbea307604f054a04d391c7be26587e9034c0d20f14e3738d89f639150c343e90c181bcc6632943130c4830e0134eff3bf801181ac30e1b34f033c08011819cbd23294fbf3208ac5152cfbe15260633f28cb143dcc6a32c4fc34408fc13dac2b63c8cf223da40cb0328a21203c7ca20350b740790d643d4f9f4408f953c2cf0a3e74f1f2d48f1e42d605f3288fcb31a8c6e2b14fbf3e591023ef457f07f857d3c4cf123f2605b0bf86cd815cfc24408fdd814c7ca0288bde201604f31c84813d6c3660e84f1b3c68f593ebd1023eb604b31c8ca9811cdf218a89fa38f604327e862d80fca4680ecaee26c501b43e901980dc3720288bde0e660333218162120602f024832d32dcae62908b2d32bccae2d68cb580ad12a3db602702b8bea0e9602319d87b5807cb02294894a2cb601b065a00d805c3e60f399e9804cb022958eee2cc600f0bc834d802cb067fa4c7731d8d09801c6d6800ce7239b8b8d222c306013487f22289f221f4c7b1f28bde097880d31dcc7a31d8ac57ffca620b55ffb0bd82fa0135ff729882d97fcd092309d1124184c233098b3e3085fef444909122bc89222b49d727889d63a85feb20788f57f9ce6a3b25fe314486d17f7d9fe68d83ee6915fdb3db912a3d75fd719c9fd329982d91b2cea20b7cf7a42891390b2c2de27e82c91b1c6ca2b086c57f3cbe63188cd57f2c2860c0835d7f1c30a0d45fc31bf9fb57efcaf228a8ace2c75fbb0bc83517edc2720d05fb328e8b157ebc14e0558ac5) (ReplayFast.packedGroup 6 0x8e8c7668e7ce6a3b1639b44c826a279623f36aa23d8e5c68638f63932858e418e3c65a8be638b30288818e1c75a8be638337e8596261637f2a08e9d8deca8a3a8637711e86d18dcdfae05d636f80aa11683ae0ea7ed6017290a0158dac30a0d74f233c8913d8d9cd0623c631f0a2a31d8d8c81e23b635f2978a1a287887638f8bd6203635b305907a42f629f8a78e812ceca563bb8b3944ac29644a4b2b2958eee2ca635706981f18d4ccf223c5ff37fc89998d3c1228d3611b8468b1d8d3ca5e313a2c98d2c99e30990922c763471f6899e22a906b41090698cde00e072816e05ca3358d0e1e23a9633f2678c264248b198cec1720cc60cf213a0ce22a63377f9a3330a1804d8cbce4e3a8632b27e9fe58c9ca5e313a2c38b088818c8c0da0ab631f16482118c6cbd6201631705e88162386313295a30f2ba8b2d8c2ce5e1c286c98c1c89223663030a1821141fcf1641f62ff2f088053d8cf620ab62fb0eb862d8bdc3ae11a62f331f84818bbc89223562eb16d842a18a62cf163861d8b0ca1638f629b06787458a0c3ae187627f33188d5870c3920e3880d867c16a22b4f2b016821a03a8f023ca6163190a2c1832cdaa3a060b30308a21809cbca2f38e322858875805cae62ca512b0a2804d444c90a324910722a88d6440c2ba40d50ff32488a943eca668a650eb3b5a27d436caf68b350d7299a281434caf286750cf2bca16142cced682c50af2b3a0c931ec09231e506f24c906d42acb0687050a30f8a01515fc36e15f508b0fca0250d1cafe0d1439f0d9839d2c9caf22c945870db8585160c36e160458b0db85890e9c3660e944770da84751f9c7be1f947eb1ef87e91fbc7be1fb48db2bd88d9268c96e268499b25b89992c8caf22c84ea32be8ea10cfcafe0cf434b2bf83493a9cafa3a94e9f2be8e9d3abcafa3ab48e72bd88e5238caf623848d72bd88d5237caf62374a8f4288a8d3c3d0a23c3420342882013c1d0fa3c14f5343e8f5141ed10641e4f034418f01405d1064054f4f4418f4d3e1d1063e1504343a9041279d0fe2794f474448f4540ed11240e507744a90753fad12a3fa4ff73fd90d9421cff643350273fd90253cfd08a3cf4f334228f313f9d0d63f94f574358f552d4d1022d44eff4408efd420d1024344b5342a8b5141fd0b22d4507b42b8b512a3d0862a3507741f8a8d3d1d0822a349e741d89e53c3d07a27942033d18201004cf0e0044f073c18011888ce5e0bba2218b9cbea0eac3660ea4b172bc8b158b8c2720d0cafe0d0626328e8b1b2bc8b19896c2f209e83513aacafa3aa5fc32bf9fc1885ca668966137298a2617fac9327fa608b19ca13581fc97e822601b19ba07d803cb0e8065fe72c3a00d369cb0a7f947ff1f287fd202c7ca20249872618da5084c98a084439b0dc83990f1c3760f14b372c08b352cccb022cc4b2f2c08b2d2cacb022ca49bb25f89b926bc97e26b49b725f89b5226c7d222648031f28801201c7ca20148ef2c188ed2cecb022ce48331f38831120c37a12048f32c188f123acb0623a48f72c188f523ecb0623e4ed32c28ed13b0cb0a3b04ecb2c28ec916ac37e16a5fd70a09fd50d6cb0e0d6434f2c3834d0d4cb0e0d44ec72c28ec53b3cb0a3b347471d1a215862cdf6862604f0dea04d80cc37a80c5fcb2c39fc98b7c04e08c82760b361d72baa1d58b6c08a04a62d73998e62338a0b28568e350d7cb0e0d7413f2c286ee04f61c72c3a1c57eecb0e7ee49b32928aee25f825e26c62d32c3a01a05b81c2013828680362cf0cf8a8623662cb207893622162c722488a926ccdc626c62c309a9fb328e8af20ada1aa7ec62bf3da90a58aecc4238c62b70c1804d8acc19e8abc30a1d383572c3835585dcb0a1d8a1758aac07e04a423f2bb83260ca825a08fa2a705b804d8a8ce963938efa3a28c428a7cdaa38f629b0b482ca28780da38f8c0a21662970fc9d25065cb0a37a81958a4cfee3dc43072c383058a3d11e411d0a2411504b412911d833e0ce40e628b2f18c518a1cdea3b5a0bd86bc68a0a0a1ad8a0cdea1a2a27f38e8e4236ea0b182fcb0a065ce6a82f418b06281960134b1f2bc8b1d89ecafe099834189dc90e2156273826878989bcffa1e1502f43f902d89ae1aa0aa626728f82b53d9cf6643f90021e0626309e811e0b35feb33c9fe9449d12a2be91263a861572c2a1553f1d0fa3f1625f3978afa1c38dde3a8613b84e89c627086c9896cdf219c8e41895c68a38d61d72c0a1d5820cb0e1d8a0817facb0e06e9fe9267c96e26761fb2bfa1f9215c81621562530dc85d5893cdea38e624b1f6884d865c5d686585d93c5c0124228f15825c74a82560f72bfa0f5891c2660ac5fb72bf87167ed60872c2a085890c41a67d623f25b82162686197026839941bc81e865504b428906d0aed12a41242ab0ae89c60aa608f2c0a08d88ed0a6402878d439d0ea439623727e8a1e38e6097163a09588cc3d668d5cdb7368776731622f3fe87897f7dde21069fdd828cafe)) (q (ReplayFast.packedGroup 6 0x38e8c2a85664c328aa4c199cd6aa5a889065a7666f0e9a66b306a6674218fa9768c0b606f5a872968b31678ca66390460318084061009a85180dda210699e117fc60227885fd998c3fe1029a3594eca5e29981350afc2be94e665f2f48cb1996c73695a6657205890e236665306e8745991c55a1e8582f99197fe243982d992c922992664f24289125fe664b24589265fc6647241891a60162c3297a2c1990cbba2f28e3198fca362438b1998eca362c966372458cc698c8e9e27089da2c6a3f6235663344d913a415a17223589be2c663db331a27e377a3d998bca36249912598adb1275584ce7aa662730f8e3d740dd0671f8d2e740662309289ad987cb7a2d88ca9986e61a75d9d2a0fa99e9986e61a0f48402682661b69883d677c66174399099978c5721eb59ff67f83fe0f9841667359ff978840a0f699fd984e6129859eb1978e5e2675661775984c66c866139849d9e12c9b41984c4ae12e9ae5983c08204d660b1259cc5981e6067539b0e1319e59981e5ee12884966b965ef97b9d9d980c5e208285a9979e6029799b021279ad9979c4aa97966036cf9d921269e5597fe5fe12884c675265ff6c284966b8648719da48597ec3da0f99d5597dcbd20e665f397ca5f64d589224cd65f7249891a4e065f34ec9352244938d97bdb421269e5997adaaa1259aa1979c4ce74f65e30fc9d1d977d3ea24893d9976c09e01365d73b28ece37fa18d974cad22c665cf2b489222c665cb2bb89a9971cc9e74364e39388b1d970c2fe0cb6527949909196fc2fe0ca65bb2a088d5411c89233188b64118e9d96dca9e2a886d196cc94e312888596bc89601365ab23d88f22868abe0d765a729188858cec08e02589ad096caee096a339968c19a078418b9618189119cbba1194fbf120a0323ef423f7fe823d062c18a222e5860d683560a38889840e1023b3659f063819a013433304480fe013431f0c78aa20cc659b3968e89849cec68498ec9965ca3a2c762d307b81f205ca2d13e4c36230690863e46593245912592fe4be8b8654b048a549963cdde87662938a486ad962c1728a963030c0a301961c2867ee65830bc832595fcc1a95ec0ea95dcf32432657322488dd95bcaba3b263330a3a33189fc91e224881689f656b0678355959c736958c19e0d6655f3248e5a3a3655b06e83558c2cdde8c265571ce8ecd2a3ca8e447655312085123998ed1953cc9e3a3654b312894e21f653f94fa54e9529e121319af9953c48612c84ae6c0654b125849a6c4653f94f9d566b484a274d653f94f9ace12e9d3d951c48612d84ae7956543125849e7aa653f123848a6b6653b08182997f6c2667f6a27994dca6e2c765332348ead94bcada268652b2b389a1949d03a22d652312584ae788651f37791274498b19946c26a0ac598b6608e7e66265171f6899d412d04a824651327882b12cdc93a2cd650f2078932221648f1bf8272434878181fc2fe92347f31fc825a81f650b310867e932a50738d8a1637088869368875940c58e88264ff1998df29325127449908d93eca5e31088758b5cdea3b1a2d63b364f78368f7193cc01a04b634728ba34593bc15a01364eb06e88f982ac71a82a64e731ca06582acdf2199a0aa1638e3e18785da175809a2f1842a0e664e38db908d937c0be8aa64db022880d935c7d22b164d333b8ecd933cef2199855e92064cb3bca1211e9c67e1e964c7157871e1e964c32b38b1992fe13e7ef64bb30f8e3592bc66692b64b71f69f4592cc73a3418ecd92bcdf23b7a24e1cca4a33908ec69288ecd92acbf686364a7287835d928ce663988bf62ef8b8d83ae18e3b060ab27e89f61c6a0a93f5cfda3f5a0a644ca0e9927c2ee1c48e5e84e649b0eb8461925c392118624f3b7a24d924c58e923ce6a1b34f233c882b5922c47e1b4648715387a58f5c2ee8f564831ca87a5409d0263e45bd37b289966f4647f3118e3591ecbce201647732b9cb920cc83228863a709ca3a5440d10222d5047411913991cce5a41d646f09ca1b691acdde2799131919ceda893646385c8b1d917c6820b2645b39a8ed1915e3d20cb645323f8a16221644f0a082d9912c81e23a64472a088b5910d11e90fe1722c8643b04782c990dc89241d643327d8a1e0b3642f025880190aca1e0b46427205a2ed908cace28a891a1f6a33d907c35e906c1aa06c804d905ced637a8e4143acdea43a50ab33c90a9904c3b2035640f04682c90c1c27a0c1a00e08c640b37a8ec1169c5a62616407377a32d900cc3e2e363ff34188f98fecbde20363f741590998fcc9068bb63e7091a3e58fbc70a0bba2e18b7c27e8b763eb2078961073c27a07363e71a282c98f8d0ba4208cd18f7ca1623e63db41591363aa63d71c4a2798f4c09620163cf4128e813c3cafa09a8dde3c3913a3a763cb33c88e9878c8d68788e9d8f1c14a05d63c32ba83298efca1e0d463bb0a4875a0d44f633d889a18edc2927f963b340b88518ebc8b62a08e818eac17a0d763a70bba309) (ReplayFast.packedGroup 6 0xa08a21225d3864d987da4e84193064889623b58a33b5a409626cade8f389a1623cae626b49a7269880961ecc2e9004e932958eda37aa4a29194e873a18a6e3a458773258d4161acaea6a1586729b8a8a83d585f61587a1616d85a617991212b98c1617c48a634585b64b98ca125990d615c71e81355eb10b9909339c01600a817517ac5ea33984ae1329939339d8ca12f98e1322c0962aacbce203463310b86326424aa73398cde2e3463318c839210b988a625848a12f988262b8a9331c8cb118cc42e18c839a2f4988a62584be62b46332a486321708aae80b46332a986320e64aa72f68bc69bd4633024809a99e442f10b8632136988262584a22aa442f18c84da15385562a9842e155854e1118a0e27ba69a390463318c98992aad8821298496619463316495ea18c8b0a2c197d62c097ea2ab8a9265085625fb891662881da0ca463357a8c8a1bb85922c18aae2aa8b0e18c84ee13a84d61b4986a648985a6358712649962236388c6646463357a86ee1648aae2aa8b0e615863285295de1b398ee65446331bb8a0e284862e63b8631615d5ea1bb85922838a12615866218b58571c586ee2ab8aaa85286d213898565c1856251258571c58b069b096f957acc8a1bb855a615987661e993257a87121c5944557ac6ee61e9932157854e2c18b0e62084e265795c257a95f66238cc61e799066179945623cb062c395ea66195f561dd856322987661ec4d6620587715686ee2c2993261d94861c2946561dcb0a2c39419615d8562ab8aaa1bb86d213598f21568b0a62d94661e79951615caae2aa86ee1b484d613898f2157854e1568b06658871665298b26399676623987a0fa83d20fb985661da6fa62958e73319461617c3ea0f483ee61798e69be9975658cb062c3996265795e9658cb0e657a6c257d595f652995362385f661e594b1e798b5322caae2aa86ee11c86d26258c8a12584a6128986761d986697d98ad650cb0a52858d72c18b0e1c49622331962d616cb062c297565d1946a158a6c25d44c8b1bb8a0e28483ca153a70e85245bf08e804d16cc092635459316c98b69ab85921db985a9b985be32259170df837a1b5590b622989612b9875422c366422445b2828a12904442f0f2845a115842e10f987a61d985662983660178ba2422a0760d8585b2ab8aaa64245b3164985a2ab8aaa2a4832616c990b9bb86cd63ec1d293758bb02f8129616d85a16498ba63bc5b232258bb2ab8aaa1b384fe1b5586365098ee12b9969616d85a618985a2ab8a9238998ba636c5c20c9585b6368e26387876e2c28b023be8d0e61658734348789616e6ea1ba98fa65499620d98bea2e68c1642e8f9e0e9908a02c985a7689871636c6ea65a586364299420f383e20f998ee618a6fa65e55d70de84822de804d164cb0e2c2876e575876a1988591634c48663445931db85929ab85569a698b52a9e69a6364593164a6ad17ad95e64b84b663445931db95d61368aa6164994a361a699164e6ea2a98b0e2c2876e575876a17a85920df8d722eea6de074a6a2322808e32a8b7a8a94aa71db95d617a84da6458aa69b898db65a992612598ed322caae2a483252a9ca0e575876e1398a0a13d8c0617a837e63695d61db84da2a98aaa13d8c8a9ba994a9a68562856996f010802605d594b65a99261299981636c76e63659179ba876e024839a16e8bd2636e6e663655d762595d69b158d72f68399575d89657583ca9ba994a9c6996e813991612598d697dc09297d671b12984ca64598d69c5c15212080922d68399652c76e198a149575c76e2838a129c5994a85295d69c3e70e8be67179c5a6c79b198999c5c76e9c398999c4ca2a938670f852865a575670b2f1a707024839988ee23a7ef6703367858914ac52a01084819bfc2ee89e66fb2f184529bc66f728389ee38f66f302183999bbc4da1b545eb2838b0a2848b0e17a66eb2ab8a920ca66e72838b0a2c089ee3be8d8638f66e32c28b0235e8ef99b7cd7215d66db23194919acc892393a6359a8ca0a28483be06680d599fd41a1bd9485852cb0a2c3a6b2852a6aa58ce6a258c614b9ac8b0a2c395de5c29fcf1c496dd662c0be0f159332838a1299f58ff2319fcd63ccaae2aaa149636d98a65a58bb63c98da62e83fe63f58db0f983ce63658f363299320f698f19b5c0aa03a66d33e7a68d8e9cdde8e966cf20d89559b2e0769a366c71dc988d9b0ccc662c598733199859afca365e966bb2b5a49d9accb0e9aca6b71c187021be95d99accb0a2c3a6b25bb86f657e66b32c28b0e1bc86fe58566af625988a1df988d5a6cace92755d72c28b0e5a68b0a2c395d657287125ac55d72c28b0e1bd86fa57566ab1c5870e57f66a702ba6859a8c70a5d545eb1da84e618a45831aa85ea160669f02b83a99a6cb0a2c08ef9768cb062c3814a0709da19a5cd229a4cbe6306668f02ca6855a6d68657187065a6668b02c83a59a1cbee0e9668302c8bea0e9667f195862d99ecaae2a4832d99dce42))) (q (q (ReplayFast.packedGroup 6 0x9d5c6ea9d563af40ea0da8eb633b19683ae9c9432f0978aea0cb988f290a33a62368431ba9cb9a0fce021d78ed1a0eccae7286837380875e9344b373b88b3565ec7d636a9979a0cce021d78ecda0bc486767682b3938e5a5d56827836a779a08c89203d6813016a8113e5d08a02b8f95372c25e372681f14e878da06c3e21e2603b2b886ea80e68171e0a0a2443cffe2a2910d80ec782a05a0a1372cdca80e68173ff8a8a327910da04cf163e9680f1d0852da02c93680249cb22482ba41d89ca8bb58d72a798d5a01c0e20ad68032ff83c5658cb822de87d265867ff11085b19fec28218b67f7028a3f99fcc7da73867ef1f695519eccc9a3516603023a7a9915e602175631b2d68b5e39d49bb2bb89ba80fa7b291561a72d98b7e32a588f290a1a68c6988d9fac3162b148bf31c848122cc8b229a88bd8bfc8668bf67e73438cad9f8c2fe39a86d11fac07a2ed87ea4088f8e0d861cf1c6862287367df27d89fa189679327e89f618aa6f69e4410b209810a22067db02d81299f5dca29f4dbc60a999c59f3cb5a12067cb0ef862d9f1c07e9ea67c32f5809620367bf12b9dc59eece023b367b72c2a0320548ac639984819eccbca2f389b991ccafe91c67af241a5d19eac15205d67532bba03e9d467a71c7a5e19e8de5a78884ae753679f20b88f99e6e20a87f679715c87a19e4c3ba013677b2b8a77906dc1b6013669b8db910924cc9329a6678f2088c0537dcdf6934604327da0419dece5a9de678b0bda31d9e1c73a934678324c8d959dfcdaa7fc677b1b9a54d9ddc2fe163a20a1b185d20cba767054a7659dcc55e1eb676f19d87a19dac24609e9fe6877831e84dc1c201fa3c50c1c30684d676702481759d8c2f27ee8356052a65d9d7d2d24b5804d8fac8828fa887d877c24687741932078191841c0be04c42cf09182cd7fcc91a1f69ff22c642cf293a6e284182ce7fe675b23c88fa20789699d5cc9e3a1675381489b99d3c372174674b24694b5737c91a737424b29382499d1c72a99167436198ea19cfcad2965673b891a73786aa5959ccc3ba11a66b7099a2215bbe42e6e28801585c6fe1bd96ed57ee6b657e96154f1c5464f1672f1c1a0a22a2a0f19cac6de88a644729ba4459c9c7428b364a32ba8a429285ba7758a5427875b8b095831d6dfdba66df84966e267231f38982288671f3268d41870e1c211b5ee79c79ee635b9eed9c7cd8235d9edd8b7c9fa8b75e9713684d618b5e8b166a71d6e4de8a6e488c67a5671f09d821190ac9f690a671b09f80d50c8ca9e2b083219c3c562250a3559bdc37e0dd862957ec6f657e66ef221887a9bacbc220366e309199062bb8a4e0928bd6201a33a0c766df0bd837e16a8b827fe54d7248890a53540f725b8ada3d140f303c800203d64730bba47119ac282046866a0b666c71d78e020a0866a8be640f1a0a40d48fc5e21748da216a523b48e923e01342cf09f81060b366c30bfa109092c24a80e66af09186820b466ab2bb82fe9a8c25e0c9636306989368d8669b33ca00999eca5224b8b2d860cdaa2ba8a42097a181996e65a5218702511666324f8b2e27c89fa23b8abe0d365172b6a515997c28e081804d996c6f21be946557ec6f21be95f9954c15a95460272eea025435ced643566571c0a6a960be64a60b664f245a64d988c40699865f331ca65d950c48695064931d2a491080c97a08064032c2a401269cbd626965cb393a11163ec43263e42bf02e82bd883c74a8836467295a46541bcb0a41b65bb09e9fc596bcaea807588f290988d862c59e862656b331a5ba3a95933393870684e4ff31ab8ff23fba0a644b9931957c8f623c882e96b61472c5892642690e63514df737f8df6863a1463b264fb243881623551072249105444c8922b89111937c30a0d364b71f28aee928c25e26b6413224a655900c9821f38a6637a8a218f3ce5e98d5c9b1b8a55d1dddc9a1dc877671862a70bca569893c2f2996614b07b81e2048895581dde6e7b4848a7d7602f28e8a324e65da31569da17e6c0261f48b7a2e0804a1f38b62091831e0b2a43a90381d207081d60e68cb21ed87a223b85d2834a08a3bca5f216a99867d79db61ad849679b5f972878e3d768c71e1e85a8705a831d67fca4a97259873278c964e05983091a089411cc922429045641caee641597b2908ae626a59771f487ce24f81a623b596b1a48dea3b799e1658ce762b1595f1a48a668935953091831d652df967b38d1a7e659470098b62650c4420e658d72b08325428d9fe63590a274a83fa682593b1f287ce298888164cc2ee64bc712649cea2648c9e20d0591b311846915ac56a1ed59130e0a5e6132a5fd1afc6be2b1590f61587ad629ce02629590b6428906246933d642d36a2439335641ca4e98858f32b48906224a52693058ef4109099639c7ca1f3811e2988879638c90292d58d767f9a4675783d677858d31f287ce93e58cb111a195630c4469c258b729298b32bb89ad62bca6626087ce37c98a7) (ReplayFast.packedGroup 6 0x979a5fe13484a66b347ef1fb8229089c1fe0894fb736785853cfc1863cf8fb59a7c5ee9a7637f0a4a37e2b0835da8fc76634181ba96a6a3b18fa205946c63e9466a3709c8349956c73695666631c5a3d90c0c3020d359bb0a481ba0d6501f26387da5bb99b91fcc93e99842cf9b887f20b347ef40787ed088c1fe0886a330f583fa7796a2f6a088467d56a2b208888100fc03e0088175a89ca5e29589698f3c8928f369ab2248906324a5262c85c07701a9a99a7cf9e3f0a69e2d18585a88c27a8646a1f1cd87b1a86cb962fa884a34a8c19a85cb9e42287e64058f99a84cbb63e15ae36fa848670e5ad36b89ad17f8c30a39a9fe28616a0f3208481a82cb0e0bca4d5a56d08e4298fea40286ae1e0857aa5648df0aea1162376a071c18e4e3a982de89e6a0331c8c6a1b469ff2998e39a7ec0be1098135a7ddd5275d83e674869ab6f89be61049bf998ac2f20d55ae36b8a62a12b84b26cf662b6b89b1e131a6296b8c4ca13384b66c45ad36b8a9aa6b484d298a69ab12fa9a96b8dd626b884ba7645c0770183fe0fd9c9d701dc761019c616eddc066ed89966fc69f3377860929ad0de43b82ba85c8b222c98a6a26f88d5a7bcaf62b4a4358dfce023b448df23888de276a37d998c1a29988a9a2a888ee286834da7ace6a3b069e721187e515ac68e15a69e31a499e1a77c70287da5c9881c6f28814b3b2548b39a76ca563b68b31a75c7060d164b33b78dea92c69d3863a8850d1e11680a8345a49d75633197519b7cad62c856170bfa6dd57ed61657e6027297a02594aca2a94a651728aa925169cdfa169650b28ba51564cca5e942425b2b5993108fc25a08f62d73b5a2d58bac44e8ba646f2bea46d3d8ca323d85c9b2b89c999e1cdea3b7a7858f7e3de3b369cf7ef8ace886693ba4e8b258e4c9f28e447a715787a5920c666920592f0bba11680a8e5e64b69cb1c18cc664869c737aa9b9534cb227ef94d1a70cd06a6e69bf8dba9a5830c70683043470d1834a2a289d5340cd0223e69bb1d4a459a6dc916a1b69b333b98a1a6bcc46390592380aa1163a98eaa2a2992194dc7063fe9006434a11685ca5362756147303a145a6ac4c26b669a74238b2184fe13e2c869a30ed8469a67e1aa0ab699b3938e8da65cc4611b699336aa091a25c6eaa25698f1ba9e99a62ced6821698785ca8718bdcc468bd698328e863e923697b3d78dee80a9096a5e697f85ca0a6a5ee59629ca279a5dca3a0998716377a4e26198a721b262a38488a5e8a86973310887d9ceca3a9ce643f90f9139a5bc0e2858696b3bc866693169670998349a47ca3aa1c47a73bc87a583fc742a47a0fd76ec4ae76e5fff14e87891a0c6827ff696305f8cce41f695f248a445064c936064695b18d8625a55ce4a953695332788b5534c91653464d7260a4d5a53cad63a36947a519489a52c90e5246947249949da50cad6824693f0efa7259d3c37e9d3693b424a0daa4dcad68706933396a92f2b5a872a4adfee3a3501f3d5901da49cace266621b424a0da870ce5a325a1c17ffc1267ff41b711ea21906bc1ae06d692328580d5a47c3c214b691b30687e6a45d01642f65c32bba5c1a44d12a18b678b08ea789a43ce020eb852e9548521970c25e97068df20790a9168c5a208463b3243a3b298f6203154a201872ca0609fa1c98ddc3128dd804d414c16aa374a7b247a27e331889220590528788a7a279690b24989225e759170bf99159ecc53e9ec69071279c3970adc0a0f39c29a03c3aea0355af1f695ada40c0da11a49a702789a5a3fc6dea2568fb401a17298e68f74338785a3ccff63ea68ef205a63a42382ba8fc68eb91890059fbe7ee55368e76729c0a0f59c290c3c2360c368e309c86fe0d24f873e18361a37c1e207d817a23f88d9585c70658568db1bd87065db68d70f8a6a5a34c54214e96d5a33e72a5e447731dc877a71968cb05c9b89a31c77672a68c30df837a1b168bf1259c59903c24690350ab06990a9a2eca9e3b168b71d48da5a2cc47a14c68af2f38bca26a68ab1b9a8a73259cb9a28c40a702689f1c2a0f5a26cabe0ca61c31b98e8d15bc122312a54a15ba1c183dcad683d673b2b5a7397a2c65aa2040b707b81f606380b6013430f0c39e8943ccb5243c66a32bba6a18a4c6eaa0741fb07e81fe8a468971508785a24c6ea731688f1248e8d82bc53a150943d197c65e82b688b2baa1fd623c25e2ba988e0c7597b22a997a3a04f7b3de83412cdcb3633a893a2a68a9e23a8a163b06427240a4258a4e2928356887857a83da20c3ae380875e18b687f05f907da1ecade85368771d4a07d84ae12aa1c63b38ec9095a1ccad62c7686f1509875a1acd06a0f68672b88e8e2a088a9a18c5461e36307241a3057f3c7167f3685f2baa6c1a16c57a81f68571d083ae155852d87cc24687c474b380874a91647ff2f387fda14c81e24da6eda13e0da953cae21baa54d9c7c5429c7684b8898781226cc8622668471ba8e8d93de4f68fb432f0bf832d)) (q (ReplayFast.packedGroup 6 0x193a0563ed4653348877e30586523f990c53b9c2ba845a2ee2768e9d1c6c66637c86250d4ca3a87641fb0c2835298a82569d8a65e0ca815a96d406707e806652591ce472867e3b9871a163a2ce1b183c211fa15a82a4ee7019949619f81fa3d794de82e94e65168dde3b993e228e943652b940e1c5a1d952bc7221ea54375168ee64f88066525867e07e871e1e8854e50d86423bc94e2325a8393b9c1fa019949652b8ee5530c9222c84ee71c78ee552bd4c2019949607ea0ba539a5ba5038716377867e3d794de3bc8e165388e4e2b5a62e52b8c4e0919ff665454c3019949607ea5ba5038a6619f8f5e537a0ba5398e4e2b5a1b644ba0daa9f8a1ea788e3e3bc8daa5388e8232494c151ee98644741fb07e94de3d7c066834949507ec0665258f5e539947a3b781f951ecf5e53980661ce949507ec1fa53880665258ad63b993e2965a21a51e4ee719e87a907ecf5e539947a07e8ee64f8608f095a7613b9c066525a08e503873e3b9a4d2287a191823c0665258ee60bba0f61c2aa6107ec1fa3d7e08e538947a3d7945a897912e836a93651e608f019949619f8066525855e51e8f5e516aa5e6bdc7361e854d30bb871283d50f328d891a9de9fee9744f5f2b58066525947a927aa6d36dce5e0bb87123fc4a27a3a8785161c9c2918424343c8db5019c6ea3d793e2289940e16194e601994de2b5a49e51ea0e60908daa87c94593d7ca26503858653980665378ad61c1a49e51ea97651687421ba9ca9289cf5e16194e601994de2b58a264f88a3a2c7908e845a5ca19894593d7ca264f8858653980665378ad628e8b1e423a116972945a1d6829237c862e0eb94362cac646429900a8a4424316194e639380665378dde972a0ee1c0a1da44f863618e8a36402943652b82421e14a27896a1c61d3a29d161c5865388a262ca947933dd08e80a82ee1bda0d6098a9592cac0665378ad6a4d911e448a17240294d2a3f86f65034a2716194e201994de82d93e228ea872429900a1ba85421e3863e191aa72516458733ba451019e08e503aa3e0bb80665168cf68279fc1019c066539858650d8a269b193e1289c066539aa3e1b8a08e50391ce472a22a18d8e91161ea3e1b8a08e50385864f8864688a458701981fb82d94e5019ea3e1b8a08e50386f664b8ffa1e086361e185363d78a2639682ee86f93e209986461b2943627083ae01982ae036846a311a8fe5384067823940ea8f86f63968a26179a1be4f8a6fe1b882ee3dc8fee1ac847264b8ffa1e18536a818cba1e0864650d83ae14986363fc857a37c862a09986ca3748dda47391ca07e85863f38f123c68fa208a8f5a014806644a814aa3f9af63bb94e124ec93a2ca6a3f51eaa3e539a08e503aa92516a1b644f900a1c1a85e4f8863eaa6c6ea1e06a9351ea33a51e86ea1d09436823940ea8f94e61c1866286f9efa19193e1a8fd47aa8ecdea3b6a0bd93dce4ea9a608fa8e947a823a0fa516608f1baa4f65398e4ea8e947aa9aa08e4f86a3b8748a259abca5683864f785d8dea3b6a3a28a764533b58ece1d78ed637aa9ea8a7ca2651e609742c8e626284a2751686f228994e6901913e4028cf5289ca2643acaeaa764cf7289945a881aa3a18d863a4f894362968cf6539a3a6503827a9ab4cf747391ca37aa4663b68dba678987a3998cf69024a2751686f21b894de2b5a4ae4f8a29e289a2061e1863a50d824252b8a362c7908e845a25e82594e5090ca662b591ce4728c4e049854253890d6539a406090913a36aa17281ea4522c84a272b591ce4728ffa401a02a845a1728fba25ea1c940e5398a2643a94d253864af2b58a3aa3aaa398a7d4de5168636881900685ca87228e868a4f84e931d78e91534cb2253488fea8f60b782da09652560b729991ce472a0b692b945982dea22503a0ba51e995e1a491ce472a0b6537873a3a460b72b58e5a36a86e693d8e891a5c69681e6097aa394de29991ce4728246435868a82d94e25038ad68a7945a0a0a09651e82ee1bd86e24338786151aa91aa5e3ee39686e280aa1798a7c68a299824682d940e47391ca43594e2aa394de37a854253086fe09c8ad62488c929b7908e424909a80aa0da43983423518a8a302a29daa4e88250d6a8f3b69869aa2c7668966a87296a30daa0c27aa9fc246a9ec68a8506537237908d8decffa94d90ce84589c28de6a770a49fb9a9ce33a50d59bb1d699b97fde70a178410709f81067fd6a6f1cb940da9ac63e83b6a677dd9d9e1279e59929e4a63b46a63a0d9459a97e3a650363b328d88168ec6a5b3708bba38d68c7241a5d2a7b908d1dde8c61dd87727256a571c784813b3cdea3b36a534f8943603894ada93c8a221087e542dc99639190b636d492b34588c624a461727e861603368bf702a8be73146ab70f9caa1a786aa70e6a4b72e84967134c532da8c51a91c4aa70e5c3f1a786a670f40cf03483c60338a21a90c4ca71e66cb9b28361006c02a006813197fc02a0068129979c4821495acf) (ReplayFast.packedGroup 6 0x719843e80d461b288861aa004c1f025a3712d4c3ea9a74b4790a99e1269d0123f09aa9089c3f2089444301f81d28f1401b02884921299fae323a0b6719801a0f28442111841e66d9cb670682272fa88460188baaa85908a326a669006cc8e7eba0b6194809202884a61249c669c285b272d82260069bc1160cd8e15d401b730858220d884600699b5160c0762ea898e42d90223258b464328c110dac0baa9f4227129849271985b2730a70a72d85c216d9c96722822620d884666d81d20918139089c4a61249c662ea82263258c2230483ee2f99c1a13b9cbd089cd9e2ea87be317836a42e8fc22d485822f99caa13d9cbd028dfae3239bde0289c361949c3a12f9c2e10fa839028cc8e7eb9bdea2e822671080a220d9fae6f783ca70e84be70b844210799aa703806202ba905263c07639142277eb9bde2f7822666a99429d442272639c367eb9bde80d83ca02888360899c5617385ba6ee9c3a70c805a0a984be07f9c2e1079c0e02b8f25263dfae6f7a03610fa751089dfae6f7a0360899c0e107a751089cba67eb9bde80d83ca028883602b82266ee805a0a980ee3cd908670e84be70b844681c9c49089cba67eb9bde80d83ca028883616d9c3a70c84be17b9c2e1119c4a2fa8c1e8b940a37eb9bde9c099aa9d4a8fa0f2841e10f9c0e70da95a710a7fe0288bde202898e26985ba6ee9c3201682a607f82269a78f49a56e7527eb9bdea3e8446712841e703a70266a80ae10f9c360f28062211a90770e8e7e71585ce16e9bba70c82a607f8f2703ba69e3c968fb7eb9bde323a8bb194a83b16ca7ff7158e7e70e67039c0a75370b84be70e67037eb9bde0218c8e1108652006c1d200681750b0c0ba0b0812999bc3da2fa80b299b66ff2faa66702ca0ed6aac1fe9c046531949ab66aa84a66b160b76f79bfe1299be973ac99673a603f025880680f880d801ea4a7ebc4caa415b5b2faa0ed650c0866505ae36b89bde1319c396b8c4a21269be9307e6663075897097a751620dcfe2119ce543ddc4a1289cb5194c65271384a272e4653134aa45050c1421948f5212e90c31239c393d4dab61229aa9194c1421949c2d3c2e9163084eff2dd8cb1194daae1289c65050c142194a0b61229ae1194c14270b9bde12b9c39050e65e0248bd205d82fa0508652710a6a22034653050a65e0248bd205d9c3a32b8d0e0529b5a70ba5f60f28efe17385c66ee9c3632c8c667148c467128b9e2f98c1619490ba0a98f9e66aa68e1099c0d3bfc142715809205da65e65b803e3bf9c3216d9bba9d4a7613bfdc5661f988205582fa2f4a5f615e8cb22da8c6a8018ac62bb831a6ee85da265a7fd050c09205da65e2f481420c68f0a122988a6218efd3c2cbd262498963bfd0f67eb41430da809205d814a0be8142997a5f60f28bd232b8cb23438c563198f0a16e83262bba7c23118f521ef90c26f09b6672f9c8a72d807607f8b9e2f98c1642e8f9e3bfa68e02a9c1a10999b5430c48a71f9c5e71d86a62e78be611d8c164308fb13c2e65e2f4809205d8cb23198c6a315a7528fe8f0a3d4dc6e1229cad3c2c14a050a5f6a0ea6fe6d79bbe71f9c82717807626585ae7199c623c28fb21b984753c2c3ca3c28f529a3822e70482a610999ada0ec2fa15ea6fe6ef9c8226586d671985da9ffc6ea1b986765d266ff1229bc29d89cc1997e65e9bf9c4e1229cb99d8c99601966ff12f849270e665f70b9c7a1299c6598be00e08f65d3803a58995be03626d654306aa3318becdf28be65371c19921274c9d227386c9945d12e3dc8e5e275a0d5934c706648a22d91fc9c20ad63b7067a3b589bc70664b86e289b50530bb86e23de48af205889241488ad918ce5e3a9645f94da4c1914e8fa1e2612b1b8a12a1e163df09e81ba7f9639f37aa39d8dde28e3a362df37aa3a18a7e56e8f7625b37a8eda8e842d7299868a0b5573736aa5155c9c19e7f957077ee84f27f956eb09e9fe613ca2590b6c2da5c186ea5c98cae57dcc9e72e553f393a54d518cefaa2442db4b495f60b6953e834973628ea872423a02a51886ee9bf96e9518c67e9919461850c55a1eb56eb1c796e94b5c2ee83d52d351887364b492d6a3281890b6d4624b492d61a4995203eca6605b81720b680fa87a823209da1410b6e2de0b66293297888589acdeaa2ea9d9886c37e0dd861d872cb9ea7960ef0e9a6663055e6328589f21a28e41688de622119a2182ddc2e71984966f860af8258d9143ec76606e8ed22ae8ac223e8a1a0d7423709d8236a9e4a2f1f68a2e2b68b1a9089096085902e43e46531048651827e26a2c7415f80c8c720578481815c46e11a838e0eca3757fdc68691f5d5782b942614f949d74fc24691758a71bd86fe59954e72c298a5538c3da9b254df0dd837a149549709da1c919aca5a19a545b071834d50dd436951a54278454377559d921249d3d503c246654a1de9ff85d14f8c01e16a51cf10083ea74951cb287aa7d3ede9e22ef995d20cc0fa04782c220c4f5f)))) (q (q (q (ReplayFast.packedGroup 6 0x1f6875a7cc594325398d1462c6fa2e0869a2de8e76a828aee2baa02e1b8a87292b9092836918a9de92b9462d0a6402878219190a6402878218d875a650a2a64625a5f23682928ea503f19b85568bd4853205890e40f82b62148b9e191a3594e5c26a91aa25d4e4c6ee8a991f14e3c66e650538b3978cc63a9515b191a7290aace5a1b882aa09986f685a82ee4148f7283d8fee83686b243a89b24e68adea2342ab45682aa43a92650aacdea0a68a3a2b5a872424a0da8538daa19882aa88d8ed687092690aacdea0a687ca2b58a3aa1c9092836a14e36a99fe49886624258dee2c2802600da7222979256a20923694e86460389a5e26582a90a6c29e009804a01080360a6a1ce4e2923a92b92654e2c6e21bd82ee88aa0f618f92cd456d0ea448915a1d9a2a64da938a447a17228ca872476538b2b786e239699863a3536b37a931f3b5a1654a5ceda838515b4a5a6ae4a5915a4e6a02e37aa4aea1c92c642382927e6a0821d882ba2978ac29ee934a0d78cba243a3154a5d15a37a8ed63b6939e4e6a02e1b8a4aea1c92c64299f9a4028e2a65092964afc646a18515b292a4b5448d1224e590ea456529336aa879497cb022ba82fe935521f37ca1cd448d15a82d931e48792924429122845900a97292be37c8a567e6925e1c1aa994a4e0b64c786ea4a4938a2b7a99a4568a5632593924cfceee83852931f2a4a2456521f45687ca487a4a24e2521f8ab921e82d931e4568a5618f92be37c9f9a49786464a4a0724e48ade8f192f31b8992e89b82ee442aa06346a999456e2ae487a0b64c7915a1ee938e28ea1764e58ad6a1c8e4e423909242590a6845a0da40b900a97292be26c938a8e5925e37ca0fa7e692f229786fa1b8a14e4cfa1da3a987821e1a99a36c8dae2768dda1918c5a346907a42f8c164da990a892639785d939682d931e8ab921e4e38a3aa1c908e845a5ca4af992e4bc858e19887428cea7261b1929289dc4d61ba864614e9e8585dd38e89da2ae487925e85d92f239a8dea2c2a0b64c78a3a2b5a872423909280a903a0bfa4d62bb938a4daa20e4af8f3e18f9fc29238a5e2a1933e6429ff21f68e7e22a62774e3a1764bc8e6a37aa2768e8a1863b58cba4e4a2ae4878a3a82d931e2b28b1e42690e64da8922a1b61778ab921e82d931e8e5925e92ba1764af63978ab921e82d931e0bb86f683d63870bf87698abe2ae4e38aea8e592beaa0925e8e193968e9a6c24bc63c78ce92f18e5e2ae86f938d8e1e2aeaa3938d8abc7ca641938a82d931e26087ce299a2ae4e5a402539827a4af925e1bfa4be7ef8a8a424a0da95393698abe0b64c7a2ae4afa2e716498ad8abc7ca641938a28aa0b64c7870296362772c3830a935626719d839926dca4e26d61cf2c08a569c860b726c938a834938e19fa2664bca0ba4e5a0b6497a11e87392bd82de2664bc867e0098b7a2d8872252ba62a1e88ef215384de0e68ca6801e00682d626726c938a834938e2b38a2a19f8e5a899925e1cb92be89d9396377870e449936a23f990a24898d24e462773b7873e1ea62671a6a0d24e3867e2e0804a0bba2669ae939689d92be16a870a8ab995e50387b58abe0f64876277834938e9ae9396899867e1cc87a9899cede3bd93969ae938d833cdf27e6cb0e0a4a7216e4c6927e6503f28da275045c11607d4fbb1bd97992c5cff63ee499b2e6884626342a328c896e3248ae2224890a2bd88c234388161f6a34644488aa8338cba331903640f903a3028c0e34882ba40b90664248b162368852266817a0a882a636a9072373a26652689565aa85521a19b91899e2665ac8a568e562672958eda38c511320587da4445c57026839941dcaf62249076715622fa1c89c28cb6197894a195159c5669db61f73318ee587bc3d27a3607337c866e81c61cb37c8c4619b8e413b8c7668a94b373b88b3526dc25226d4a2f2b38a36246a77e28b610f94da10d3f5c2723f5a9f186aced6a0d60971c0a36e18fa22d81cca563bba9ad7f6c6669d15faf2428c92393a99a3318ee64425c5740d88b570dcaea8045c0f06ea2ad6eec4fa13da6296a1e1f63a959e3195a1cd650c29237ca385403ca564038946310a1222b9a505632c7629ee50cb1f69cad422dc1e1019bd9421c2166a15013157aa1d1b6c47e1b6427763285d5041c11e87b81060b282769764fc3018a1c93cfc036012829a9c84f3777c83fe7764f334739a053c9c2469d34e4737a8ece92a8ec5367cdea82599e1352c0e28994c7b6f683fe7074c5f0bb9fd9304c09e2004bdf86aa51910fcbba3528ca503ac0aa21180ea95d8c210eacb9e20f8d1e1f9a916304401b7eb801a323a0b5053cbc28f440ef05188c63cf8475028cbea0fba665006c43e00680a212484a6323865272b9c667258bde80d99420f2844610799b672d9c1a2fa80ae0539cb2212aa1a42e90ca3e78f320ea85ee72285b66f082a601680ed053c092076a3fa05d8c7a2bb814e0c9443f00680a212484a67eb8c8e82d9cae) (ReplayFast.packedGroup 6 0x1cb92d147dca2a7fc50533319f3d17cdcaa70f9c8d0a6d39e650934903dc0f647d829a47c85f2414917244891da28ea78648d91e50a6c0f647d829a2de8b6232c86e657d93850a6cede1cea14103dd1f60a691ae4cc85f20a693264c58ad244888924a4930e24390524838af6396931e49282ee898909203d92954c7d29237a931e0a69316448930e414920e4cb82a24a5c9b24c85293414829a48385f24c98a3a44899424cb9237245a93947dd05217c829a39791f64c9920e46b8a3a48d924a87192ae377870e4c991224c58ad2964932e650990a4a45263423a7ad48dd0520a691f648385f2534932547dd122009804a010803648d926247d93524a5a24e48e855a19987b23bc8ad649aa3ce4965353466872e4605297009804a01080361cd872a48e51f748d91f6498929646093523bc867e404535348d91f64989296460873698a817a44891e62458cc691792f326c80654a5ca3a448870e3778e5e893925a24192932b49125498d23617c91da893926548dd1f60bb826648da30a17c94d24b3523719991f617c94d29d191d947dce964148b7a2db917215692363428ef289391f68e9a48248052374149236480a3a689391f548dc55a4149122199872a48d8cc648b8ef21ec5237414a3b647d871217c92261ca8e5e3a99f8e44b8ef2836a93648b51cb37a8ede955518b6449acd414d236462905209186921a6804a2e085e616a82ca9be85d1414d2361a4869a0128b8246285e616a905229980262de80422db8b6200d996a4728d0aa9f8a1e09e8e3e06fa1de09185d2503839a2de8042109a5e5472cef2472a9e148dd0520a691ad487e43e897518b414829a46b9052462921d049c1263139939487d21e414919a1a482828be521f414919a0098b6262b839a57a518b1ca9199414c5f20a691226e493164c987ca641932228a896e396a8c60bbaa8249245f30a6869a4488b7a2db8b622c085f262ba0d246b8b3a4c5932e3288c92aa389d24cc8d0a492876a1c48cc67e145f30a685f2834869a274924917cc29a44885f28348af60bb889248390523dc8a568f592964cc505339687ca03d8947928932117cc29a83493150a6c5f22958b0246289460bb829a448923641492023cf8dea8689231414d21a1b88b7a2d888922b8905248b8ca27eb9c9a32492324428eda65fa471414d1721bd82ee48782621b8802600d8eee0aaa072254921647e81362409052828840e6a3523717c912248d86e22c098ae1f2986a641aa8e3bb92c60b692da2b79fae4ae523717c8b0262b918a25182ee1db869a61aaa8e1da9236868922148dd86a3bb86e21bd8b7a2d88c963299f39488ceda3bb93bd17cc5f20a6922646289468b992ce09c82ee1bd86e2828863a4a6a40e476518b17c829a1a6aa8248989d32958b0e2608aea0bca0e23b6996126dcadea66494744885f2499829a47d894649a803601080260128b0262b923a1bc876e1a68b7a2dbaa8e49b8d0a1da8cc673449473bb986917cd12225189d23968ad617c89b61bd82ee84e918a09ca2e64b649b717c8026012804200d922249b908e845a25e8b9923917ce40209887ce2608a665398dea2b586e23968af61f28026012804200d918a48e86f2488908e42490a63fa82ba836900a3a3a14e1e1878236a863618ea9fe48d8ed626d869649a92624958d1a25b8a2a205a4fa41c8a8617c86ad488cad698f8b2249588fe6399181462cad61b88e5a1bd82ee8359052452cf723fba0da33de88e1ac49d3251829a44891f60bb8e5a1b88ad6096923237a8cf642389d280a9fc24804cf798f914a2c849d31d78cf5251c29a44889d22b5894637a89b2488918a424a0daa4d931e48b518b98fa4c2452d21623f8916634922d3fcc906a7b8e77423a6dd274c29a1a691222de8b823968ad639daa8248c86fa0bcaa0a2bb92224868a2a24188929eba51e449908e48089da1d682ba697494709ea4010aac946634429b0aa912246293521be86e2396aa6a0a68df227492f218d864645282ee3fc992ea81a0f615e910a331929a0eb862a4ec89b227e8c464e6929238f514b4bc864618d8e5a1b8aa6a0a686fa1ee914a499923628ea872876a0c6423909642989e23768dd236aa11640b8dee402a01a3a9938a1e19256332926a14d88520eb8c46a4052f31be86e2396a72a1e0a0f24999006270a985274c9821a682aa2c091222ba99620b88a5646293521b88e5a2bd92f22248ae27eb89d24cf9269274c6fa94589d23d152f3260869a0aa8b024488aea65882e246293524bc925a9caaa061918cc64e489b24e7429b009804a01080360a6923a373a6b54bccade496a72a4bc86464e0939381c928d4d4d26e1bda16a0bba72a83d8f7218f86464eda0da4b692a281c93be7269385462cb820aa869a2de8e761b89122a828aca2ba8aee46293b64e8938692b92da8338a5e4e49366225a12e90882a68ec518b0aa8b821a68b7a39daa0a2bb8aea1b88e5a1f286fa462939a4dfaa6a4b3a0ce2979352)) (q (ReplayFast.packedGroup 6 0x7f092a662ba83e4818e4a0998ff23a0833e25d897a2ec8182a1f47b30ae8dea2bd873a3b791ca3b19f8a95c8e4a0ce89c91c8c25a00481260d18dea44889061f287ce82ea9ba32e8c921c88a66a3b8a6a180930e34e811e8e2472332489062b487ca1f38b22a3b8a6a42390963508d3a0ae8dee302a3f227789be180920e4c38a5e22080da04882b61049285180c90614aca6aa6d41270d191220a680f64c0a0ba4cb89062b48b22429900a37a8b0a1d4a9ba82f8cbaa3b935629781268838f3d049ca5e1f289821f38b6e00d94e604781260b688824a783c61bf8e2618e9deea069a590d1d1220a680f62de8b6e34283464c093be14a932e1809b9248b460314a932e2418ad22bd8a3a099a262423a02a8459fda0b687167ed8dde0d28a7e2a2a53241c452b2418ad21c18b228de908ea75a36e05e82da8b9922e215929e154a80d0d1c3462d88b7a32a8b123be8c9274343479878c9a44889062b48b22424903a22488b61569cba12e9c790a6c0f6491925a448829a0d1a9c649b43474e892690a6c29a2de8b6e49a91224968cba3428b0a37a91be24187ca1f3a8ee29a925634e8a5e3028f3e04788810a6d26a448925a24180f6491829a492834632e8a6a9c743471d28ead0a6d26a44880f6491a0ba3ab401309680f64488026012804200d99420a68012496924649598e628d926e158a7ae42390920aea116836a41205e834648e874214b953e53492490d1d8e649b834697292490d1c5621c795f5037d3166e49219004d12203d825a650990a0a687b22bd852a4c898e60d180124c393164cc92ae2058a3609c8716377a7ae423a02a41c8a7e8b84013096994264280f64488af61ee80de4e191624d992da2b4881628d82721bf8b1a423909680a8fd20ae8dee436a2e2060817e29f82e61589072375860248ca96e18fa51a0ad805a3c080123e68f129a1858a17f46034d98a364e18ad22c6909240e908e0ae87ca641889622b80da8ec40df09699426428d0e44880de18093364ad8ad2a6f46031c19942642a63a423a1168db92ba480856218089e28cb46032998ad298e909240e908e0aea02a28d91222058af61f289822db834229f990641c92c637387da28b989e20c88ad037c7063328cce1ee8a3a099a976619a97ea5e8b264ae91524ad913a423909242588922b488169d0a9d6830903a40b8dd206082e621480e203743476399942343834628e826618088ce4538b2642388d2a7540df1c880de21387dea58514f4e193669eb8816423a02a0ae90da234c17aa1548cf09988ce4e193664a88ad203886467ec48cf0998a3a1ee8cce33287066198b26434a97ea5e908e424909644ea9d6830903a40ba742060817e23488ce29c82e637488564a3928a453872221480de41f87de21348571919ffd180c26628e829e0098b6200d930e4c588162b4a7ae423909680a82ba40b8562436817aa15928604d839a03888567ec841210199d50d1c34686b920d0d1d8e665080262d880368b9921648ca63a1c1908e0d185621d0817aa0391fa04d839a14ea4527af9eb636086014c8d9424bb92ea4b88ad228da7ae4239092425a116836902e37b85624c893063338cca93892a6634a2e648158d31c18a364558d0e1ee82669d08dd221480da03892820eb866e6465323a5598a114ae7863bc994214aa7a64ba452b2bd881628d93224bb93069eb908e80a82ba904817a6e49206099852a1bb872a89e92a629f8dde41c452b15c8b7a14a47b3650997e6399ace63485723bc9a8e2058a36a3b871e1ec921aa1c82661c7908e80a82ba69790d96a3cef215c99424cd8ad21c787b2485a26242382ba95c9a5f05e95f5634d8d24cd93664c38ad26978b21634e8ee6349a8e4c55acf6509acd0a6d94264280f64488cba65f829a6b3d25aa3b92550a6d9420a6933632e990a03d98d26a393224c55a8f98e9a5f94d908d0a6d94264291220a693233bca7a50a6c9b232e9942343932269782ba423a7ae9308a360a65a5f32e9942343a4260a68cee84393654c8d30e4c8a4268fda4c165fd2ee4ba993b28da4260ae9261639cdea3b5a9e9634d2ee8a19385503cad2224a6323b98e9e42389c22c651bf32492593abd3a249b47238d68b9e2e588a9096c0f646f91a250391e60968ef23ab87229dc4eaf46f91222418ad284f91be50391e6096912224180f6468a0ba47c91823bc8ad26348cba639919a37787168b88a8a9318eae1a4913a45ca17289858e7241a4fea3b91b5634c55e03d91a21c7803601081be57dc52e534cef22db8036931a96a1a383c5096d12224180f646891ae53491829b79092836825a57aca8a953425b096a28647c54d303d91a2448935247c91ae2418ad22c8908e845a5ca83e9199503d12246f89062c48b7a2d88d0e2588ca23249cf14e8cad29ac539f3318dde3a751cb32e8cc647293054e4cc0e21547b31a487b14d4cdea3b5a3a14d2cd7a73e5063418a9994c7c2920d652d37969eb21249f754a5c7628df5293) (ReplayFast.packedGroup 6 0x342c292067835d330c93e8d54cbf1d3a41d161ce5e1be878283c85864014ca31a1a625326cc723e24c671928fe63e84aab25f89fe27a8aaa1ff808a2214c032fb8f592eccfb23f19aa92dbc08a2aa4b1b0f5a6c92b2cbca81b4a7f29f98de12998bd29fc4ca125991d24ac8a224a4a7b2fba68e28be8f233540e730080e5278c842229942e31294a5277c9de2788a2e12f84926c04a2f6c2848a6cf49e327784c212384ba79549df27789e26be84a66c449e313484aa78449df6c79e1e1289ea9274e9d6423498f2858ebe23a46c31e2a09a3a946bf1b086bd24ac98e210901a4168929272c7068de4617287861526fc7567f8407301caa1126bceee403498f2eaaa4d260cdea3ed456b3bc856925ecad247d443f319843d25dc67a3c949473b6a269237cbb226348d3021a9f9226d97600441630588899233e4ca8a848af537a0fd225cafa29e48533bc9931213cae2a5448332b6a3451f8ca3a89147df048a5b11eec0fe88047b31c19fcd1cdc2ee2b586e2a3d47230f0862d169ce6e16946032bb880d164c096322a5a691e45736f49ef514acbb242d43f70fd852a7f784121039a0914ac3f66809dda1059df10fdc3f614a83e20f99a6114ac3f668d83f27a343f70f783ee0fa9a450d2c3f60d2a9f60f783ee75743f714a8f360fd8406778452b7489d1e1049d290d2c3ce0f6a1ed0cbc90653642ab74082aa3468d2273f42ab71e8d1271d42a37449b722319cf909edd1273e8d16743425b34190f9080c76634181ba8a790fa3aca4a5060c91614a417f009804205d995103dc30a0d5a1b27f840df26a85ce26b406f09ea561004c01283480de03d806e491801229591224929c3649a817e49b8cc64978e4a8c388fe4968ee6442a54d01bc06e060825a080817e4cc425b0048aea01b801244882020968eee4cb91ae2c082a262ba01e4ab930e99893150a8c7ca251920e96b930e0a89315096e6ae00442038348011060c06e00480f683492e101bc01203d818201b90ea4c1406f060801201b9122080817e47ca312252832e34387ca225a61e6619ce5080cb0262b87ca0098036488a08648c93be0aaa0724e193664a8813624080e247c895280588966a24183060801201b8b0262b80f6448802600d820248193020aaa0724bb92ea4a0813624080e2468895266f4203004806e1c18742295933e987998673341831c19122a7281273fea89501bc01203d9122009804a010803601b92a6049a75e05f92da1c18cc63938ea644ba0da95392b905fea3a00441272ce919901bc01203780f601b81264c186fe2c08982972913a8298aea65882e28b841272958b0237a8eda61a8f3d01bc012a8e80122958b0203787ca01ba85e3cf923218f89b247ca5ae8388b3a98799862258e0e7c6406f004a85e972913e402913a829913237b912e8368e4e1bf827244887ba7ed834a29c8a7e0ba818201b914245c89b2019863e28c8fd61e2a46e94682b620583e23ca406f0048a568c38952661a845004c01203d92fe04993b61d4801203d92fe04993b682e932637a80de49991228e7a45a3b58cba4ec8e6a2c2915e1ee87d226082fe2b1937e6618aca2bb889224286ea4e6a71e43790e243b82ba40ea0da95ca2ee22da866953a756060817e277881a01b87e22a28e52395899641fa85a080412700480de49980f64bf8b7a0108b6e2d880363a5825a4c9859218093b23428722049873606fa6464df8ca21998c924b387167e141274ec8b7a2d885724b387164df8ca204947376eb87164b3866676891d91c8c012096932603d871e4bf4603004825a4c980f64bf871e004825a4c98ef297891d9164c012096932603d92fe0379122010803632e8cc64ec8ef21c794d2157a5e206f852d15cd3b22de8b6205e91da156a80e329929a325853e7ba425b00480de03d92fe0968592163866262b92261d0a33a9c986c689d9299096d2664b38e4e8db910a953937d037c01209685720378a5683380f644891a2466a25a47c860270d91e5180e5ca44d90e63318aea2cb88fea1b4573037857283491ad15cc012096c0de47641273249f85037c0de8ac89d1037c0f6004a2b24bf4013096801203781250d1cdee94641278ac80f63b89305037d12209680120378ad203d834615c8126331930265092ea98f908e845a3b697292a5049c9062b4889298c81263aa87024a9a0ce297a8ee4ba457344880f624192e215c8e4e50345732c389822db8cba33193021cd85723bc819e959901214b8a1e1a386150d1c25a8ac80110a6c8dea6941272418ad227089da2c6a3f68bb40df03da2b24bb40130969122004829a049938224583464e186024c580de423a36e7f692b9037cb2628e80dd180c916a728e750d1d1224e0891603d92ee37aa0baa6e931632e8529049c25a004829a03d91220d181261c88b7a2d88ca232489062b488922c8a9aa423909240ea0da22a806e1ec92e21808cba32f8cc257a89062248ad22c8909240e88aa836908e80a91562c287ba))) (q (q (ReplayFast.packedGroup 5 0x4dd8ad6296964e1c1a49e5dc86ea839824236aa1f25664a5b01b97728a6806501bc75a1be88e2566806e01948e301993764db86e20909832397a3b6593a26e88aa5160bb85361918feea8186b25b18cba11ca0720eb852660d81a6331982506dc742198a78a3e5a77606da151073caea295a0122cb98360198e4e24f982633181ce59387061ba9a851fcc0662ce854260d42433938ad628ea0c6a1ca1da42390923748dda845a0da3a9a99a2e98c5a0904307844863e89c41cf4de937229d913a85c81ce60c8f0ea1c959a28d83065fd41cf4de93721fc959a29681ceaa147f31fc982696b97f62058a7644d90563938a3e23888fe8c44f0f29d913a85ca91d29dce4e9728ea65c886eea9d48e323588e229d817a3c39fe60a49721488d2224899d8e1349add489c4ca1339b39488db4e76f84c67da40df81480dd486e1e229d8f0d3b9ccc63938ae232488923b990364429979485c7124e2520f28f80e24e452078a599dd480c3da77a51fb6a09d9e1029f7147dc1f201f81ed472c74e33ca5a946fca3a82751632a886d5145c51611a515f19da5f5454c3e6454515702b8bea95f5153152a68103ac06203a41672a68aa2059514f2118055450d142453849612b9c2d453dbe21229bdd450dbea70e848671951239e89122a0b9eb1448e5221229d6543ec7ce1f488ea00450ef50d90ee43e848a12f9d4943edd621299d3543bd43695184ca6e950e3113a709436c59a81a50cf1f387d200489428f250b79fb9549422c07a2eda6c941fd07e75a9e261219e8541fd07e78384ae74e507f125848a75440ef31880ed416c54a3004aa733c80122a9502b2bda821406dc2a72150130069ca1222e41a222500f24787da22c4ff30069c4d3f5ea0e2b14fc72818a021894fb7224883137fdcfe739883e73c46d30bf86d133fccfe37fa9b93eccfb24229c153eccfb272783d26fe4fb30f683ee6f94e57174923e0c9802e58546ab50f892250b45f317c86aa39586a270c4fa337a8ec53e5c58e0ef861d261c59e2614f372958b2d3cacad672689229104f272658e813c4c7863fe90063c0e11685ca22d3afc2ee1bd90ce1e04eb32978dea3b5a2b9015c3f20158f953abca862a2a37622d485b40a8859398ce62399a15e8404e571aa9c8936fcbea2e8a0ed292ce5668149ab29289aa36f8e312f0c2eea274bbf7fb8e8126acbc22ef89a93aacb96316a3e23054e7737a8a569198bbe3904e573959dfd119cbd21194e571029d25) (ReplayFast.packedGroup 4 0x59388e25ee80f6566996a3b7937a4dc898239187325c8995e36a812660c8ad68fb8f72836a59903dc06e59388e25ee867e04998322b582ee4de937283da5961bb90928b5a0da870983501bc06e5dc80f6073d0565ee40f703da8ca01940f74de93721cf82f20d5a542864406f1d580f65ee86ea01b4127073a6ae3ba97ba049964e8969135073e6ae0738ef65ee41cf60e87f207351375dc90571b8806d3c3cdaa8534a776789721049c12683497b901bc66a593806e60e8ee2019406f01b9722393866a593aa6aaa09599296c28219c9e9519aca5a5c888e219a4a5b0499832238983a1c1a976377959a091868a8768a365fda43a01948e32389836049983229697221bf8a76aa5977129dcdea0499832238983629da9b9296c12660c88e260d8a5a5dc874a29dccba34181826094a5b049983223898361bd82ee1cda0f61518a5a56648e3238959a4dc937a43548e3049983228e88e280a908ea1c48e385a88e1049c12660d8eee8758065296e6c65b1412704990ea60e412701b97221c1a36e04948e38a1977119ad83a01bca765dc86fa238806e5668066593a26e296983219a96c61518b3a60d4a7729d8a5a60c4a77874964e1ba87421c19ca9296d36e)) (q (ReplayFast.packedGroup 3 0x9da959901bc06e60e81065dc866a593872e5c8870e37781260d4983119ac1065dc806e60e81269ae9831041c1065ee866a593873286695991ccc12660c866a593a0fa5c8806e60e87023778351041c732566830e299867e04998324de93721cf908ea1ca6de28d88fe5fd885260d89166098066064881e87a810621e473f1cc959a96e964e01b983a8db8a751ccc67e01b983a049983228e873e423a1161cc964e0c2a0fa52b97223bc9836393939e95698251cfc126a1c98311ccc06e60e812660c99e2a5d972103dca6ea3a406f01b964e23897ba03da0ba5dc40f71b9806e) (ReplayFast.packedGroup 1 0x1cf23e8011049cdea3b4410728789fa1a18c4638f40f71c08a3a1e080f6a9a406f0419772073866a593806e)))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(4,105667),(6,87149),(15,42803341),(21,7225218963977),(25,55648340),(27,55617612),(28,27016025885205),(40,3947878655741455),(45,1921962380578309609604),(50,4439367835568381575),(51,2273100658525699920039),(52,26757124263),(55,15147331850405),(57,10382141768862724),(58,3947874490523145),(59,3911039375384070),(60,18151616032777),(61,2291245969630588441),(62,6838434352407181),(65,32812389015),(66,8177644760814215),(69,7332185669703813),(73,34291178686),(78,13766483845257),(79,17626476175935),(80,46224528),(83,31325260429),(87,4511953608862430379),(88,54105771),(89,15209858668683),(95,51196560),(96,7780090289729),(98,6838846670840452),(100,27835835019),(101,67239611),(107,7296518382493316),(109,13356725257360),(115,16382399448718),(126,6838850027077269),(128,34279866010),(132,12252775786643),(136,18973426985476),(137,7504533933577),(140,6836921314907270),(141,78483),(143,14663329325702),(144,1173118605367054451737),(146,64072345),(150,34290114207),(157,4403726887793812130),(158,17624191836273),(166,2291705569792269838),(168,17624184462415),(170,16386971754609),(174,211791),(175,12528190827145),(176,6520674013221508),(178,24736245896),(179,28639315097),(181,20574709896),(182,32260022326),(183,196383),(192,21380015758),(193,2292125579200978969),(195,49099411),(196,6838640511356036),(199,75916),(200,65874060),(203,4330713533588480589),(204,3500750621911618697),(207,19657937923086),(208,19662099985430),(209,14818676701934100),(210,8175442374248489),(211,21381065870),(212,8743236697113),(213,25543128206),(214,25543126158),(215,13078081645710),(216,20079519484420),(218,40178311),(226,31455794829),(230,30645766788),(231,20210784423430),(232,21516454481445),(233,20217226874374),(234,2003299613900048900),(241,15829951401606),(253,8175442374234153),(267,114353),(271,62773993),(272,23794096777),(278,15347163402375),(281,8354456611933320),(285,20492646372874),(288,31455794826),(325,4186073337319202440),(330,4124415236516356),(338,20287294825000),(345,25953915537),(346,63275689),(347,8494029228561041),(348,4620284497895664176),(351,21035958691349),(352,9056771813757072),(353,2291247825728599608),(354,21043475932690),(356,4277589541349825160),(360,6592073953781907),(361,32812922551),(362,16655125669522),(364,32927468173),(367,6836920775150724),(378,31733932196),(380,25548117051),(383,10911423485731878),(384,30659676804),(389,4151137043749097111),(390,1050361397559950229449862),(391,13081444705446),(392,13081847623345),(396,223),(404,61953164),(407,29039080084),(416,13835337804948),(421,16937793180313),(426,8455813526233640),(431,4006951489216804523),(432,2292128671981924400),(433,25550480554),(434,2292129221326943254),(436,33604335274),(438,8812267649721498),(454,13288408442006),(456,8671255282675350),(459,50687647),(461,3417359195594783),(465,25146769038),(466,34288006839),(476,23639391801),(477,25549692993),(489,63275710),(492,6768205724679711),(494,27961664135),(503,8494304110138001),(504,9858297498448404),(505,11406618723912196),(506,5782117830693),(507,1804400570150429700),(511,31865278661),(512,28506688132),(513,30654171780),(514,15696547383940),(515,30657317508),(524,1948551218563944980),(531,22825623917580),(533,21998972981785),(534,7497655012712286216),(543,15970888681608),(546,6838846670840964),(549,1173497929596658815510),(550,59082385),(555,2199276666274933978254),(556,11688643994617868),(559,31858448010),(563,1796772562376708933335100),(564,13766353039497),(565,11759150178276422),(566,11757088458443790),(567,22280832846357),(569,11759150042745870),(570,16383207118022),(571,14321487285390),(572,16383207117966),(573,16383207115918),(574,16383071587470),(586,2003438906652758532),(588,32400839310),(590,32405567695),(593,66962110),(605,50677401),(606,7984500742729),(609,17212950832827),(611,8989016565060799),(614,11407790846519817),(615,11969020535539732),(616,11970670340647444),(617,22349548643861),(618,17625263749333),(619,32405557944),(620,213),(621,26130475166268),(622,16799417840788),(623,17556533231247),(626,11302923857330719),(628,24275037994510),(629,26267917777943),(631,31721608332),(632,2227035087859840195081),(633,7588219999861902358),(649,1750639673706313776),(651,10387101273607246),(658,4185192348230111782),(662,16929599608473),(666,25372276334671),(670,2021525393107865103),(671,16246161098813),(675,6867784797507851290),(676,62245035),(681,16662522611874),(682,16317709918405),(690,32946380525),(709,188203),(710,2003119356790968836),(711,47270115416),(712,47270115408),(713,47270113360),(714,47395918361),(715,30256771280),(716,34418833624),(717,34288812751),(718,63292049),(719,17556276621496),(721,17623372870292),(724,13690644608066569),(731,31865277065),(748,20562842248725),(751,24274380314716),(752,6673722523161),(759,12426139399893524),(767,8142874722520726),(768,20218438504487),(772,28506688149),(775,4511425704496537741),(776,24754071572520),(777,213845),(788,8460429710954664),(791,1587452561877381652),(793,20280850541608),(797,1201699009486669683989658),(798,8174203782320678),(802,31865277069),(806,32274502315),(808,16937800544425),(811,123117),(813,59091664),(815,1792708578486483756164),(816,15489711547016),(825,37821063),(829,1797397603307886645895706),(831,66965179),(832,15902035250318),(834,13081304183953),(850,9856648233628182),(871,2365785408869735941273),(873,17626474052795),(877,8735442101279),(879,3947870597958150),(882,60141781),(889,17005177570466),(891,215833),(893,4620674625356528802),(895,8319482700290121),(909,34423820472),(917,3969724634148972676),(920,4620675312551296162),(925,17626471711416),(929,51033200700),(932,8987502851485346),(935,26267917806702),(936,26267917806654),(937,26267917802558),(938,2273762504387906600),(939,1948797509164873228),(940,34289607369),(943,1750638092486471711),(944,17626477227246),(945,17626477227198),(946,17626477223102),(947,34426707134),(948,17557085609150),(952,66928273),(953,4060742678449528397),(959,63822564),(960,29536120783422),(961,7154040715702963204),(962,22348889886760),(963,26146308653627),(964,4475089784961072),(965,7298155903778819076),(966,207637),(967,7335878509758284834),(968,13481669346733064),(969,6849771361071827477),(970,7778340209211),(972,2996169743513440806),(973,59095248),(975,4439367833563511960),(977,7516303143849202714),(979,201493),(980,22853739020),(981,204565),(982,20217230544935),(983,2109693852525801490),(984,2092913033848825864),(985,19318913398840),(986,15240887951174664),(987,4474699542047),(990,1173121463805031446),(991,221983),(993,27020186634756),(994,32274502889),(996,1034912775658805414404),(997,13081847623303),(999,199463),(1000,34426713278),(1003,199467),(1004,15967658264617),(1005,1948551218833166868),(1006,2347066505970300780063),(1007,4006951487064061066),(1008,22279223282185),(1009,14525359287986),(1010,8354875116201114),(1012,211767),(1013,2051559162478328624266),(1017,204601),(1018,211771),(1019,213819),(1020,61953066),(1021,208751),(1026,222017),(1027,5984763572326273548),(1028,31723705400),(1029,201541),(1030,17615851964457),(1031,7046231695331848),(1032,207685),(1033,166693),(1034,14680278366460442),(1035,215881),(1038,213837),(1039,32394531464),(1040,217933),(1041,1173570164832289462796),(1042,23450417674300),(1044,4294120618514480188),(1046,2021522503670976551),(1048,26336633600060),(1049,215893),(1050,174925),(1051,17555867407561),(1052,7444104811786046486),(1053,577126495305366597022732),(1054,7083676930625537058),(1055,12668050688056),(1056,199535),(1057,10765),(1058,3910212324706831),(1063,24266715723320),(1064,8174891275718697),(1066,32400837777),(1067,15594727956),(1068,8988677403673762),(1069,3826102160669832216),(1072,22832767501),(1074,13480446169660),(1075,63276689),(1076,11300861057187350),(1077,17555863979161),(1078,33604335251),(1080,31321311885),(1081,217969),(1082,130785),(1083,31721608356),(1084,13039342139),(1085,31183130637),(1086,62496963),(1087,5984762472143557700),(1088,6038629745811559436),(1089,1016519721563463126084),(1091,22073471694875),(1092,3983404617734729),(1096,34405962916),(1097,1173570163732780195902),(1098,6838365632402564),(1104,46224548),(1106,2649308772426385744410),(1107,7224816310793),(1108,3947873821806095),(1109,1034912703361620644356),(1110,4474695597593),(1111,16312468589197),(1112,17209580414122),(1122,31720032396),(1135,3419213807233032),(1138,8493755156741774),(1139,5851883828957705),(1149,14317311564933),(1150,9023164220733481),(1152,3320497155124253221),(1153,2996169749554024996),(1155,5912704053336625689),(1157,13449172698822175),(1158,307644377235611824921538073),(1159,4475093413557815),(1160,16248978085992),(1165,7778343099963),(1167,6556962062936210),(1176,28325466644045),(1188,16518620176438),(1189,17555458440846),(1199,11266773109199385),(1204,17623907652668),(1205,6674126224921),(1212,73812),(1223,25549422222),(1234,16593258111568),(1236,34288793247),(1242,66970271),(1251,48059039),(1253,1173064704009599479321),(1255,13449173915704887),(1256,8742565617229),(1265,3031776884938793496),(1272,16655125669509),(1302,6238580965450381),(1304,17487018164289),(1310,99926616),(1317,1182643179314186465122948),(1328,24204447889485),(1333,7895474917122637),(1336,2003299470813699588),(1387,2069859743371461167640),(1397,6556063871077508),(1402,51022955035),(1406,8949636802314815),(1420,2346201817042747686455),(1446,8740414977567),(1466,46481049),(1467,55677125),(1473,46481046),(1481,41757841),(1485,23397530905156),(1547,16520375747153),(1557,16312470165133),(1558,29976777892),(1559,8351983786350221),(1560,34418286756),(1561,8465531026969),(1562,67224217),(1564,896254645896069791254),(1565,25303962918960),(1566,8530729726726818),(1568,8319481066590729),(1571,59091656),(1573,64072357),(1574,4300479372765716),(1576,34291180270),(1577,3357093232096595999),(1580,29046966420),(1581,55937172),(1582,5922471102452356),(1584,31319214733),(1586,17626474049183),(1589,128660),(1590,29576481434),(1592,3753896878680609340),(1593,34288819387),(1595,181069),(1596,3806589404092940),(1598,12185801661065),(1599,6597218146120390159),(1603,9023511720973965),(1604,31720020005),(1605,65631907),(1608,28398218411039),(1609,6891571704803900954),(1611,55465244191),(1614,7572182309449),(1617,26218941065),(1618,2199422119911302156368),(1620,78476),(1627,51191949),(1632,93849),(1633,63014509),(1634,15829951401609),(1646,54357663),(1656,50689719),(1663,64072388),(1672,1921998196476869644842),(1716,31721605260),(1720,44648461),(1725,25952346271),(1750,3947878651284998),(1759,8315216172996622),(1762,71813),(1773,8598477857663524),(1774,62743199),(1793,15967660886057),(1795,54359711),(1805,123617),(1813,30645766805),(1830,26128587981371),(1846,34409579057),(1847,7331831453358665),(1850,17618523433493),(1871,44380808),(1877,16518488334385),(1896,25953136785),(1902,9021514938612273),(1944,34420657817),(1954,34273579670),(1977,8493819694731312),(2021,16798747553943),(2027,4476192924932668),(2028,1750639122732821512),(2030,49888918),(2031,92324437),(2033,25953123990),(2034,25543124622),(2036,24736246920),(2037,48050824),(2038,50687633),(2041,41757838),(2042,32400839327),(2045,34423825065),(2046,13353362459780),(2048,8847113526539938),(2049,61953188),(2050,16383207117454),(2051,41755271),(2054,32801910441),(2056,34410422441),(2057,17624055783625),(2058,211743),(2060,53310635),(2061,51728549),(2062,2713671753022998),(2063,16798205683853),(2064,14937676148390),(2065,8600954452403366),(2066,32274499755),(2067,31858448013),(2068,52529829),(2069,310046869296559798938514302088),(2070,33604335282),(2071,4331810036355540122),(2072,8354394079863962),(2073,32274502821),(2075,32275028708),(2077,8317829131065424),(2078,16937793188009),(2079,34275423922),(2082,48050836),(2083,6838846670842509),(2084,26130477267004),(2085,4472889415843353),(2090,32799815351),(2091,2365785408875379393698),(2092,4439367835568378503),(2094,66945723),(2097,8742968261692),(2098,26146316539996),(2100,115393),(2101,19662509981206),(2102,213885),(2103,24274380306492),(2105,4476399750772767),(2106,2365785584796439774370),(2108,2292129221737740344),(2109,6674118882329),(2110,49114783),(2113,7048441742037636),(2114,57750681),(2115,4475987439157791),(2117,211839),(2118,51430864984),(2119,8740414975519),(2120,17625266885304),(2121,4620675243831819426),(2122,3418940147004976),(2123,3418733988575288),(2124,59061396),(2125,37558921),(2129,2039433621913493545),(2130,2217651774209269243020),(2132,25550483114),(2133,17626477227249),(2134,16867739141282),(2135,8988677133927586),(2136,1750639122602799624),(2137,17626476176031),(2138,19662509981209),(2139,9857472863153172),(2140,220001),(2142,7426232457638476860),(2143,19662509993503),(2144,59091573),(2145,17556546614943),(2146,34289608379),(2147,8989294401258658),(2149,16798202291368),(2151,5985747634562570820),(2152,17060085274),(2153,63036067),(2154,66970295),(2155,49114777),(2157,51304492575),(2158,17624991887543),(2159,59076249),(2160,51032406075),(2161,93855),(2162,17624589233833),(2164,59076255),(2165,34423030417),(2166,8743236710462),(2167,50672264),(2169,19364385929),(2172,32798240409),(2173,7444423398635118157),(2174,1173121188927124502),(2175,57767572),(2177,21998972203063),(2178,29712021170),(2179,66942647),(2180,16792158029972),(2181,34420649625),(2182,25549696675),(2183,8422146373936299),(2184,8743226719766),(2185,195393),(2188,1700275777848295575077),(2189,34423795863),(2190,3418733988048944),(2191,11979542804607061),(2192,4617465615406617124),(2194,3027142627610009571910),(2195,50675345),(2196,32797451427),(2197,34423820441),(2199,51304494647),(2200,24202299088921),(2201,15693993298564),(2203,8736113188895),(2206,19662099985433),(2207,11760322838567497),(2208,13081444705449),(2209,66970299),(2210,8460291861991589),(2211,195405),(2212,15970888682632),(2217,49888913),(2218,5921439235773062),(2220,49102481),(2221,1792258112351080090756),(2223,12426138184068104),(2224,8600956737515656),(2225,5984586550283639364),(2226,8177645567419016),(2227,13081847623334),(2228,3753832774570418830),(2230,6942886612505222),(2231,34426680991),(2234,4439752590419635349),(2235,11759150178277958),(2236,32126883466),(2239,31327619716),(2240,23932512403),(2241,11758256690334734),(2243,59093200),(2244,115408),(2246,34157218490),(2247,24602290323),(2248,9861050570910740),(2249,8598825759494792),(2250,56966798),(2252,6836922120737924),(2253,7366887130079885),(2254,49114793),(2255,1750639676395390996),(2256,23038102395966),(2258,3419218117953556),(2259,27835847313),(2260,16589365548174),(2262,539384709942891189391394),(2263,4186813861759889028),(2264,27836125841),(2265,17551438222478),(2266,13081841052814),(2267,55465242143),(2268,4511425704482642564),(2272,33618519735),(2273,8950050333473947),(2275,16930540704406),(2276,34420657848),(2278,3534680502528812543513),(2279,34426682555),(2281,17061146143),(2283,7516092999688821260),(2284,3419216906848264),(2285,48053905),(2286,48053914),(2287,33201667738),(2288,59061388),(2292,30654171789),(2293,19670831480345),(2294,2291809883942845495),(2295,54345369),(2297,78472),(2298,2217796525469130104968),(2299,38401764895),(2303,17551302691982),(2305,51304496183),(2306,34426713326),(2307,44380817),(2309,17555873968312),(2310,6836922119429764),(2312,6677217972756),(2314,33200091796),(2315,28506688141),(2316,33191962760),(2317,3811453721503374023194),(2321,11689678545656332),(2322,16383207118025),(2323,14868151087752),(2325,8601641915870372),(2326,17556546616507),(2328,26267914632251),(2332,14537478889829919),(2333,62969916),(2335,9859809325362184),(2337,34410429609),(2338,17211460253338),(2339,1750497354997329439),(2340,34274635418),(2341,8178535827067558),(2342,8175443316396708),(2343,8740416812575),(2347,6674528890393),(2348,66952897),(2350,17624995295401),(2351,3418733584072218),(2352,47270111824),(2353,17624583206584),(2355,63275703),(2356,4475983136579615),(2358,30657317513),(2359,25140472974),(2360,4475093415652895),(2361,32274470565),(2362,16383071587487),(2363,3500820990655270020),(2364,7047339142091398),(2365,8736113454617),(2366,11759152459977801),(2367,32399262391),(2368,29712021175),(2370,23376050819604),(2371,8495405637407368),(2372,9859813628457492),(2373,14645434902935071),(2374,9857680237408788),(2377,6362888918982235148),(2378,23380216818196),(2379,11970669802986004),(2381,28398218412575),(2382,14934711012484),(2383,23666968716),(2386,16588423123601),(2387,51034757697),(2388,8988945424144015),(2390,27833745050),(2391,2198916836179791387780),(2394,3529349403372005657662),(2395,8599858829150868),(2396,11759150178277902),(2397,185097),(2398,12706511497464836),(2400,57753236),(2401,49888915),(2402,6836920374336134),(2403,8740415765559),(2405,47270115353),(2406,26128994564155),(2407,6836920374337156),(2408,12114126246023),(2411,59085457),(2413,29712021162),(2414,25953123993),(2415,57767564),(2416,55932556),(2417,67229773),(2418,51304497719),(2419,24204447887437),(2420,6836922119430797),(2421,4620674419198098594),(2423,8454714014605848),(2424,17624583208081),(2426,11704359483916),(2427,17615046121532),(2428,62215845),(2429,31853726349),(2430,6203733590430247),(2431,11565311006345),(2432,22990364813),(2433,34404386956),(2434,67130917),(2435,7048439730082438),(2436,34405959820),(2437,189281),(2438,4185825808144715817),(2440,6486037373407781),(2442,49888910),(2443,14663329332881),(2445,2292128882443198026),(2448,17625265851096),(2450,14183085425233),(2451,15420035998287),(2452,27832184479),(2453,6768202503454263),(2454,8949636798644799),(2455,61956266),(2459,2021313873752902159),(2460,4042486463483641896),(2461,2365623279011228119202),(2462,30256766665),(2463,4582212391654687295),(2465,20218434833926),(2466,20217226874383),(2467,20218434833935),(2468,6489131755068493864),(2469,6489096157701104168),(2470,51170274847),(2472,109210),(2473,20218434833929),(2474,109243),(2475,131297),(2479,3826102565609973824),(2483,16522794081353),(2484,26746785123855),(2485,9293627406422532),(2486,3717731402918428687),(2487,92324432),(2488,55939225),(2489,9059181160132785),(2490,31328406148),(2491,3898583485611839620),(2492,30645766793),(2493,16929735394966),(2494,61164169),(2495,3947878651285007),(2497,30645766797),(2498,31316855437),(2499,32400810632),(2500,4475093414866463),(2501,12804818029197),(2502,6977933679333511),(2505,25147043494),(2506,4474699529753),(2507,2291984841444441622),(2508,4185826977995100295),(2509,37740656665),(2510,6673313575444),(2511,47270107673),(2513,25952349841),(2514,4330502427355947597),(2515,48318100),(2517,51033184833),(2518,4331844943831703694),(2520,14587887127061),(2521,22994559117),(2522,50675353),(2526,99654203),(2528,4349860170331689648),(2529,66970305),(2530,93843),(2531,8671741968487078),(2532,1026546182058183462818948),(2533,16587347816593),(2534,25550480532),(2535,16383071558791),(2538,22989052548),(2539,24202298039885),(2540,12955628209216041),(2541,4601426637876966541),(2543,9023439091300913),(2544,32939018893),(2545,22989052553),(2546,8668436978543751),(2547,30784706186),(2548,8313700577473049),(2549,8316176096614425),(2550,5921439236297348),(2551,14937676148402),(2552,34275423914),(2553,121457),(2554,4511425704497851021),(2556,8176257323014729),(2557,55675557),(2558,8668436978551961),(2561,5047132831447527958),(2562,16383071298190),(2564,2722084898887963251206),(2565,997783795896049221142),(2567,21998972465193),(2569,109353531),(2570,17480565716544),(2572,34426707127),(2576,61921345),(2578,26190861072440),(2579,56000813633),(2580,3898583416878469252),(2581,8495814055645838),(2585,6857160077597771836),(2586,34291162807),(2587,25303962918977),(2588,92324440),(2589,66942642),(2593,4602484373706075810),(2594,59078292),(2596,131137),(2597,42979328574),(2598,57775756),(2600,17614225297929),(2601,61923900),(2602,61923899),(2603,16317309628629),(2604,8386962400025739),(2605,34426707131),(2607,67196068),(2608,49903267),(2610,74373),(2611,1135437345850348567281177),(2612,8459665037886001),(2613,20218437193225),(2614,4582706887329611295),(2615,32400839313),(2616,19662508932622),(2617,17614509248553),(2620,188199),(2623,22005416229947),(2626,7050083749372480),(2627,4602058582188187817),(2628,1163494918183321801921668),(2630,529875341137587553456132),(2631,92324377),(2632,8701967509033095),(2633,2347066721199571370042),(2634,24274378209340),(2635,8398297149500),(2636,7434745706555),(2637,51032408635),(2639,25147043463),(2640,26130477269564),(2641,4330505730185798208),(2642,3717731401039385152),(2643,26129804083772),(2647,5985115762736798220),(2649,19662099984910),(2651,1750639125022396953),(2652,16589363972232),(2653,8740407098905),(2654,19323208351257),(2655,29493690908185),(2656,3417358926102041),(2658,34288793271),(2659,13080339971120),(2660,26146317842492),(2661,8492101723834504),(2662,26130475169852),(2663,12426134022531080),(2664,8178673266021000),(2668,66974961),(2669,12955629018979905),(2670,34290130107),(2672,34290114235),(2673,66968763),(2675,15192074811),(2676,4602202074095644322),(2677,28398206598670),(2678,66962140),(2679,8736113454640),(2688,16318107055770),(2691,33737496202),(2696,34276195993),(2697,32269247120),(2698,8178677567555720),(2699,9020686553354812),(2700,9019316173556233),(2701,19662106279438),(2704,16241434845221),(2708,3826100923738925065),(2709,16106311734922),(2710,34421983928),(2713,17623906076732),(2714,4476807771352601),(2719,78486),(2720,81561),(2721,59089049),(2722,66928281),(2723,66962073),(2725,2039044390767062559),(2726,42966744120)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s27894,get4 s27894 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s27894 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4198a824458e8d65fd10a87053972be939565ec2a666b563366b9c761029be11ecc7b258c970965dd4a21c4c7124ff47b31ec99750b7c2de8f5597799595dd443e50a20c90662a091169534f7b3258542a258f7a29c910d65ae1820195963006a7d5657e226a25537f1c1937d650d88267159331bb81ba98a475b1d6a38d3e5c2663e547131c49469647d9ae71b884671d591b2be8dde8e6a5c9643cae201b504b2b79049642caea8ca8b2d641cadea6458ff00699c503bc0aa03b58ef248948d634d90e44852672b4926562fd7f662f4b6b2d58b690cbc32e53a584760d97bd2dacb6a32c583760d891a24197a160bc9f2285a641606d82e606983e240984562fdf5a69c88467d153b799293b562ec08a21d58af04ea2aa29780c221d43030a18301627c2f28e1525f1f387d24974dbf02c8dbd60ec02a93c498f23a898e20aa0e960dd7aa24097cd126dd8e6ce849a7944a2f6b89ab5243cc5a2438a2d3f0ca1ea48454b152a8d53c2c8463c28fc102ec0ba82c5833882a5bd073cb821f48e460735827074807e84151cf7899f0a1279d693ccd1ce3cc9de9473d8260f591ce75a582767783d269557f75fd982560acdba4b658277d2884a69b57f720f884269d57235c89f695eed9de69e849e68655f757d9f5d5dcd77276399de1069d695dcd772100840669d57737c1840a695564f170831d292d64e2925723763849e794564f59383da0fc99dd5b1db7a1279b85593dd8e69d83d677f56170f58a7957dde4e1279d89566c8464ae4ecb327806d037ca42037462b0dc95f50d7e3327f941bf8cc835d056c08662e40cb44a8629031c15a06f80c60324da7369aa0e3b249f727c89f6301a0e950cd4324f780e252a4e2f3168a79031c0c606f4e130ef95992fecbfa38b8e11405c4b67da461b02f807e07586193f5dbea306c4b672e41cf1f381cd201c836201486f211886d1afc6be3f54a2f2fb8a2e9a94beb0dea002a8347e70a982210b0c07e07482c10e9c4ce6d040032fa8c1a42e90be3e790160e980021f955f72f68aa50b1c2c698355af0f883a5219c866814559f180a06121bc0622e788639b5a5769a5461b0b08132218886e186432f0cb94c9566e78a013553f1359e01547cd129a454e74ae9e01537cbc61118bf70e6809a0c744532fd84528a254db53689229d24a9b2a6a899536d4ca24994a5534cbce8f44e1338480cd52bc7da50a54977d59a8278082267dc543733a98e5503e5fe87953bfa8b9f7116fe8ca16f53b7993980224798294ecc91e531539b0f59e014e4d46e03894214e2d59e56b95894e1c5ba18a5383442a7793e5c2ee3e5537f1be93f94decae2a6653234c893d14ddcc9e5944fbb4de93763ee97ed4ded62e59886fa58453771c187125d453732e59b594dbcb5a0e252170069d0540ace5e40a912e48553670069cb912cc4b26fa53576c99d6a1269e253c7dcba3c79be94cfdb2675a84ce7c253373258c9e60f4eff0f89d31381cb5e3bf472338187214cccc9632795a14cbcc9632797c14c9dad294fa8ae812532350980e25225317a4997454c3c79e731521b2448a3e37792193b9c90a3b9521b33188164864cbf0c28cbd334cbee0e9a8f2334530770583d66f9530315094f11cdc6f61cd52ff2b89fad4b3ced64b3452b01d85294bbd0fa9574ca33708ca1296cdf229651cb06e91c924ac06224a52eb34798fd185ca061855233142a55139bc7ce48c498739b8985342c75a3424acb3538ac939dceda39d52e3025a2fd4b6cce23368cea0048b8d117c45e81541fba3081f9407c8364074a6b2458a69367ced636752cf43ea0ad4b1ca1252552bb2e8a66d4adc7129454a7b2318a794abc75e8a052a7166a3010b7c2de48546db1b68af548ccb622e092314a8c7ce1f481cd398ce628494f971bd8f791b6c9ce3a845a71d0a21a16943bb0a583ba18a45a716987429c98f960f083121b6529f63b88a91b6c58e9c987420dd86d94a6c0e219199b14a3e18a4a2ce46a6e43071c083054a1ccea6285283191a81d49bcdf21988e3d49ac97ea2ba05d499c91aa5b525f23b801129dcc9229d525b038a3b1495c0129674af72bda435489d226175524b246a249491cde699d523b1c0870657c52332a987d293a80113c7c4ce6ad4ccf3328cce3c7522f18f863a54740f718f80f5489e23e174520f331972d117c3760dc845d412d04a268498328c898144ddcda721488b1d990b2961801222250b31d9825a06e8a1e0d650576f09cae2659cc140cdcb240c99b62109cad40cdcae6f088de7304f6b8618756287a3693d9dc1271d83f266b43ab2f983a93adc6623b58e3630a8c3242ca18e8e04e93837a871391cd06004a15d37ee18e9024d43870a226a3f4d3f0eda18d29dc922350498318f8f6694649633248d3d238c6623a4485348380e23da9031189cdfa18946db80086da2e347f3442a0c91cfe75a258472b2ae8abe1b3471b1ca8719090c6fa1b882411ccceb672f470f2f18bda38f466b3b5a39d) (ReplayFast.packedGroup 6 0x1f488fa893817e2de8b6232a8b0621a90ee0e6868e90385669d1851a1f2466704ba24e0048b06768871e1a486661eb8e2a3838f3d226c17e04b8b7a2d88caa00480261f4804a2e2804200d89de575a3624959da2078868e0b1c2c60c747cb11a8e223828f3d13ec89a04b417f433812f05f812e0048446476417f04b817e3e987ca46b84fa39b91811f2d1f204b817e3e980122e08b8a2d88ed64a192da39a8ece1bb91ae468a4ae4b5919a632918113eca3a1c1a97e619913a3a98cba43e92a223f817a2748b2505fc17e45c44472ba893904bcb7a2d88ca63e991ae3e9996e13e8b620098f3a0e68de205f801200d896a24b812e56b84461f299861ba9a7a7d39f6a21191b556bd98671e496b65b8fa613eaa260098b623ce839a37887ca0128b8a010803625a8c4e8fa994627795d64a299863be9eed4b4c51227751e77bb9eb2427c4ca7594fa73e9996e0098b7a2d8854e0e68cb23ce4fa78348012009804a2e2804200d8fa605d89de575a4b2970867e0f09af66844fa72de8b6232c44fb49790fa14484fa2774f3b4629a566b44f171baa9dd378d1e615091ad375cc960b6486b21a92d278884a67bb488b16a85d9206d256078474b370870e178460b1d0a151162d09ea1c436f19b875e0eba042380865a32885521d285968a043670238889087c3660db85fd086c0aa086805a25b826a0878f163ce8fa602a8fd2061858a41c860a20695ad162cfce3e98dd6378858a56b85fd70cc94ea5c4f2722ca4463c949cb27287061e0462319887421888775169c66216385d61d085a69f7870d6c0c3926c04bbf28a8ace2ef5c2b19f9da16f7e5866c7a6296f4e8ca80382929e2a2b5609d82629347331cc9cc560ac5e29be926d27dced67fd98e627d98296f2c68630fa4956cfc6e23e55a93854858e198a21d3afcad61b88ebd34dc6866cf4a2314d8d36652486b4b4848a12f9e7d217c85e21a8a2169cea6669c9dc61299d4d69cc4961329e7d565de060f59a9134acd2a7b39ede3459ee134ad59634a8d1e7ba55975659ed1652d94a3498d327e94d373488d367e7584769c98456ddc4a66dd5aa36a884ca1319ac56a8daa21349bfd3f5c79e3f59b936e484aea905b936f884be6ff5ae31349eed6a5daae6ad84ae6a84fd73f5930d391dfa21349f651d2ce461d24a2f6b8a5ea28b5a5713884de4a854db28f9a55437c90a2fe8cc64378d39082c01e012820a032525706992554ecd4da52c93b253a4c2f30ba9a1684d1da46691f246080663bfa711421e21a384a9113c1d00e421a509087c21e0868f052efcc922efa5cd669c5e208285d558cddc27c984026a54eff2b48ace01b4dc772c8d3672d43fb58c83fa66884166fe4a4f3718a4ea8c8efd371ca4e67d83ce6844a4f694aa3275947e328c89a11a5e7361f846830f999a50fed6320ff83fa67042530948a4e371a6e26e4868228786956e4c5e26e485d96ebca3a099a2be9655ba728e8266a67a595073c01206981cd6e4c5b695b5b871c8a9d16dcc4c27a8471b0a08719073cb620735b5b09382ca021808217843c31c7867e8b3a1520f0850682a850211f92a28565b4f0df83724895b0337085e169ce94a522582738990a1606c37e89455973449ed5487d21e0b6551f54789226c0551f568891656553b71589ad1189c596189530f4c39c651d2c74a69c4bfb242a1f51c4d37e1c4461b10d861910ec43a2fe4eab2f98ea9441d25e8b44ae7240910529ad3b660640df2b980dd21bc41621b4a132e5951d115ccc629a443310c9825056c42605642c311582c1185ca121854e6f2e28e6d395c1d6070925e05c816e0d749af87f8e55233c9ae233485328f885122bd2a222b51570fc91553abca723ab4eab3448ea96cfc98661e8e3d6c7c1ba004a41939cce729225b1394f88be6b45b0b302a2c16c0c90656a5afb19f87a16b3dc9672a85f67064a6f1c18a6d47dc01a73350ab2469489272c7062724117846a25d02dc94e158811602d482f25090aa069a70e47d882e04d5aab316a3596a3cef27fd592728a80653c0d10a3c0911d045c94e0454cf70bb87063938cf529bc786272cffa272a02a8458a7229b99253d7dfbe56c4ebb069a80937dd5b690394e927dc686370a4b91abced637a868669d8c468558dc29058df63ae89f509bc6ae271826e3d794796a2ca2a9af528b37a928a36e928d6a1c99671b5a5f2b38c96a4a9fbd3a4cad63a4547b2b594793adced61988e023ada2369bd59b366c9a5e004547b51ea59969dced67fd47631d8931d69cc75ea435a6f1d9a3be8595a630069d0d697cd06a0c5a5b78283d66a751071f68ada4415a57190a80568de28e22d5a0b19094491f9c05a1f95107205910534fdbca73a9d1527dcd3e27d59b31d78e611ecd5fa1ec475b0a48759643cade6434d4366c8d41680c25e01959b32b780654ddcc964dd51173938ea5419ce5e1ac4cf73e5992e4ad910a3fb8cf5418d062972502b5bd86425a74a830bb902920ccae29428832)) (q (ReplayFast.packedGroup 6 0x85ca6a23d741a3568836e2b482f2068a3ba48741a397781a2547436f3a58581064c36e06482da4a495062b5922a92783c255641934fa836e4cc95a22b58e4e48a8606547891a5638a5e064a24e541a1b644ba0da26c867ea32a77a3a0a8525568daa04085be013859a17646070db86068939505181cdde2b58e4e1c5912628a89b256c40131988df216385da175809a00445830db82e629583461608aea96ba30e23f893e181932a5fb97c25eb97d20e38ae22248e4e58b86928f0a5be0c782e23ee82161b6905e94289b25f7469339397c22b8816a05c932e2139036410a116446a1b69de8e820b6975236a8df200446070d18a568c3893e23f860656f95a256a8e4e1af8ae21c1889e05a8cae1ba93321a4489f5688ae23938a568c3893e56a8aea8f0a5be0b8955a1b69381181c60661086cb32b8c9ea1046070d186061afcafa295a30e24f8aea39386be009a3c296f965659482e258488921b886c91b6e1161b646cb2b88cae327a54e6558a8d1afc93e23f816a07683ba41d96565948c9e2b8a54e2249a35181ca568c3893e96b8aea2c08706a3289b220086060ca8cae05b81da99786ea05898921af9ca9181d90e39382661c18afa0b882fe0d086ca3dc89ce8368f462fc86e21819caea66889e01b4bf35e088925de45830b9836e33d837f0df8372091868a17443474778cf653c8bf226c80662ba949e2958f362cca88a0d182da19887428ce85821dd434708593ea28c83469724bf353c91de527948239786e22fc82da33daa6a4fa4cf758c98692fccbf286f93e92fcd49e53c89b201986068749415181cade1b88cf517fc74e43e43bb0dc837a86990ed0e3d076009436f83482e753a82e60db9fda0b6436f53a82e60db86e670a97910dbd3360db965e60f82e632b9f763b798529a693790dbe24e0b9d7e60dba8d25b585fe59782e64ea838e5e486f61b7915a56d80fa15da26e7a6875e614438f0b986625f9836ea348742854a20e9c98efa13586ea7ac436f37d82e637c97e68ce97921b785fe59782ee1bd83ae196a78a4ea8f9685a85363dc8f7e53a8fee44f836e6148db6397906615e8ea611c83ba32e852645c9256063838e6c445ff0b982f234294e90b9c2e659785fe5e4874e8a994e917fc2e659782da5f993aa1b794ea3b89852480a25e60f984a44b8ada8369336a6642e70b698ca5f995b618fa8ce5f995b618f82720b9985237786ea9cb42e75f9990a14e82fe18f86fe4e993ae39a87521b3857aaa6863e09c86fe3fe900280a8fd237ba8e289e85fe18182ea0b98bf202c89c29a282b2a0482b5642d7e61bfa09661487529f88deaa6e86ea1389e99632d4ea4ea80fb654868a03e587b1d0a7c9476c2461d28626476563365482463be8aea84caa7e8f98ac201f9199121d87e58c848a12198cd58cd92a12598c500dc2fe0bd8035575c08e8dc55af16385d5535daae12f9ac552fc4a678553e31738bda9bc82c94b1c31a9fa52a37d79d8a12d9ea120be8de20b45a76e49cba6fa84b6719401300485a5497c0126f45247004a5d1480c01298b5087004908506bc01206b51f30049b85476c012a7440b700480b53adc0123ad46af00486ad34dc01234d498f004898d384c01238445bf00485bd46dc0129754beb0048be9032c012032435f004835d06fc01206f4dfb0048df946bc01249148e300488e106dc01206d4de70048de532fc01232f4e630048e610ccc0120cc4d9f0048d9d117c01211751a3004a33103ec01203e519b00492c507ec01207e42cf00482cd460c012a215173004a58944ac0129e450fb004a08d435c01244a50cf00498790c4c0120c4423f004823d062c0120625077004a335405c0124354fa7004a15908cc01208c4f3f0049ff93cec0128004b8f0048b8d013c0120134f0740e8c263c1497719e8012654897603e4f1f97da65d3abc4d275e9d2e0fa99ed39bc4ca39b9a660f49a0d39bc4020f59df538ec70e7154e2338884ca66584026cb4e236639aca0fa9ad5378cde276f849679d4de313284a67514cab32a84064804cab74983ee75a4ca758c8ca6101840a69a4ca78909d7d2e2cb8a76390167a94b8b2e284ae1329edd2e2ddbe12f9d5d2e0c50a07c4b7b13284d26b54b630b68c925bd4b07a519499283ca6638f49ef27b8a0e38e49d335e9d7d271c41e9c1496b0e99d9e6b984d277143a725a83a67dd496b13284c66d4493b026808e24bdaa23c7489b72c84d26af47d33278c965de432f0cb94d61f4891653147d353594bd1f3de1a6c184ba79447cb0069cf11a4d9563ab90751a3cad63de85422718a25199ce6a645465700981c60769909159c37a0dca53d0d1c34644c451b2baa58113ec21aa3841cf004837a93b417f1319d4504be45686593e20e6404b28e82661bf863ea5e82b5010c6e651e403719585a9009c2f28f0401305f8b7a2d88caa004812e13e817e2e281ce6618efa743401304b855a00d804a010802619995d604b889a2e2925649781d600487ce) (ReplayFast.packedGroup 6 0x2ea2a911dcbd20e8400761280050e8c09a0e640b37119cb21259bf5001c3a2001854e1e78fb66d6839a2f1824690a8a0d001c3a200181561e6879e02c43eb02e812902cc54e156855e02c809263084329ea801902cc31e24e85b60e6861e2f183ea02c93321908dd50fac3ea728412f1208b5a2dd812d10cc0b272843eb72584d26ac439f7289c220fa99c502cdc220fb9cfd026c09a024831d001c3a2055879a1e785361db80064d9930e7069ace13884de1929cbe6d9a6d23f7400700190127289c1613884de1349ca66d89ab202c98c27278d124dc400715680060e785f617b9c8e73385ba39f9cd50e7dc2200684d29d99aa5001c54e1db864a3f78f9e3eb800670884d26a985b239f9c25001c39e3d6800602c8b422fb84323fc84761a891f510cc4e21379b6d0e8c1561e6879e1dba00613884de2988caa0e884326fb9c026d59bda17d8c669a344331db84ca733843270843a3055879a1e7876e7069ace0e89be932ac79e298815632a879e0558fb227f892e153855a21c813a801855a1e7871932acf3239b89c527fdbf673c84ca72c498b28189fe2628ca9035c9f227e80d5298dbe672884ca72549c76f683ea668471b595a7a910cc5f60e8c3a2192415b6df96c61328ee9055c55a157879e13584ee13a984a271815a10c918a5958176055a75a1cf832e197d5f619784a61329d41197de6e1259db510cc4ea271984a13b84d6156855e1e6865e153815a1e78fb66d6839a2d5984a135855a10c415b271984a13a84ee135855a157879a61a815a197d36648591f63fc98fe194801a6da86a203b80921f28176055873d10cc4326628a6219785b61c6586b61284d68014fc767484a667b4eeb6dd9b7d271c79e1e6984a3ba84d61948b021358aea801855a339837615380922718f3e2d583260f185b66788fc6614e31a8dc443310ca1060219189612c55e32b58430c797232f49c554cfc40a68550f743d9c4a6b0849697d9bf92dede327c184a21259b2a97d9d75126cb7a4cf403b126803a128972160fdd3a6bf84c678957e732ba0055e4d0fa14657231259add378cde25c857831229b192decb7a6cb84c675e56d71299b51597dafe1259ad5388c4d64de417f3888f3100ec17e6c1401f00e801e05d565701f808e0b24eaf7ac9ae26c84e233888e6e3ab492b24a9bfd58cd9aa12599a156fcd8a35b9ad156dc9068b155b33cf832556acc429e04bdf28e8bdea4755a37319d0e1329c09536c64635252cf05b817241ac19e0d7500f942906a40352870c9a6020ca49131baa23923ad2862ae8ed633a92ce23a982e24454c31bc95594f8cad25305027467917e465a6524714d1f09987061e2a1fa3fe90022a2a11637ba47e3a84b872e19025181cd1e181524b28d924938ec5c238e420b00e82094c3d30e72542970a598793edc5c64f849032408fb546dc7426a44f7b09a94d9291c6866c042531a282511f7c37202494d205d8c8a291a5f632b87de2098a0a2bb8bd232c8c6e25f8c6a3cf8ac5117d0da117498f1ba8f79244c98e46d4853244885109dd81a09d482f158882d384c37638447ff1ffa7f690b9ad14edc7fe9fda42e4ed558f35f896955dc6ea83c51632a79161556c6e272a551f2d983722df8cb243b550794f8d7a46251df4779a3d32ac0d601344cf75a9f123618d7a5dc9f067c28caa13398fa6c951cf473950674e84ca78d550712584a675e54eb1ba94bf1b994694fad3ea63198de12f98cd4fad3ea12b84ca64d53eb65684b664a449f29f987e656849e63353af61b98f64ae994d4eac87e21da2aa28580b94e9d8ea6378e7e63350273e98985237d9d668f999e6939a460d8883e40988dd4a4d2927b45383095823a013537b9868caa4de8e6e0fc841a748537b39ba61a67683ee673522b4de938248a99d54e0c4b612f99dd4deda4a67b84ae69e52931329d5948ac4ca68e521f12b9da9477c4ae67951af7d1918312b9da512cd1826a584ba12c51836a59c661319be144ecc7242acbba32c50771a291ad073c23a09581cd318db4612f9b15051cc62051847541bc6ea4a0506772c9abe1319bf53f4c83604d48a722983a93e8c06652287da5234d9f4958d9d3e5d0aa5264f733dc8f7f52689225274f735ef98ee5f04f5f5268916524492b7009bf26d599a224a9bf537dc4de136a629367c3ae1548525351cd7a35ca21534acfca2f38cb1342ce4a4604cf737aa4592fcced63e84b2741b8aba4a14a8f33b8d9d084c2120134a233769aa9259c9662889eba1229e5d288c4be52f49677ce9e461249e99227cbd281b470f351a6162c946db34a8a2234b99491afcc46365469335c8d7a38d46072e7883e2f9a91917fc9667cd419306495761ba8cae4cc9cb9064c5fe55686e606495be32b93323b79f7517fc19282e95bd068c70e37085d5064ce960d381a2541819255d82e656885bf1c1836f3938f02953434f2c485810a4c51a17f8025068c1a2556a2b24fa41a30db82f2068834e0a482da897913a))) (q (q (ReplayFast.packedGroup 6 0x4f48e4ea1c8b222708a363a793d632e8036977855e56a43c3092a0d24f4433b0b5910a845824a4f4871e393916a1e981920f0939e4f242d7393a94ea668e860ce93e5092c1864f99c3606482d64f2824a4f087061ba8c9626c80662b7995ea66433b2b799690b5e5ca44f900a1c081864f99c36a258191098c7aa00187a1092c18687493e5061c1860ce86ea0b582621c1a0e60db8daa09280668479451098c2624fd42d719c8a661888f020a0824626c82d601986ea64198291d1cab602e8f3d188e1ae4df433b2b581864f0a49e4f389b2019a11e18893c9061c186aa093ca098c7029638a2a4bc41971b89cc5061e0fa1798ad6393800aaa093ce45986e21be858626ca0c63c08f120198dae36ca94e28a9fbe876908e376a1163a98c5a41e8fe214e864d003c6ee6f7400b065800e47b826200287be26c80662b38a2a7efa4e29279092465919e309973687c400f065800a45187be1f18ad640591ba47893e232489224a7400b003919600291ee065826245b8bc2467a0ba46a86eaa60400f00291ee065826245b8a3a25c87c62b5a872423a4721f3400b065916e1d8916e1d1800e00287ae0618f423fd817a09881962c48af22d38b4a1ef89721f1908e424903a2b58e4e3d1833a6488cba3358d0e46e83d243f47af0988196a5d919645187ae423a9d664b91aa0f0919d1ebe91e065474709882660658a3a1f08af225c87ae41c992e467a02a1d1817aa5d91961ef88a63a68cba33190d289e91e229ca856461925a46ca4fe21591a9229c262065a97646587c21f182ba94d88d646a891693391e11d1c1960988a3a2bc89721f087c61eb82ba1d188e51ebc19642387639cf91b91d1c26680a90723a6a965098c19625c87c245f87ae471826246a876247b88d246788aa45b8a3aa47991a42391960ae88a61d148d323488aa45b48d309891aa1b8876247b86fa065917e28e80f61629196191938e46148abaa0917d1d8d17e1d8aa8a45b476309891aa1eb91c645f81961f087c6a47908e0ae8762478891623588da32e817a3da9296467a4ae4654763065a91e42382ba1eb91c61f08762229c17a8c191b91d8c26246a819645f9352467a4ae1d89195098c262467917e06587ae47182f222991eea888ede45b9a6e28e923647848a7065872e46589721f0a76a45b8a3a4e5426345f81961cb91961eb91c62bc89721f0a0ba96e9fc647b916e46e82623778a3a41c92611ebd17e0bc87ae95691a91ebd17e42c91ee230917e06589721f0a3de45b8a3a1eb991a1be90251ebc1968f7916e28e91ee96399ba465419745187be47587ae46a8aea22991e2065917e009851a43ea9da3cd816a1bb91ee23f8e4e23491ba32488b240d9042845911a9019c9a409419722991e247587ae46a819647b870622aaa8645b88df099898d22ac19647b88a647887ae46a91461ef89721f188fe46e8ae232488aa40da11691ca5ca46781b646548d31f087c6331a34223541971eb91aa4759146aa38eda45b8196467a72a18d863e39d99b246548a770d91d51f3e20e46747af83491d51aac79e1eb86a91e6cd7a1e647af1738a0227a87ae6308e3d1ebca962ad98d91e7cab62a583291aacab62a5832510fc43e128983d00dccae157803519ec8a6761403700d84b297c984a00da53e19e85ce0c7467b19e8cad1a8c7ce128848e7a9467b612803694f867a6a3972119ec0360c7456b6c197826ce45177759b8e79c8a7a7a0436321f8c8a164882608f4037612851645798d200d85160d8831a0c5879615a837a05492860708cae353852e02f93810d8c0360c68316023836215a837a4a18cae35d81f208e925515ac51645786a10d8c51645798d100dc56a31c85164578e0632c8bca00d86aa145856a81382fe31c8cb22f289ba19d8bce2ee8b9232b8b6a615837a457a20a1eb8d4e35d879e339836214b860e0f14363054837a882879e05d8502428805221f867619e836266f942ea949c7252b91ad0d8d0a221f867623483623e08f8e3e7902240c84ae70488de9a99c7d234d9a26edaa511e7c17207c859a49546ab145856a813867632b8b6a615a7c6070a1fe978a20a353852e15bc60e66240370c98036177456b145867697d9141145ccae15a800661786aa25da79615a8d763538d6a001879e1a8989697d856e23481c214548d307c88d214946ab1aa856b15aa4c6813479f2f28cb231c8cae3bc856b15aa5f6a2f479b27a8a02659987e390848a1258d72311a5f663146ab00181411a8cef25f9464b43d9cb517bcd7a801443f5979b25101c49a4888406106998e5dc84d267b44337c284aa6c944036839a0612999f9055dcce1349ab9001c55e15680063bd815613884de0f4c8fe0cba00a4ec4157157855a15383d250f81561e6879e006839e10c85ee28b8402110843e14c44033cc96324c1840227143d332583d117bc54e11d443311d8fb10f4c79e157855a15381560018ef617b8cae0e7dca270884320e783d29be9bfd17bc6aa50e45b3) (ReplayFast.packedGroup 6 0xe0856215584021baa5ee69c88573438d723559f7a7dc8be62e8940e3059a8242f805e3e1440334384de135840235c86ea6ea9f7236f9e01100c4e213584de1008d0e1ba9f667dd9f7a6ea8e2e78044030e08d0e35f8d8a69c84de13586ea7dd9baa7dc9e022eba6fd0e9c40210e8d8e3628d7e056838210b871a15885561cb88a61ef940e0e9472f35f872e215443b35f88fe05683821c685621a288aa215440305683821c68562100868a10e8d7a36185b312691ce135a7c64de443b1a29f1212584ca790868a0de87ae31c9f2d100c15a0e0842e1c6844213282c216c84022178d920f584d669643d713284960e091ce29f9a2a10e83d6774485f1258d7221788d5236c8da77383d668948db10283da67e48d779e840a68c485f0e084d6a3945b31328496158855604e8a5e31085b2355940e217837a1358c723798e329e38fa5217c38298145b336484e279f42c313184ca0e085621558d7a36187be04e88d229782c20f69df66409af238385b10b0c13a7c8922265c8e0e62b82c221747bf13287be135959610283da68347bf13284960e08de21029a29110c15a0e0842e1c684ce2298d7a36187be3838d8635e815a10b85621558d0e04e88d2235883662b84420b093ae21748d735e815a0e0892d234c4d663e9911229c38215885563439966229813a20d8c427dc88d20f6953e98148d311098fa5399ba9229c38247e9a8210e93991efca4a13597ba1028de1056c562155815a1ef8d8636288a67679f6680da7069bc9f566d089e26a048a705688211efc15a1c687be208c6ea1f347bf1ef87ce3439d6a2089d8e7678e1e3598d7a7669d967648b9a2f98c5a3aa8c1642e8f9e4208cd62319b7a13a84f27499d821c08f59056c7be0569c091cbc562155940e126415b1cb8256091871a1ef842e158855635e815a04e812a2978a6235e8e1e38393a602e415b35e88a605643f335e8d860fc472f1c687be056872e7028d7a229cd860fc99da67b8e1e39f99f1100c4ee35784010eacf960ea48573628d7e23f8e221f0472f1ef872e21588a522ac7c29f18499215c68a1c6856235e88569f191cd229c71a1ef872e1a29d7d21dca663109e6221d472f1cb8d8e229472f158855604e8c421c687be05689b210b88d222a872d234c562155940e56348ab158855604e8c42297808a04a831e00c8c8a36484e23378a7e37980b9229c9b29368562155813a310872f62b831d19ec4da1378359056c42e158855675a88226339d9e1a28d6635e8d863838e2a7659d8e05680ba8aa812a6b680520228679056dd8e76588fe677872e13584ea034815a23da29223194310fce0066fe84d60fc9bd9215c9d212648237628d8e76747cf158855e15594251f1d2ea2c581451f0d1ce35f9f0275c849678b471b18d871a1efc5560e841570559ca91c6c51624b8516158871a023a7aa801471b158801e48f85e21748da2a228516801856200f8aa6145855e15584d61c6847e2e38de630a8c06208882a25689fe0f098451eacf1648b479b3628d8e38d4517145837a1358c723558d7235e8692a9686d38e48de63018fa5145c51635e8556610a605145cd7235e85160918b45145c42e15585621ea8ce62da83c6007a5f635f8d5635c8d7a343940e1a48fa61e68c5631a8ca61ef831a48f86d213c85169829c091efcc6a0078fca57582fe48f47af29990751eacb662df8cb110fc43e4d547a748e97391e1defa7c584ca75b4763611873903bc7ca00698fe3fc921603b9b691cec13a4c899bd14cc44214c44034288d561388de21ce840a0f684011cec4aa1ce83f23f199dd1cedd1a129872f481840a0f69a0512add2e76f83f267b44331cb843212a84d278944336bf84a610c472f78d9b2e1289f091c2c1521368da519fc7d2375870a4dd46233398aea56c45ff024a2650f0c182191863e50743474e493cd0cedd5288c9dd90b5da0a060425b1ba932106ec1ba09682d63b686e27d086f645e88e10b5c1ba2c482d65069c3616086fa26c8d410b5c6e21bd9ca9096c1ba1a6825a57e9559096c1ba3b686e25309f421bd93f506ec946874876e2c08aea0bc9c36009851a7ee83560d190fa28181ba2dc919247a91c231d86e21bc9051092d79200941830b593d209293ee060a2863b581964f341830f093ca06482d64f4833a4f98ad609293ee37a81824f38e5a1b886f285ea02a85f93c21d9825a4f789169b79092429a0da4028e8a1e1a20636a93c618da07a17f418306482d64f4833a4f9824a4fb8dea1d481810f0c1920b593d20ce93e609293ee37a875e0f093ce060ccf6a708cba06093dd0f0c2d64f4833a06493e639686e226c9a5e019433b09290ea4fb42d70b5a0d24f942d709293ee82e93ce09293ee1ce916a37a8ede92ca7863b18e624f781922a7923626a9925092c24a4f482d61b993ce1c7867e09842d70b58c9e4f642d70b5910a0ce93ce845a25e4f2824a4f4992e1cb93c10cec2d60ce93de0f093e62b5911e85c910a845824a)) (q (ReplayFast.packedGroup 6 0x4ac58e8b3a20a170a1fd006c0b213684e20068ed63b340ef3b59cc5033e706024985102cd366157856253a860a006803f1d4a7e100ec71299f9975007c01e35e80b2801401f00f80ce351803e09180ce35580ee158803a0068b5e2f2a8b600740cf02c9a71007c01e03340b302c8a5a00f40b302c80ee05484d613784e20de803e00e801a2d6838aa6e8a169c682c102cc0ee15884da13584e20b4403f04a95a204c856203b803e136a04e0bfa5024a1403f155856203b812a04c8d7235f80b2731803e339940e58c814621f8aaa16480962828f3e5674147158855e15593221b7860a0d140b302c864a7318bce503963221f884aa28942904cc12a157856273180ee155803a0068cee1c2a00635c8d7e2f3940e58c887e096412b17b80ee04a8096158a7a904acd7a80184de13585561588d663638d7a361812a0368d0e21f89fe24a815a04c84ca37f412b35e80ee1588556503812904cc4ca6da9c224ae9cfd04ad9a266d84ca67140ef0e0812a13884de04c814635f80ee158855e0a89491051c96a04ccd7a24b412b24b8d7aa2440ef2a688f1033c5aa177401b70d801901acd8e25a401b006803a2d985621578556055814601a80ce3598d7a361812a13684de135867a7f2828e3708be28b680ee06f94e903bc03a3618d7a3708be2025882203b84aa0fc84d2663412b35e8d86127918a2c3803a2d98b5e15885563708be20e7809638a8e0e0fa80ee3f183f220840cf033970600640cf051815600681321558a062c3803a2d589fa28780ce0a38b661588d0e25a9a728aa815213791a20258c3204a413328789fa990803901ac146055801a2c3803a2e48b5615885560a1996601a813227e8a1e0a380ce780a642767896a69ca2aa13884de6a09f7a6ea805e2c6406b00e8b5a01a896a0e29a7101add9e00e8b5e158855635c8d562f29f727dea45601a88a6215413300e8b66158874e0c2a36a13781aa06c9a724e081322f389ba6f59f7e9d89f550a1c01a5c1803a2d78b6600681563618dc235e8be20e78e0e38a8d8e0518b0e15885562818a1a0a183a616a85de02783ea8a48dca30443a700e8b561558b5e2d9801a0558d861578dc235e8be20e786160a186363638d66051856214d91ca06f808a1fd87fa1d88a4a21741bf0c2874e6c7a8b206f439f91585e2669809e32f89fa7e54157157856200e801a2f48b660e59bde136874e53a9365051d6ea006c55e158803a2d6801a0518bd20e781560c787b216d98310e7c39e0e9a1fe9d9a5b50e9c2fe16d831a4a186c50e7c7b20e291f50e1c3228164147051892e155856200e814635e8d7235fa6061358bcaa96a256809863604e8385051c14635f803a2f38d7215585620068d562d58ce60f182d221f8bca35eaa5a89586360e1c5621578556a399c0a67284024c842d39f18531051c03a2d98b5a2d58fa6801803a158825230c8be103bc03a30c87be208401b00e84f6051851600680ee1e681332d98b5a2d58fa503bc03a30c8eee364401b1368146145855e1da869a13d84f200e9a623638d860e18bda006813203b9f067c39e267c087c66e6413378d9f2a7c89b9e1f19f1d03bc4a639f9e3d006c556157856200e84da13c84f6051851669883862f6a6e61aa8d8636384e62d985360e5876a627801a0c7832a16d9161006c76a1a6801a176824650380ed006e03667f876a16d859a4bb8ce60b481328f999621d8801a0e787aa54242d3297a35e0b493a90e1c55e158803a13681461459a62361876a462849e10b8dc21758be217886ba0c68c1d051dc3600e855e370876a1a684f613c84da00683868018ff27419b6a74285c216b81466f18bb2724438713d84f2136803a158855e35e8d7e2f4a02660b80b223da8926114383541a6050b0c23290c415b29297f650a412b04a815a1329a9e6ec9e0a7ea959a7e44253025a7a9056d4967dd412b7709dae74c99f60899dc501adb429819d9e13784d601a8ba26ea94e2780403b15885561c6842e05683a61f382c2094838622983aa00e8d72310813a0f5403b13284960e0803a35584ee37883da774403b1318496158855e155803a13a80d204a87be35f88f68a493221ce9a2e9b6999904ac562155813a23480be2978d7e62e812900ec8da503838200e83da6ba43ab2a484d613184ca0e0856215785560ea87be50392220f69af10eacc424c8813a6a743870e0856215584ce125838613884d61cb83aa3648e6e31081390eac37a35c8c721b486910e1c382473983e35c940e4cf8b79094c2c205687ce0e183a670d83821c6856215785561a2825210e9f1212584421f091ce60f8d723558c8a2de9e3a21d83aa78a44431c682c21a2815a0e0855e0de84da1eb8a8e11f8c721e196ea1ec42c31f3815a0e0871a1588d7a36182c21a285b10b0cd8e1f3815a10b871a0b084411f3c7ce0e9dc36056871a15583a61008ed61ba89b214d885f1e3900685c885e5b69fbe5b4485f3c5967e7ef9679100c4021a286ea7c44403) (ReplayFast.packedGroup 6 0x3118bf5115dcc61159e7e1349b0d115c4a25b5444b1ba868d111d1a2937444330f8be10edc46a0ed846e0e48f3a117443b2618b8d0a3c28e3ab440302e804d0fce8ca06243ab0de951d0e9c8b222d88925f287da5e8439f32790290e0d51257296b25aaa97659a435f112a6f10d1dc2212f9c110c2c3a662142a31caa03102bc6a215a40a300180a202b87a217082a102bc0a200180ae621988a0c28346054aa5632082c332192c5028c3460c280060b080a20ea87a1028c0060c283460b0835e02480ae0548796a958b5a3158c7e9c19c7e0f280a2343850a13f9b5e704838229e8d8271c4383365846a075a7a9028c30a0b08346054aa562d6a70631f800602b835e71e83829be842671d82aa7048b9600180ae1e59c620d1850a0289b5d0e0c3460c2800602b879671882c20d79c7a6ef997a877933102bc3820c28346001839e00d85a69d983aa1e88b820c280060d1839e00d85a605483aa1e8aa562d6a7069d989760e080ae13f846a2198d8262d81929f58e160f5c4be0f1d0563b243ab1e585fe2d6838a87f85ae88240af14f85a605487a2a958b5a31fa7060aa886610a83aa7419ce6671a7d6708a6a601880ad0eac4be3469cbd0e7c30a0c5831a0e08346054837a00193820e7a03222f8482a8385a60e98b5a1708ac69c187a214284590e7c0061c7839e1e843a762a84be624439f17080363f5438300182a20d1830a00183821e585fe16b85c22d6a79a0e243830d7a6fa054876e1e8aa562d68c7e9c182aa109838212f9cfe708850a4549b690e0c1521e8aa562d6a706109a6fa0d78c7e0aa876e72d9c1a14291526d9435f615915e1e84347001803699743230c8834612e84a270b43474309c650c8cf526ab430b00180360b4c2d272e9c7a12e9ac50b4c2d213494d50b4dc661309ab50b0c0060a8c036169429b39aaa0d016c05a455416719ba045039e00e0bc835e0c09172059832902bc0ae039428f0a39b5212f9b410a3c4c212e9f750a1c4e2049425ba1da7b506fdcae72f99b672d9c6621b9b6506cc892331890a440a2ed06bc3720de90ed06acaea091a10a654868aa9fa74e2b09656466415b1099989055d2a24a484be12b9db504ad49a5238ad6512800e46989b24058066060826a04a815a5228eb20558dba37083224b698a1056c00e4699016060944a25e926636a9a76509415700391a640581823b58dea5238eb22978c422c9a12236e8dc29f0949218d92da2418dfa7ec80daa8a412b0038ed637a8216908948a3ac85ca84840c752689b20198a2a0038dea51291a6a1c908e80a80c61a28a66091aa821d293fe8fb928a51a40c752689b20198a2aa1c909a439909637b90928368c2625b800e37a8ad62bc944a060826a031821694a82b226782ae36a86360b587d603694268c99a765228b06527883a21189e617e8c963a38d3a6198cba4ffa186a4c9469031d49a26c806628aa872424a0da00380c63a18c9603b949d031c0c651a800e37a91a636a812a291928d04ac9b20198dae36a944a060826a28aa8724258dee424800e50982d635282b2522852a3ac949e6978e7a836903a52398eea1940c7512818209a89b20198a2aa1c909637b800e396947a36a812a50982d6352948a3ac80c504ac00e69d80c7697949d003d2f2031949a28a8ace528812a512a4e24ffaa82031949a28a94a22b3812a512a4e24ffa58e003818104cc16a21340b34e092a5003c0c602c800d04ac0c65269fbe4248c2628a8ace528866287193fe04aa49e36a946a42b858e085922687f831e9d99161031c0c6111949e5238aea32489b20198156512a67a04c948a3c1912d055c9b201980c6111949e5238c922b894a239391a687493fe04a8daa3a0910a64b81b651a40c75249c3603194a25278cc62308e4e5268f5e2b58b220a6a636423817a23282ba845939e95a944a1bb815a4c793fd031c1aa50988c252794a2055a1d286f80c64ff415726c806623094a2393944a055939eaa0851a44c81820b5821637b826a85b41ab528949e33191a606b93fe06a851a00990fa06c874e52f9cbd031c1820b780c651a41af5278c9606a81ae5128aea3cd88c252794a2393948e2578ae22fe87f280641b3469851a00990fa6ee850e05041af52785e6230833605541ab528949e2308e4e5268f5e2b58b22423a1164e7944a4e3815a4ff40c70bf87422c0a33a182858e15da05a2958df219891b62ac80c606888ad056d4a25278cc6230949a3d78ad6927845651a949e61da33a755415751293fe528a1a229ca3a651a8dde52494a23938aea96f816a411948d003d1a6003412b004946a2b794a219893fe927949a04a8eee527992e65f414706ba79e0134133528a1b690199324ff412b295a1b902cdb8a526948e2b48a3a05a8c9e871944a02c94922418892949a7ad02cd4a2393949a5238ad228e8dde64c91263df9fea3e5401f006801e1558475006c0b213584da0078556006812a051861e16d8131051c5c204cc3a24db831d)))) (q (q (q (ReplayFast.packedGroup 6 0x99802a9659092425903a309a0da37b802e5bc96f6037892224182da20b96f9037c0060b0952628e8ade5bd842e03782ae26780da103841a1f59c320b68b621c340df0018ade085831e05a839e3c9402f00182c25498ade965909240e842e0389ba6085831e05a839e5bd87da24688b100ac0065c080065bfa8ca2b786966eb821603680e20c796f205a8a5e5bda85232798f25be402300580b60b0842e00a80de2b7802200b40df008953500bd53a28a953a14e86ea29b87367198a2655095221bb803e39a828500ad4f6008c6461ba9c95005c2c210b8aea96b8016036802200a800643aa31207781d61dd989e8f0402b001a5ae5bc952628f96fe70d80065bd87da0b68b62303891e3c18859008ccb629080de25481de0759325005e5ae0b08016623800610b96f254980e25bd901e5bf4017008802e2ba802a0c783260bf80169c18b5e2f68889005c02a00880162ba89ad00ac02200aa5ae2ba8b02085988e05fa3c296f879e2b0818a04b843e057849904bc5ce5c8812e10c417f96b842e008988e085853a062817e97da31225481da3759e91062e5ae0b0842e1919c368c4952e54d952a37588fe443417f05f81da028a30e47384d6125417f14e877641f84fe0ce40230b0a5ae008817ea328f3d05fe5ae0b080222baa3c20c9803305b9381008c00610b803200892aa47f92b204d929902dc2c210ba00e02d837600891fe9d3981a26c990e0858daa4b087e23099092a4792ca96ba6ae195813638583f502dc00680382c210b84aa05f8e569838082009818a06787660c080e602d8df60b68efa32b853e3ab417f10b92ce067a62a07981e2130840632b84e605f440756f8d7e10144c306792ce078809a37d80e512ad2ce0c744375ce8646347a4d20388cba10d8eba5c5442f10b941d121c2661c1898d10bc42e59f90ea5a08a5612182da96ba30e59b967224f96763318ee64449679121c42e70d967d10bc00612184c259a84aa570a2865a0842e0db9671121c00659a84aa570966662992d61219509130c0060b6966a12a95c21ba85421a38a6e1bb98a65a0803e33d84e271944ab49d84aa599874e0fc941d12ac00659a86e22b5927249e89b2aa0967a5428a2a7efa93251e908e42490962e98dae845a0da40b84aa5a085861bea4623c486360d48c5a3468dce2768dda8d682da233966e492967112acee250744870b0941d10bc00659a87068a196810f4e57a28440cf1ffa3d22d6a6aa0e240a30078cad00dc9fa2878d35001c03683480061c79af900dc55a00d408f29a865d014c052023403702880ce00d95a10cccb5a314408f479808e3069d9d023c08e9ef42631219ad1033c4aa033826211d8651098c0ce59382621368331033e76613284ce09883d213284ce09884c212a842e1aa80920dc86220c6871e03344cf02483721e485c216b86c61888005132c4aa3c744c752e94b2963944d130d0ea1c9800512ac0a2153a021128d0ce30b8de62e1443748397390f4c71e001c036128843612880060f484da0e2a4862d6a70656844a302887b6028886a19d80a20f4a71656843d31288006156845613884de80c801e0f4873e3919b49128c0a20a3446711984a26dc9b35128c4d2318446772e9ed212e9b4510dc006698433302887b5094c6e65b9408f12f909d014c49e0cc80524488036023a1d60948d9a10d850e33c901a44da671094c08e1278332984912235484c209481ca29384a21199eca7599b96779908a7bc408f984912281382fe0cc805200da7c69ea8a4e025808e12a8bca26e85de1ad913634f96a512aca92448449f44e912110dc4aa7d943334488c7242a912214085069848d9a13082520cc849d094d4d225382510cce612448850636684c21408d0e32384667b29ee67599ef210d9a522ed807a9888be60cc4437448850698498623438c8e7b29ee664f9d667bc8bb601e861a2f99a5210283332118f91014e612448a04e31c837a0548c8e0f2833214085060ec8cb22e48bca2f38bba4e085de178859a10d804e01484c64ef9baa6a09f727de88627ac44c736684667b29a527b99d6615c88461fa446712b9dae67d9dc2772886e6e043338138c720de8152131846603f833232c93821668bca17744c731ca7c6119c46632c44c3075a7c512addba7b644a719ca7f9109ce4ea4b43df06a8191056c77a05640032e78001056c3de17d9059021c08605684262d58399121c5ce12184aa94f448717384aa61684861298c6a31b92c512acc72129cbca32c44a335d8d5235b81d6127df567ac9baa7dc9f7a21b9a81125c1c607480d511bdbbe65e9c6102cc16e80380b2491445b7309d0a12f9c810b0c37e03e401b30a8c32311981a116a70a178801a3828d8617a90ee4fa81522fa83160c692c63ef8c862e18b8d006c9ee1168c469c285e200690ee4fa81520b083160c695ae3ef42c3311845a9c2801a43b8c2a30c81522fa93ea27b85e2606812e175859e0b08b8d116c45a6b4845f3618969116cc32) (ReplayFast.packedGroup 6 0x8c34017001801652240b387196f1005c00614680264c2a00e00c401307989b2005a98a83ea1ae02c80125408706079836e55f40130848daa0044213a47909283686eaa5040b360595928ce96c22b58a2a2ca8b1d005c1e6084833a0059352564935e5c68bde08594ba02c831d005c212005821a0949436592421b26c869a8a186fe2bc95924d693626058a3aa47804a18f8bde05fa0f642382ea80a821aa8d40175c692b227d8016513433b079821226c833a0e795e239387063c0a54e5c3439f37787020fda58d0cec1e6084a2b20e783390fdc35228a95850e7c7023778352060433b8ac944d084c2c20df901652e82c226c80667ef908e845a5ca51341e700197aa07997660e7833a590874e084439f00197aa079976639aa9b20b983871ba8c9691d41e752c80065ea86e239681e659082ee1bd89b20b0980e5628ade85a914a6cf41e7079981e3b894b1079c0065ea934e52c8386590920260397fa2b6925e5c586e2079438700182ee52c8e5e5ea86fa3a5934e0e1958a0fda72a1b7915a89ba3a64ad8db618d96be15097163fb857a0e782e69e286b217685d2044847236e862a36743f75628216607833a5d9a16a3dd8dee099870688889c231782ae19180da5af839f0ce9766607a3a65c5a16a80a8ffa1c1a8fe40f82e50cec33a52c43870b094b10d0c58e1988742182a93e0e1847a4e0433b60797fa1c182c256282660d086ea1e0928218f83390d0c7063fe8ffe80aa0da57a83410ced7168ce96bd0c0c54252d42c706282c61ba80060c08b120ce838f3be9cc50cec18a0c0964609495e226ca20e58f960228a92350c0cad609495e206294020b09502a4790928368302a6296023c38eb50c0c6ea57882c2540a91e423a1165928e4e424a0da3438ad64939252824a99a36a8ba626c963e36b801258086fa1618ea23a986463768cca33395ce8d68faa31183ae3009dfd094d40206282520b1d64243a9c36592963659186ea4bf4253062825226c963d094d63628a8ad6241a7ae424903a836a75636b82c25408bde085852a867831d084d34e0fc94b1062c18a600933a70d821258e812e257a311084c0065e8818a60081aa56090ea6029c361219805079cc9e418418b079975e062963a8ac94a9079c0065e8818a58eaa82560a4aea479712429900a4e38211062c1e6062975d084d06e5ae41e708481e6602421300197a239387063c0a54e5fc41e78a198060799582084800639a97a200f87520a18542a6342130018dea39a97a21bb86fe9f881265c4850612941e700197a207986ee1bfa07e1639711079e2866018006099898e5e8418b00197f22b497a24ce86f60bba49e6028f2a83d9806405958105fc27228e863e61c415f7209a866ef402f35a8d6e00b40df7a89a3a2109e9d02dcd7632b402f7d59a822109f6500acf3e084402335489dd005c00610b82c2005802200a89b218d802e0378ad69659bae429909a03680e240290e605782da02d853e41b96f25bd8a5e2488a769ec8cba302a2ca5be93a2a71970902dc0062b5a596429900a424a0da41b80b5057c00610b82c2005802200a89b200b80de2b5a596429900a424903a18d9bae03880da41b96f65bc8c9e2978c4270ca50e1f595b65be40df03780065c086369ca96e6099815e5c594da37b900241b415f00189b25cc8ade4b297020cd8636310894e05787a65ce8e4e007817e3658c8e1baa81505fc63632e853a1b0415f63980e73ac8ce23368fa5037c0065c086369ca96e64b282660b6854610d8dea39a80de5cb88525c5928a1d4803ea6e86ea30ea05a141828677785ae97e9ea5037c0065c0854610da72aa7096e500bc63696ba6ae43a9c368c496ee38982da24f802e5ca97123039ce21f6971d00bc00696b802e5bc971a1518e4e1c18cc61b0402f099885100ac02a54ea5ae43a9c368c4952a54b95420b6893e3038e4e32490de54c402b26c953628a8029008c0060b0802253d952e00591fe0fc86ee26c9536549863610b802e0b68546324878a3ff90063c1a17254a9fbe96b953900bc0060b0801600894f647f83f21bb89b254d952618d802e1baa12d008c01610b8022037802e70d95f100bc0162cea8ca4b2802d037c9b20b680de57b95f296ba6ae57896ee5798e26303a7f1037c00603780e65c0812f0e3a311039c00603783f20b6a8ca151819e8ac87660c080e64918df600982523be9eb1037d2ca19583b9008c016008842d00be00e067801e0c09106491881a25382c5008ca3a26c802200b8efe2c79092429a0da402906e8ac80dd00bc0060b6863657795ee1518911008c02228e89b23bf8b1e429900a424a0da00b906e037c00602dd6de9de96f500bc00628e89b23bf8b1e429900a4258dee18d935241b92aa5c283f202c86ee0c7a1da085a511008c00600895dd00ac00654b9526a1c90928368ad614e86ea9538c9e72e8a6e2898e4a32b95421bb8bf1008cb2aa47401726c800600580b60b0842e00895de5c095265bf8ade)) (q (ReplayFast.packedGroup 6 0x519aa820608a321098c9e514458787185ee51789b20199fbe423a116aa0818228c8ade463800a51186e2a4c947a2e98daea7382da1c794669969116161a1da31683c21918dda1c8cc468d69cb51c7c9b2019a9ce4da82d91c6c49a7314713004806653196ee432470f1a1a99519cc81e00442831d786720a087222998e0247641fb49a81fa5334303294801103dc0f6061418b0c081891bede4a793884220f9a1a794a6fa35a86f91c2cb1243a85811bed0ee07491890e0d2d2365400700183810b5c0060b5403b0018039003c006003412b0018129031c00603146f70018fa11b4c0063dc46c30019d551aec00640a46b300187b11aac00699c46a3001989d1a4c0063ee468f001932d19ec0064c54677001a829197c0064ca46530019319193c0065aa464b00191a518ac006482462300197c5187c0065a7461b00197b5185c006587460b00196f517fc0065f045fb00197bd17dc0064c445ef001944917ac00651a45e30019499175c00652345d300193fd172c00650945b3001949d16ac0065f2459f00197d115ec0065f54577001956915cc0065a8456b0019745158c006588455f0019491156c0065be455700197cd153c0065f84547001974914cc00655b451700197d913cc0065ab44ef00195c913ac00655944e70019571137c00654944d30019579133c00654444cb0019685131c0065b744c3001974112ac00655144a7001974d127c0064b7449b0018ef9125c00658a4487001962d11cc006589446700195fd10fc00653f4437001876910cc0065f7440700197ed0fdc0065fa43f300197550f7c0065d443a71239a190e7cd6a127438f04780110e1ca2a8cf43433e9926d0c1c5c64e142df21f80110b1c0061ec876a25942439c5a5f6007a65d079d93a004412f912801103eca7632e8cf5009d3be35d98bd005c9de819a53d004c0260d0936a03e812e5408012580834200980161b882c62cd81e628ea4ae51e95e236a8eb503ec0fa0d0412f0098012090801604b976a0c181e63af873618d85360b782da1d787750b7c12e09080160c181e6004976a0bb86f692f82dd0d9c37e405412f0059c36079802600483664b990161ab89b2552968a2ca812d0d9dc3603e836600586f670d81e600987364b586ae14e95150d9c0161bd81e64b5921103ec37e405802703e81e6009824270d982103ec026004976e0d98016a36935e4b5959203e94b90d9c026005964a52eaa8256480125dba3b692b9719004c306004834309097fe1b280150c1dc36090802643a9821004c01200543031bfaa9509bc6fe23742430058213343838507ecc9272e41b739281b5062c7361bd82ee1b88e5a3af85464b5a17a80a8fea09ba0d504cc2721bf898d009c026005818a02c81172ba8f3629582422cc402704c8026045818a2958aea2cc8f3600582420b64027045818a29580260848e4e00583020c1402700982fe0628aea0c9874e07e424332586ea02d9cb9062c00600581163a5946104cc252009412f7efa91e5614117009801670d8011009c11604c8aea3cd8026295818a084940204b8015084cb123a58016084858212182c5062c1aa00580b2552957e1b892fe062893e4f5412f1c1826600583022639b3e5da402704581322ba8f360098132045946e00586e23a58b1216094a6324a475009c02604b81da0ee413300586ea00181163a5838d045c01e00581161ba9c65045c01670d89b207981165d893464d08ad6090a49e561aa8258f41170059c3607989b234381320f28c461a187761bb83424ed81160db9759045c0161dd86ee00586de3978a2a2b39fbe0459c9672b9cb64239096308a11637b90c62758ea23f98dd219380420db852a3c282ad0d0c1e628a8e9651b969a131a1c650041330059c360798a2a14e942a5a282c25ad882e04c81890cec2520b6432b34689b601942df26c9811094c742a30813d086ce4e06dc6ea697413f08681b502cdc360f74017001801607982525ec80b22bb979e6a28ad604f930aaa082de5cf81165bc925e37c8f9600199ba1d6895a1ce42df001813e00581e609497b202c8aee5e99fbe423a1164c2a0fa5bca4061bb83f252240b3001813e0bc930a0ca832643e86ee001801607982525ec813e26c9a8a96380b1094c006094813e4c282f20c983660ca4253001813e0bc80160798aee6a2979e094818a60da7ae42382ba0b78cba95c817a1d983550b7c13e2a78766049425342c813f001948a001961a04f97b226c800600581e65e98ace6a2930a927a4e25cf96f2086cdf21d0a152198834211e8172421413f00180160798dea26c97a62b59fbe424903a04f97ae086973e5e7a90a324800639aa9c200f875232b89560e9828605a8465086c00600581e626ca9ce5e9413f0018016079961a0b0956237a8ed68a1973e04f92d504ce7aea099091005c00643a97b2295979e086818a224801658681aa5588aea522a30e2ce88fe5eb82de393973e2fea5be40d8131086c006295948a084c93e) (ReplayFast.packedGroup 6 0xb18cee29a867e81d403314785023b482c500ac02a140a65d00ac372066823e05c92560bd81c205b803200a83262ba816a16685ae0b28776997808e144a7169f5846e0f280b900cc372066803102ec68e12f8d0e72f9c1a15299b5023c57613a85321398c9e63c406721f98be004403705b817241a837a0dc8036450403b253801100dc2f29a8837a0dc817251681d207681c619589fa28683569bb801e13da1a623d808d003c6e612a400b03b803a00280364fd806600380c6517a91e42382ba04982da045a0f62a180e626c86ea02e40e746498e650d80e632e945693e8011045c03a00280c604982da03b80364fd86ee19a8115049c03a002945e00380ee00d93f604981161ba8129049c00e00e8036002844a4fd40ef00e803600293f6019800e511a16a80a908ea47945e43a843606e400b03b812604c8066003863e00290ea9ca947e01292f103bc0ee049c1320508e6a00d917a43a9412501812650594360799409049cd0e0494143019800e00d93fa92b90ea5044133019800e18f81323938702377957504cc00e019863e00d941a3db948603bc2fe019a6a203b406700e800e00d818204c8142061946650686fe26c80665339fbe92f90922a2a84d050c18200e81aa517800e04c94ee972912e8368e4e95394c504edad2812a53d04cc366049c00e1ba8cae1b29cba32594c903bc00e1ba80ed012c63e1bf8a322bfa4be7ef817ea5f8bde01282ea4238fda80a821e13e40ef00e800e02e80ee0498132511818a43a945d04cc0ee04ace6a003875200f85420a19c65049c13200340ef0038126a6090ea03b82e5049c03a03b82d902ec06628c829e00e800e002811602e812618f83c2191918e51982da3118e4e70d945e3a4a92e0d4a10e72d8dae36c8a21049c11600e800e84b87821608ffa70d945e8db94ed02ec11609980b9045c03a00386fe1c1946502ec98e003403b003803a26c8662660818203180ba0459c96191943a8068711045c0c600e800e1b8825251f40bb00386ea02e8daa660818200d803a031941209989b20198a322b786620039c9666d82a641287e253b905e883a02a835947d02ecdaa660818200d803a031941209991d226c80662b7a78a18c8df200380da03e8f62085831e04582e604987460c98a960fa80ba872804e05486ea4d98d7a050412703e998203186629e2803a0038a5e386813a60e9cc644a86e2163947d045c03a0318d0e07e800d03ec25601f831d031c116003403b03189b2660818203e825200d941a45d800e0199fbe424a0da423a11628a800a00e93fa162a12a0d4a4621b8947aa4c86460ca8dda3748db231693f21c8941503ed982060800e00d89b20199fbe423a02a031825200ea16a521836e51c40c700386ea00389b20199fbe423a02a6608182031a16a2b5866228a90923099b4e8838df27319c963b5864652094227a292ae27e85963288d0a69740c700389b2019a20e00d93fa1b89cc63b5a9ce505400f192800e17580c623f90ea17886d224188ea15740c71758ae2192800e03185ee0a0800e88385ea43a85e2060a262424a1aa836a1c216c40c700390ea1788dea1758ae200d85d217989b20198a2a930909230980c6085824690889a2060801236a81b69ce40c700390ea17889b2019a4c2423a02a00d85d28fb80c617a40f73948dae2ef40c700390ea179812a17889b2019a4c242690e617585b219287524a280fa29186c100dc03617980f600390ea04a86d203d8036179800e43a812a16c85d632485e226c8066930909a439909240eaa82060826a04980c608085ea1d580fa0868bbe12ea95d086c99612e88b1080c0f600d85e600390ea04a85b21758c92178aa82060826a04989b20198ad60bc8e5a2ef899656d8202157412700390ea04a86d226c806600390ea178aa82060812a16c8ad6031a4c20e1909230987e236a8e7e04986e617a41b718d82d681e85c9049c00e43a85e226c8066930909a439909637b87d628e8dea1d5a45a32e82b20ab8d3a1bd86360369b0903dc0f643a803603d812606d821a51f9a021b886f208582462608181086c51a51f821a1bc863e14689b20198ade4da86e20b9a84a87041b706d80f61d58666092812607ec6ca53141b74d480f5049c0f6049935203d81261d58cf607e818206d86ca53241b7a478cba42690e62c490b20cba86d049c1fa0608036a47909a439a4ae03d936a52090b21d9947626c806606d812632ea9b5079d8a232e80e607941fbaa280f703daa8206040f71ba803693d80f600d91ea53b824a14681fa1bb8216260806503dc03609a863e03d8a3aa47a4ae47a9096429948637b900a0ad87821e380da1bb85364c09282510868631183b507ecaee0bc8b0e70d8a4207e94f1086ea8a060403787185ee00d811770d81161c2403787185ee1ba858687185ee51789b20199fbe429900aaa0818246482f210982da4af842e086a89632594661bb9cba37aa2de33d89be2b2aa0200d8359109c9b20199352))) (q (q (ReplayFast.packedGroup 6 0x55808e212814e2e2403301e803225380aa43b8052033809902ac032253a0520269cc500cc07a02b9cc602a989299785a60038032126831a16d825902bc0ae252801204585a502bdcc602ac07a00b92e21698c4e00a408f48a9cba03980dd00ac07a00b809a00a99b607281ae438809210aa8a605ba40e26281927259cba01e90e2719849218c8bc606b82a60319c3a0c6808e11f84a100ad9b672e801203784b600a80ba055402b01e801272e80de1248126054802e06b90e22f1802a02b80a900acbc601e90e20049cba0378492049802e06b816e00a80af31f84a28bc402b01e802e026842a0049cba0f2802a0b980ae7d19f522439df9049de4a2109e4d00ac07a07c8cc200a411f00a81f1026cd0e004807a00b83ca72e809a3608d5a03784b612486fa66d80ae7d19f527618c5a438842a7bf9dfa0568a7a7cc850a6e840af2109cb1026c07a01981ca35881bd01ec2d2026a53e04da05204d8012026813202b807a0478846049413704a800a2538cad04cc12a35b8cad04ac1f600241270e99991047db321239e49026ccae44e800a026811e2538012014a052009411f07a8512366409b44e800a35d809a019408f054808e3ef411781480f366d9cb62119cad01eda3a01e9ea5030c94e002409b07a83822f38a91018c31e03c8082159823a0918062495a7d9018c00a0c7806207b809a35d82d1026c1ee0c7824604580f2020809a2a6811e0308e361268dea38f89f2297a3fe25540c321c833204d89563e280c223e84526b4411f37085ce04e41170c785c212c410b08e825604240f30c780f2277972294f40f30c780b603c81cd042d25600240f3968800903bc566206800902dc1e2002409b8f082fe0be831e6c4809a5c8839a9f389dd018e6125c8828d016c29a126402f01780ee02d80ea0de80f2169802e01780b603a80ee0de80f21699bea71980720758dc672c803607080da72b8042004a5ae0478102018823e01684f103cc1d672c816e05ca5f60e6a03672e8bda72b804267f88a2004806e040938241540eb3c7914102dc05e02d914297d936502dc05e03b80b672e85a680d80660729c6666d9cb672b9b6634b841603a40b70de80b6019836253440ef9c291421698d6a32640ab02a8d323459ead02adea23469f61017c1da72c81c66d981d266d801e01798c26fa8cae72e936613884d672f9c1a3168d16585405f07499b60719b6602a81da72c806672da03632b884a8019bea72e84e2102805e0f49cbd039c15612d80bb2109d8501ec8467a740736fa83fe72d4063047810297d9cc607481c207580da00da5ae14e9cb26fa91420de823e3229cae32b805b01e8bb66d988363538d6a24c9cbe72da696231860642f951a57496ce5b28ada01c9ba5010dcb272b883e72d402f5348b6e040823d009c02e009400f0c7809a054808e0c981762bba7f6003869a01080c60399ce6018845a265805a1ad85ae1dd82ca02e8531016c0c69fd85da4388059018d9c69fd9ce60189cba03185c616e82ca02e9ca272482221df840e3d5853213a8f2e1f680f1039c042031a7f612f9cae66d806203985c616e8bda0b280ba7259c8a0e8933208881fe9528f4a0048b522119c1a10a9cb5039e7f60f540c76f184be6f0405b0f59ce66719cfe72489a626640437199c7a01085c639f8459010dc7a66b9bbe719a7f60b2846e71893323b2815e16e8bda71783a21f981fe9528f4a0048b52647842a0d1400f02383260c7809a05481762bba7f62baa2f29c59d3e0109c6e7199bbe71e805a11b9332003a54a1b790b5016dc7a71b8baa66b90e2108991e71d82aa0169c11010dd3e9fd868601040a712f9941010c0ba0109cba003877e728404312f93323b29cae6f0a54a265899242d80424e2408f02681ae0be82fe3cf84822d683a200c808e029831e4b887ba002408f02380a70c582d1023c2fa0bf84822d683a200c844e02681ae3cf83b20f280a68bc808e11b9c1271b9bbe66b9c7e9a180623e68f4e088822e71785ba057408f0be82fe1208b5a0e880320238c4e00440bb9f584be031408f0be82fe1208b5a0e880321139d3e0239cba9f58c460648542003408f06b809a2af8ac20bd82fe3cf82fa8bc81461208b5a0e89d3e00c844e0238e9612f800a06b809a3cf83b20bd82fa49580d614b8fc262c86a243583060f1408f02e84be002808e031dc966f082a666d40bb9f5800a023c8360ec92561ee8fc20238192255854243a84d1023c9523608ec2569955e43c95b900cc2fa02682fe1208b5a0e881ae3cf83b20f28c560bda2f2029803211a85c2171831e002925680f80d614b810a1a880123a5808e64784be73f98826a69a0e3488cd1023dcba02380ba3348d1a3449ea502eda7e7d488467db408f6819dfa2119dfd00cc65a9cc402b00a850a997402b0dc819a08fa7f605c92560bd81c2072803605b802a27e8a1a28790d6081820e8c3887a0c9a20a2a7803202385129c592321ac86be29a849a7e0408f1488966) (ReplayFast.packedGroup 6 0x325800a0538f06130403b00e82dd05dc03a012414333c8049049dc3601241071ba89b200581061798022049960a4bd81421bf817610d9016112804905dc106049960a1bf9ca9049c63a18f86360088ace28a812605d86fe7ef90923099b4e062804a0d986ae543418b0088542289417717984361ac9ca9049d4fa57180e674f410700881064bd8a2a923801649041070418016008814228aa48e04994f9050c022554a98258241070088016179814228aa48e05d86b2405810505de12e008414300880162b5960a27286fe09c9c9672a9cc65e3a81638987324059cb6344804901ec01e01240230088079046e1aa012407b5a584a604695561918016583826601e96e61bfa03a5dd407b5a584a60469556191866201e9c95046c11a66096e5046c4a6005960e1bf85e65a5811a007836610d807a14e9e99046c142129402300896e64be84a601e802603680e6048955628f811604686ae5e54023129807a06580220128542719402319b81be04880fe04492fa26c81960eb9bca05da78a013818a01e816e5e18c4611881c6008a5f20b441c74be9776638977e33c92ed06fc11e129419319b8a66039a44d05ec0fe01341431b2977504dc67223d41330238b2d045c04a09b810700586ca58140e30a4874ea30404b00580de06f82e604c8ad601281160648a3a099a5964258dee05082da88386620f792d61bb810627e813a8109e8a18983be13c81360388dc20ab821688483961b98fd20094107045819209981be0b981322b5a596423a02a01289b210c81420b6a20e0f782ee0cf817a25ba472223909640b865e071859e341a86a041a36623e8e6605388120d085fe3029249071c13206f81160b98ad6064a596423804a26c843205082da88383de39682ee25b8af617f414306f81160b981322b58192965909637b804a37a865e2f083de39a82fe1d48cfea6e803e39c928a141a07e3e981826f284f23de864204e81426eb8e3e03685ae60941c319c88ed055ca3a22d88ba23f891a1f5899619ca32205541bf43a8049002c1f2002414f053800900ec03a00241230488009040c10200241bb250800906dc93e00241af0778009069c1d2002419f0758009044c112002419b069800903fc0fe00241971548009063c19a002417305c800905bc16e002410f0438009062c18e00240170058009061cae28eb4183136828502bc0ae72d40970259cb105fcaae1d141371d78135016ca2a01640eb03a8321011c046082417720d8809056c83620040132218011055c87a004414f24d8011051cc4a00441230488011050cc3a0044103040801104eca5e004413788691f104cc04a43a82e604c82da045804a0378192a47908e80aa16a88386ca5de413301290ea0b9813218f80de064413300281161ba811e923a98228d838e064412704980da0474127a478a3a09a863e8af41170458485012c34e012411b18f8119047c6ea009411b972826a3c841171b29651012c49a0b9811601296620468196584411b26c965a7ef908e845a5ca0ce404b04589b20b980de064811a0b6a97618f93ba6138ebe012411b037819226c82e6094869204692d65e2411b0b980de06482521a481167ef908e80aa16a5e6836e5de411710182e62b589b210c8486847a49e0b682520f7410720a8d0103cc28a16840e70468009037c2c200240cf01d87ed031da2220f884a68740c379a9e662109a25015c87e00480c2031805669040c720f884a68f40c321f80c200440ab21f801200980c602a80ce2109a4612b99e9033d21e7b140c721f801200980c6033884a4608055033d1de00940c720f884666f40c37b39a462109ec502ec4ae6fc40af6fe84ae71d40ab76c84ae7b3409f20f9c6d026c50e81640976fd84ae71c4037158871615e4023007802214940173b880362a6819e8a997262868096026801623e40975c980360c7801e02581061738261005c50e33e9bba005409b8a9819e0bc80368f0849a02684da32b8455026c2f200da3c2852809700d806101ec6ea1b984a501acfa63798439019c68a7f4405f0bf86d5016cace8d240577b088467b3402b0768009009c00a00a805e009402b015802a32b4057015892d00ac056009805a01a8056016802600a845e019405b00a807a009405700a8026015805a01ecd7e35c8065016ccae015d9b6016802a01e9cba03c80966cc9dfa0159f49025c09672d914e70640976ce82266bb408f004894a002407b5378025016c0261359366009841e610402b00a800900cc152016402b009801e00a8096027831d00ac9b220089b200a9cba009853696b8a5e1a3880e3b293369baa23a2f5863600c405f154805d00ccb3e1c6402b028802700a807a0098c8a25f94d20258cae0ea8032023859235a8c4a9c28051023c07a00a802603094d100ccbce1808a0a2098f3e34a402f2208011009c02a32b800a00a802670c801100ac00a00b8032023a052019802a731402f01e9cc600ba34e00c807a04785a5023c01201e922a)) (q (ReplayFast.packedGroup 6 0x15c026015848a01f40830279c7501fc2de03180c101dc47a00440731d48011019c27e0da8065017c68a08d804e093810e0b240434a2801100ec002719401f00e80a2007804a09e84e2698403b0009c8500dc03a00d87ca4d28cad00ec03a010804a007803500ec03a4194043343803a226a4e673c403b00d84e273d80a273c89fe6309cee344807900dc00271c402f14480d9000c03600083aa010802e0b4a65e054812200280ee003402f0008036010807297c802e0c88146048800a00e814a1f7404345085a631c8cae32c81462f3812202a4037000807201091421698c7232b8cb230d8035010c07200080420b4805e0248392201404301ca5f22f48322024880601d848a0104077710883e2109c4a9be99a901cdcb202584be1229cf297c9c45017c05e12f8043010a6fa009405f37f9ce69be8842671402f2f4804a812889e3499cbe1229c51000c00245085a631c8cb20008096169802e2ee80372f380ae010883e02e402f000806205b81720ea91421698cae8138c720e78cb22f28bce0b78102013938216685dd000c022018a5f600b800272e9cf2728877e00d805e193a70a18786aa0368922050403797da70a80d8dfd000c062000a70a80d84be0104003018800200d405f2ba83022cb40379c284be72d4003008806297d8c0a34b80da03aa03614184be72b9cb270688a2000402f16b806297d8036036802e17098d6017809a9c5405f7249cba713805e1a9801100bc4be00d9cb67229cb22e585c61709bc207fa0366f09cae41588a203340230f280ea00b80220f280379c2806100bc0221698c720e78f89008c02e169802200b807231e83ca00d80e901cc3e60f39bf900dc02e0fe80be31c837a008807203e83ca12c853a14f84ae14085060e2807e06781520129bf66d59c02111831213f804e2319bee00d8b6a15b40371b382a239aa35200d855a08e80f100bc0fa0f2802e01da5f62f480ea140835e02d407700b80fa0f285c203a85060b480da067800d00bc02203e802e01d84be0d183e673f407701d80821058681020dc1e0f899c100bdc1a0f99cb5008c0fa71d80223d99c120f69be200b80772f4835d00bc0fa0089c7670483da6f885c67209c6639f9c79008c0fa00885ae023808200880fa0f28076034808680d991e04e802d01dc69a6ef9c5e07f83ca179857e3f3a0361718f1a71b815e01d8229008c0820dd9c6603e83fa02f810a183861271780b2008869e004847a12c807e0c480f2013410b0f2998a2da85a5023dc5e71983ca00480ea1a784fe71a40830dd988662280fa0f285c20fe80be020810a662a53a2ff82be0239bdd042c66203ec3ca70180fa97d806103ec0fa71d9c6210699ae0fb9c120f282d203a850606780d903ec0fa12f9ca21049cfd036c6da03640fb725841272d40db365804902cc5f21b18011023c4fe03a40237329bee0ff9c69004c0fa00483ca00580b2018831e085808e03681ae8c4802204291be6e98646119410b03e80120f2806202381ae8c48ad600840fb02380120f281a603aa04e9c585a5004c0fa0058012046816e05c810a1199242576a78a05e811d042c11a05c816e044802202c810a28f89b23bf8b1e424a0da1a1801205582169d381326eb808e03f81a6013a78a13196e21dc98669534157044802202c89b23bf8155046c11200880b20428a3e26c8efe2c79092309831e085811a055dba604cc0da023411b005960a9429605044dc368c4808e04480fe06781ae8f083ba3cf41172ba80dd042c12202340fb042927e004842e37c81160088ace9e289b202c8016571811a03680fa6e9813a085831e067968e0229cdd046c11e13240fb18c80da03e817e6e982160c7832605b8a961004117295808e8c4819e03e817e8f0410740f8049004c016041849e04580b2119811a43a86ae00884ca2b586426eb80da004411b041846602c83f2046a976008411b70d8115041c11670d8105045c13204680b2045802228e8106a1c90922b5804a1308c9224889b200485463c180b2036812285884c9045c33601285e602c8aea43a86b206280de04583f215aa3da130413304580b1046c016119408b0228159037c30204c40b3037954e05584aa02c802204685be557411b12a80b20419522063811902cc0b2063c4aa34386ca553415700594f9042c9b25a4408f0478013127801200789b2151808e02d810a0c740ef0639381023dc360088016119816a1308c9e2b780de12a826612798f27ef856a424909606681ba33c903a8368dee8d488ea23d888e19d89f20558e81004c9b21518012023856a03784aa00584660088ace965909a439804a24584c206d831e08582561a59ba608e80ee06584ca106a7b106dc16a1f498f1023c56a0128aea43a8a562cb867a02391121304013004818b2ba8a5606d8b2d004c9b2151804a2b78c9606680de12a8022965909a439818a14d8196132a14604e8672053801223d8c0a32e8962130418b1518ade03784aa008a596424804a) (ReplayFast.packedGroup 5 0x18619020c01618585fa2b5811e188a596424a0da02080b9047ce96927801a03b801e041c02a01e818e56840ff38f8e3637a801903dd03a012818614a88b103cc09614c4003056800103ae8aa000406b01a8001039c0f6000403300c8001032c1b200040c7403800102cd3e200040ab3c18001029ca82000409f03c8001026d21a00040973b98001024d3a2000408f4448001022e1c20004083a4d800101fc896000407b9f98001019e27e000406314f8001015ccc600040533258001012cc920004047247800100ec922000402f2498001009c916000401b01f8001002c2120004007341a86a2ae812d000c07a000817a047819e1ba8039000c00600080261b980c1001c01a000807a9fd802e011800605d809e00980a66474007000801a00ba7f601e812a0028006024a709011c07a063402f9fd807a97c808e063401b000802601e80521b980c216980ea012809a02a8c8a018400700b8055000c12601e8002067815d000c0660118016006807a1b980c2008815e00d800284d8082001861e19386aa246809604d408301e8122024808a020406701e8039011c07a0ea995205b81720118066039836a01380b2031406701e83aa0b399523228066014814a02680a9019dd3e11d4047654817205b807a0eaa3e6039836a01385a605580c5006c01a01e8145006c12603f807a0ea8016041806205b817243580ca38486620148df2006804618b834a05086ee01940cb37c85b61708e1203241070eb809219ba49a16d85ce05940ff01e83aa0c7816e05c819204180fe3cfa31e01341930c7807a02c8151063dcc6721848a12f9c5a97c9d0d05fcc9e240417b01e815f0b4832297c84b1051c37e7f58192822836a018816e08c408f026808e01540eb05285a502cc0ea02c81461694047011a6f6013415b2c08b0a01f401b0238e16006406b343a6cd004c06a004413f04f801100ccd0e00c40e30388011012c70e01241571a6824201241530948011014c052012401b0068049052c39e01241471a6a71500fc03e00441430a5801104cdc0e004411b1998011044e876004410f46d8011042e9c200440fb436801103ccd0e1a340ef96f8011036ccfe00440d3a6e8011033e5c200440c70c38011030e6aa00440bf81f801102ee20e00440b7924801102cc69a81340af11f8011028ce6a004409f3608049026cd76012409733a8049024cc46012408f35a8049021c2fe004407f3438499019c4ee19392d6133405f019805d))))) (q (q (q (ReplayFast.packedGroup 4 0x11c01601181160144047001805a011805601a8035015c05a0018aea28f804a2b88e4e01580260998216017806626c85a9019c0062be8892205806601f80ca41389ce05a8f460b8a3c1017c0060128046031883205a86e603b405700185620248056125808e0258471016c18a014ce9600bc01a008c07a0279d0d001c00a17d800613a995205b805d001c00601b85f9001c02e01e80ea01480061828016185a97672886221a1861e007802100bc086014807a00186ba01b85fa01682169f48122067802e73c406f001860a2ba80de43a818a188861a3938099016c00618286ba01e80ea030806e014801618585f6a5d9bc601690ae18887d636a811216d8442010408701e80ea02180060058616033990e0c7a3c208585fa1a5815e06586b9007c0a2060803d001c00666084e9001c5f60018a3e0078aea009821602080ee01e805205c816e435825e02e806e1888f36393802a62685a636a8a5637c8e3a8ba926d020c07a03a40272ba832601e80ea021401f05485fa2b5a596424a0da022400704585fa2b5801618580822a88006053861a007801a188a49e015810e744401f17e8ad69659092836808a02d400717e803600780260018019020c1160204007) (ReplayFast.packedGroup 3 0x3098a2a0c7821694b8daa00b813a0b4802224b801a17085b637a81a209d80fd000c00600b8b1200e80360538046067810600aa65e0c285a6000803205892c6003404700580ee2bb854e00782d100bc00600e80360118dea2c4802d011c0062c4801a971401337a811a042803e03680ae15c8ca200440270018026045821605f402f0428069005c006005805a011802e10f8052062857602980f1016c05a00bce9606a802d016c006011804a01784de016843e86da36e44b908e26c80b214c84e602a8115016c1320388059017c62a04f405b0018046139809215d405706681c1)) (q (ReplayFast.packedGroup 2 0x3c9b200080160fd854e005818a0098579000c07a001800e05a803a000a4c2424903a2b4809e22d888e00b80120538055004c006003816a00e8002930909240e8ad202788b6224802e04e8016194857a039801e0108dea00480f61698ca20188e3a6f3400f00180022c4803a9309092) (ReplayFast.packedGroup 1 0x800e43a804a26c851637a811a028810a007807200f8042034855616980be03e807614185123708bc60e58cba16b804e03f8ae604080d5))) (ReplayFast.packedGroup 0 0x28082001807a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z738:=zu 14 0 [12,6,30] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1367:=zu 26 0 [27,30,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1649:=zl 31 0 [30,29,23,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1651:=zl 31 0 [29,27,23,15,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2170:=zu 41 0 [43,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=zl 47 0 [46,45,39,63,15] (by decide)
  have Z2460:=zl 47 0 [46,43,39,63,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3163:=zu 61 0 [60,57,53] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3229:=zu 62 0 [58,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3408:=zb 8 4 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  intro h8 h16 h22 h62 h64 h78 h80 h87 h90 h94 h102 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s27894 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 31 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1003,(R (zp true [7,14,35] [] 0 0 (by decide)) u8 8),Z1003,Z1003⟩,⟨(R Z1779 u102 102),(zp true [35,38,47] [] 0 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [15,17,54] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z174,(m.conC 0 (by decide)),Z174,Z174⟩,⟨(R u87 Z1186 87),(zp true [11,14,35] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2050,(zp false [18,53] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨(R u87 Z2832 87),(R (R (zp false [15,51,54] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z429,(zp true [11,26] [32] 0 1 (by decide)),Z429,Z429⟩,⟨Z1382,(zp true [14,28,35] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,18,27] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [18,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [28,55] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1579,(zp true [26,31,47] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3319,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 37 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1027,(R (zp true [7,19,62] [] 0 0 (by decide)) u8 8),Z1027,Z1027⟩,⟨Z1850,(R (zp true [37,55,62] [] 0 0 (by decide)) u102 102),Z1850,Z1850⟩,⟨(R u124 Z2671 124),(R (R (zp false [15,20,33] [] 0 0 (by decide)) u16 16) u80 80),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z194,(R (zp true [7] [16,32] 0 1 (by decide)) u8 8),Z194,Z194⟩,⟨(R u22 Z1216 22),(zp true [11,26,62] [] 0 0 (by decide)),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2085,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),Z2085,Z2085⟩,⟨(R Z2864 u64 64),(zp false [17,20,39] [] 0 0 (by decide)),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u78 Z496 78),(zp true [14,28] [16] 1 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1421,(zp true [14,35,47] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R u124 Z3103 124),(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z747 u16 16),(zp true [35,41] [16] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1609 87),(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk49.1.1.2.1.2.1,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3390,(R (R (zp false [29,30,63] [] 0 0 (by decide)) u64 64) u94 94),Z3390,Z3390⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 44 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z1093 u86 86),(R (zp true [7,28,55] [] 0 0 (by decide)) u8 8),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1887,(R (R (zp false [15,20] [46] 0 1 (by decide)) u16 16) u80 80),Z1887,Z1887⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z318,(R (zp true [7,14] [32] 0 1 (by decide)) u8 8),Z318,Z318⟩,⟨(R Z1276 u26 26),(zp true [11,35,38] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2883,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z2883,Z2883⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [19,28] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u90 Z1453 90),(zp true [19,26,62] [] 0 0 (by decide)),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R (R u62 Z3179 62) u64 64),(R (zp false [20,54,63] [] 0 0 (by decide)) u64 64),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨Z883,(R (zp true [37,55] [32] 0 1 (by decide)) u102 102),Z883,Z883⟩,⟨(R (R Z1648 u16 16) u64 64),(zp true [28,38,55] [] 0 0 (by decide)),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3488,(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 51 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u22 Z1111 22),(R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u102 102),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1996,(zp false [17,20] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨Z2793,(R (R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2793,Z2793⟩⟩,⟨⟨Z380,(R (zp true [7,38] [16] 1 0 (by decide)) u8 8),Z380,Z380⟩,⟨(R u90 Z1347 90),(zp true [14,19,26] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨bk43.2.1.1.1.1,(R (R (zp false [3,15,51] [] 0 0 (by decide)) u16 16) u80 80),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u124 (R u90 Z2987 90) 124),(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨Z599,(zp true [26,41] [16] 1 0 (by decide)),Z599,Z599⟩,⟨Z1507,(zp true [19,35,62] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u80 80),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3258,(zp false [23,33,39] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨(R u87 Z980 87),(R (zp true [7,11,14] [] 0 0 (by decide)) u8 8),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [31,37,55] [] 0 0 (by decide)) u102 102),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.2.1.2.2.2,(R (R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 24 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 33 0 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1007,(R (zp true [7,14,47] [] 0 0 (by decide)) u8 8),Z1007,Z1007⟩,⟨Z1784,(zp true [35,41,55] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨(R Z2649 u60 60),(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z179,(m.conC 7 (by decide)),Z179,Z179⟩,⟨(R u87 Z1190 87),(zp true [11,19,31] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2055,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z2055,Z2055⟩,⟨Z2841,(R (R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z455,(zp true [11,35] [16] 1 0 (by decide)),Z455,Z455⟩,⟨Z1391,(zp true [14,28,55] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u124 Z3087 124),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [31,37] [16] 1 0 (by decide)) u102 102),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1588,(zp true [26,35,38] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨Z2435,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),Z2435,Z2435⟩,⟨Z3324,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z35,(zb 38 2 (by decide)),Z35,Z35⟩,⟨Z1031,(R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u102 102),Z1031,Z1031⟩,⟨Z1859,(zp true [47,55,62] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2677,(R (R (zp false [15,20,54] [] 0 0 (by decide)) u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [26] [16,32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u87 Z1233 87),(zp true [11,28,41] [] 0 0 (by decide)),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2095,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z2095,Z2095⟩,⟨Z2869,(zp false [17,23,27] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R u90 Z501 90),(zp true [14,35] [32] 0 0 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R (R Z1439 u26 26) u60 60),(R (zp true [14,37,55] [] 0 0 (by decide)) u102 102),(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u62 bk45.2.2.2.1.2.2 62),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u62 bk45.2.2.2.1.2.2 62),(R u62 bk45.2.2.2.1.2.2 62)⟩⟩,⟨⟨(R Z773 u80 80),(zp true [35,47] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u87 Z1613 87),(zp true [28,31,55] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2505 49),(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3415,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 47 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u22 Z1099 22),(R (zp true [7,31,38] [] 0 0 (by decide)) u8 8),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨bk45.1.1.2.2.1,(R (R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u80 80) u94 94),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u62 Z2748 62),(R (R (zp false [15,24,53] [] 0 0 (by decide)) u16 16) u80 80),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z330,(R (zp true [7,26] [16] 1 0 (by decide)) u8 8),Z330,Z330⟩,⟨(R u90 Z1283 90),(zp true [11,35,62] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2170,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z2170,Z2170⟩,⟨Z2887,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z2887,Z2887⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [19,38] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u124 Z1458 124),(zp true [19,28,41] [] 0 0 (by decide)),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,51,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R (R u62 Z3184 62) u64 64),(zp false [23,27,53] [] 0 0 (by decide)),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨(R u90 Z924 90),(zp true [38,55] [32] 0 1 (by decide)),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1656,(zp true [28,47,55] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨Z2522,(zp false [6,23,27] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3496,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 54 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u22 Z1115 22),(R (zp true [7,38,41] [] 0 0 (by decide)) u8 8),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2015,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z2015,Z2015⟩,⟨(R Z2809 u23 23),(R (R (zp false [15,30,54] [] 0 0 (by decide)) u16 16) u80 80),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z391,(R (zp true [7,47] [16] 1 0 (by decide)) u8 8),Z391,Z391⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [14,19,38] [] 0 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨bk43.1.2.2.1.1,(zp false [3,17,20] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk43.2.2.2.1.1,(zp false [18,20,53] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨(R Z614 u80 80),(zp true [26,55] [16] 1 0 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1516 u94 94),(zp true [19,41,62] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk45.2.2.1.1.1,(zp false [5,17,23] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3263,(zp false [23,39,53] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨Z991,(R (zp true [7,11,31] [] 0 0 (by decide)) u8 8),Z991,Z991⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [31,38,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [9,23,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 33 4 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1017,(R (zp true [7,19,28] [] 0 0 (by decide)) u8 8),Z1017,Z1017⟩,⟨bk107.1.1.2.2.1.2,(zp true [35,55,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R Z2653 u60 60),(R (R (zp false [15,18,53] [] 0 0 (by decide)) u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z186,(zb 61 5 (by decide)),Z186,Z186⟩,⟨(R u87 Z1196 87),(zp true [11,26,28] [] 0 0 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2063,(zp false [20,54] [46] 0 1 (by decide)),Z2063,Z2063⟩,⟨Z2847,(zp false [17,18,27] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [11,41] [32] 0 1 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1408,(zp true [14,31,38] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨(R u107 Z2241 107),(zp false [3,20,39] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3095 124),(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(zp true [31,41] [32] 0 1 (by decide)),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1601,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),Z1601,Z1601⟩,⟨(R (R Z2459 u16 16) u64 64),(R (zp false [5,23,63] [] 0 0 (by decide)) u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3339,(zp false [27,51,53] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 41 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1037,(R (zp true [7,26,55] [] 0 0 (by decide)) u8 8),Z1037,Z1037⟩,⟨Z1870,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z1870,Z1870⟩,⟨bk49.2.2.1.2.1,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [62] [16,32] 0 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u87 Z1237 87),(zp true [11,31,35] [] 0 0 (by decide)),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R Z2099 u102 102),(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2874,(zp false [17,23,53] [] 0 0 (by decide)),Z2874,Z2874⟩⟩,⟨⟨Z512,(zp true [14,41] [32] 0 1 (by decide)),Z512,Z512⟩,⟨(R u124 (R u90 Z1443 90) 124),(zp true [14,55,62] [] 0 0 (by decide)),(R u124 (R u90 Z1443 90) 124),(R u124 (R u90 Z1443 90) 124)⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,27,51] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [20,33,39] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [35,62] [32] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1617,(zp true [28,35,41] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3433,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 10 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u22 Z1103 22),(R (zp true [7,31,62] [] 0 0 (by decide)) u8 8),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1955,(R (R (zp false [15,39] [46] 0 1 (by decide)) u16 16) u80 80),Z1955,Z1955⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z335,(R (zp true [7,28] [32] 0 1 (by decide)) u8 8),Z335,Z335⟩,⟨Z1292,(R (zp true [11,37,55] [] 0 0 (by decide)) u102 102),Z1292,Z1292⟩,⟨Z2178,(R (R (zp false [3,15,17] [] 0 0 (by decide)) u16 16) u80 80),Z2178,Z2178⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,30,51] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z567,(zp true [19,62] [32] 0 1 (by decide)),Z567,Z567⟩,⟨Z1468,(zp true [19,31,38] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk109.1.2.2.1.2,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u80 80),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R Z3234 u64 64),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z958 u23 23),(zp true [41,62] [32] 0 1 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R (R Z1672 u80 80) u94 94),(zp true [31,35,38] [] 0 0 (by decide)),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨bk49.1.2.1.2.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3503,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z161,(zb 55 1 (by decide)),Z161,Z161⟩,⟨(R u87 Z1178 87),(R (zp true [7,41,55] [] 0 0 (by decide)) u8 8),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2021,(zp false [17,53] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨Z2818,(R (R (zp false [15,33,51] [] 0 0 (by decide)) u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨(R Z400 u80 80),(R (zp true [7,55] [32] 0 0 (by decide)) u8 8),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R u90 Z1359 90) u94 94),(zp true [14,26,35] [] 0 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,17,30] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk43.2.2.1.2.2.1,(zp false [18,23,51] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨Z618,(zp true [28,31] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R u62 Z1523 62),(R (zp true [26,28,37] [] 0 0 (by decide)) u102 102),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(zp false [5,17,53] [] 0 0 (by decide)),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,⟨Z3298,(zp false [23,51,54] [] 0 0 (by decide)),Z3298,Z3298⟩⟩,⟨⟨Z995,(R (zp true [7,11,41] [] 0 0 (by decide)) u8 8),Z995,Z995⟩,⟨Z1748,(zp true [31,41,62] [] 0 0 (by decide)),Z1748,Z1748⟩,⟨Z2574,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u80 80),Z2574,Z2574⟩,(zb 27 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 35 5 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1021,(R (zp true [7,19,38] [] 0 0 (by decide)) u8 8),Z1021,Z1021⟩,⟨Z1833,(R (zp true [37,41,47] [] 0 0 (by decide)) u102 102),Z1833,Z1833⟩,⟨(R u124 Z2665 124),(R (R (zp false [15,20,24] [] 0 0 (by decide)) u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z190,(zb 62 2 (by decide)),Z190,Z190⟩,⟨(R u87 Z1200 87),(zp true [11,26,38] [] 0 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2081,(zp false [23,51] [46] 0 1 (by decide)),Z2081,Z2081⟩,⟨Z2856,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u78 Z486 78),(zp true [11,62] [32] 0 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1412,(zp true [14,31,62] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk43.2.1.2.1.1,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u124 Z3099 124),(zp false [20,27,51] [] 0 0 (by decide)),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u94 94),(zp true [31,62] [32] 0 1 (by decide)),(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨Z1605,(zp true [26,41,47] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨(R Z2484 u80 80),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3357,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 42 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1042,(R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u102 102),Z1042,Z1042⟩,⟨Z1882,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z1882,Z1882⟩,⟨bk113.2.2.1.1.1,(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u78 Z284 78),(R (zp true [7,11] [32] 0 1 (by decide)) u8 8),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1247,(zp true [11,31,47] [] 0 0 (by decide)),Z1247,Z1247⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(zp false [51,53] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨Z2879,(zp false [17,27,39] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [19,26] [16] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u124 Z1449 124),(R (zp true [19,26,37] [] 0 0 (by decide)) u102 102),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk109.2.2.1.2.1,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1626,(R (zp true [28,37,41] [] 0 0 (by decide)) u102 102),Z1626,Z1626⟩,⟨bk113.1.1.2.1.1,(R (R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3462,(R (R (zp false [29,51,63] [] 0 0 (by decide)) u64 64) u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 48 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u22 Z1107 22),(R (zp true [7,35,47] [] 0 0 (by decide)) u8 8),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1966,(R (R (zp false [15,54] [46] 0 1 (by decide)) u16 16) u80 80),Z1966,Z1966⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u87 Z343 87),(R (zp true [7,35] [32] 0 0 (by decide)) u8 8),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u90 Z1336 90),(zp true [11,41,55] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2204,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u80 80),Z2204,Z2204⟩,⟨(R u62 Z2963 62),(zp false [17,39,51] [] 0 0 (by decide)),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R Z588 u16 16),(zp true [26,35] [16] 1 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1490,(zp true [19,31,62] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u80 80),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3238,(R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u94 94),Z3238,Z3238⟩⟩,⟨⟨(R u87 Z968 87),(zp true [47,55] [32] 0 1 (by decide)),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1676 u80 80),(zp true [31,35,62] [] 0 0 (by decide)),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 20 2 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(zb 57 0 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u87 Z1182 87),(R (zp true [7,55,62] [] 0 0 (by decide)) u8 8),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2046,(zp false [18,23] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨(R u87 Z2823 87),(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z404 u80 80),(R (zp true [7,62] [32] 0 1 (by decide)) u8 8),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1364,(zp true [14,26,47] [] 0 0 (by decide)),Z1364,Z1364⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,17,57] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(zp false [18,27,51] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [28,38] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1573,(zp true [26,31,35] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [5,18,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R u124 Z3308 124),(R (zp false [23,54,63] [] 0 0 (by decide)) u64 64),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z999,(R (zp true [7,14,19] [] 0 0 (by decide)) u8 8),Z999,Z999⟩,⟨Z1772,(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),Z1772,Z1772⟩,⟨bk49.2.1.1.2.2.1,(R (R (zp false [15,17,33] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(zb 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 31 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1004,(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u102 102),Z1004,Z1004⟩,⟨(R Z1780 u102 102),(zp true [35,38,55] [] 0 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2626,(R (R (zp false [15,17,57] [] 0 0 (by decide)) u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z176,(m.conC 1 (by decide)),Z176,Z176⟩,⟨(R u87 Z1187 87),(zp true [11,14,55] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2051,(zp false [18,54] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨(R u87 Z2833 87),(R (R (zp false [15,53,54] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [11,28] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1383,(R (zp true [14,28,37] [] 0 0 (by decide)) u102 102),Z1383,Z1383⟩,⟨bk107.1.2.2.1.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk107.2.2.1.2.2.1,(zp false [18,51,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [28,62] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1582,(zp true [26,31,55] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [5,20,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3321,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 37 4 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1028,(R (zp true [7,26,28] [] 0 0 (by decide)) u8 8),Z1028,Z1028⟩,⟨Z1853,(zp true [38,47,55] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨(R u124 Z2672 124),(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u80 80),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [7] [16,32] 1 0 (by decide)) u8 8),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1219,(zp true [11,28,31] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨Z2092,(zp false [27,54] [46] 0 1 (by decide)),Z2092,Z2092⟩,⟨(R Z2866 u64 64),(zp false [17,20,51] [] 0 0 (by decide)),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [14,28] [32] 0 1 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1430,(zp true [14,35,55] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u124 Z3104 124),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R Z748 u16 16),(zp true [35,41] [32] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1610,(zp true [28,31,38] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk49.1.1.2.1.2.2,(zp false [5,39,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3408,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3408,Z3408⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 44 4 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u22 Z1096 22),(R (zp true [7,28,62] [] 0 0 (by decide)) u8 8),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1888,(R (R (zp false [15,23] [40] 1 0 (by decide)) u16 16) u80 80),Z1888,Z1888⟩,⟨bk113.2.1.2.2.2.1,(R (R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R (zp true [7,19] [32] 0 0 (by decide)) u8 8),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R Z1278 u26 26),(zp true [11,35,41] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2884,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z2884,Z2884⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [19,31] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u124 (R u90 Z1454 90) 124),(zp true [19,28,31] [] 0 0 (by decide)),(R u124 (R u90 Z1454 90) 124),(R u124 (R u90 Z1454 90) 124)⟩,⟨bk45.1.2.1.2.1,(zp false [3,30,51] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R (R u62 Z3180 62) u64 64),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨(R u22 Z895 22),(R (zp true [37,62] [32] 0 1 (by decide)) u102 102),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨(R (R Z1649 u16 16) u64 64),(zp true [28,41,47] [] 0 0 (by decide)),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3489,(zp false [30,53,54] [] 0 0 (by decide)),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 51 3 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u22 Z1112 22),(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u102 102),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2006,(zp false [17,23] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨Z2795,(R (R (R (R (zp false [15,29,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80) u94 94),Z2795,Z2795⟩⟩,⟨⟨Z382,(R (zp true [7,38] [32] 0 0 (by decide)) u8 8),Z382,Z382⟩,⟨(R u90 Z1348 90),(zp true [14,19,28] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨bk43.1.2.2.2.1.1,(R (R (zp false [3,15,53] [] 0 0 (by decide)) u16 16) u80 80),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u124 (R u90 Z2988 90) 124),(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨Z605,(zp true [26,41] [32] 0 1 (by decide)),Z605,Z605⟩,⟨(R Z1513 u94 94),(R (zp true [19,37,41] [] 0 0 (by decide)) u102 102),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2328 109),(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3260,(zp false [23,33,51] [] 0 0 (by decide)),Z3260,Z3260⟩⟩,⟨⟨Z986,(R (zp true [7,11,19] [] 0 0 (by decide)) u8 8),Z986,Z986⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [31,37,62] [] 0 0 (by decide)) u102 102),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 24 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 33 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1008,(R (zp true [7,14,55] [] 0 0 (by decide)) u8 8),Z1008,Z1008⟩,⟨bk43.1.1.2.1.2.2,(zp true [35,41,62] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z2650 u60 60),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z180,(zb 61 2 (by decide)),Z180,Z180⟩,⟨(R u87 Z1191 87),(zp true [11,19,35] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2057,(zp false [20,30] [46] 0 1 (by decide)),Z2057,Z2057⟩,⟨Z2843,(R (R (R (zp false [15,57,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z459,(zp true [11,35] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1394,(zp true [14,28,62] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,20,27] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u124 Z3089 124),(zp false [20,23,30] [] 0 0 (by decide)),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 Z702 78),(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1591,(zp true [26,35,47] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R Z2456 u64 64),(zp false [5,23,39] [] 0 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3325,(zp false [27,30,53] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 38 3 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1032,(R (zp true [7,26,38] [] 0 0 (by decide)) u8 8),Z1032,Z1032⟩,⟨Z1862,(R (R (zp false [3,15] [46] 0 1 (by decide)) u16 16) u80 80),Z1862,Z1862⟩,⟨Z2681,(R (R (zp false [15,20,57] [] 0 0 (by decide)) u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [28] [16,32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u87 Z1234 87),(zp true [11,28,47] [] 0 0 (by decide)),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R Z2096 u102 102),(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2870,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [14,35] [32] 0 1 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1440 90),(zp true [14,38,55] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨(R u62 bk45.2.2.2.1.2.1 62),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u62 bk45.2.2.2.1.2.1 62),(R u62 bk45.2.2.2.1.2.1 62)⟩⟩,⟨⟨(R Z774 u80 80),(zp true [35,55] [32] 0 1 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1614,(zp true [28,31,62] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [6,15,17] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3417,(R (R (zp false [29,33,63] [] 0 0 (by decide)) u64 64) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 47 2 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u22 Z1100 22),(R (zp true [7,31,41] [] 0 0 (by decide)) u8 8),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨bk109.1.1.2.2.2.1,(R (R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u80 80) u94 94),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u62 (R u22 Z2749 22) 62),(R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩⟩,⟨⟨Z331,(R (zp true [7,26] [32] 0 0 (by decide)) u8 8),Z331,Z331⟩,⟨(R u90 Z1284 90),(R (zp true [11,37,38] [] 0 0 (by decide)) u102 102),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2175,(zp false [3,5,53] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2889,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z2889,Z2889⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [19,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u124 Z1459 124),(zp true [19,28,47] [] 0 0 (by decide)),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3211,(zp false [23,27,54] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R u90 Z929 90),(zp true [38,62] [32] 0 1 (by decide)),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1658,(zp true [28,47,62] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [6,23,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3498,(zp false [39,51,53] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,(m.conC 3 (by decide)),Z139,Z139⟩,⟨(R u87 Z1175 87),(R (zp true [7,38,47] [] 0 0 (by decide)) u8 8),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2017,(zp false [17,30] [46] 0 1 (by decide)),Z2017,Z2017⟩,⟨(R Z2810 u23 23),(R (R (zp false [15,30,57] [] 0 0 (by decide)) u16 16) u80 80),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z392,(R (zp true [7,47] [32] 0 0 (by decide)) u8 8),Z392,Z392⟩,⟨(R (R u90 Z1355 90) u94 94),(zp true [14,19,62] [] 0 0 (by decide)),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨bk43.2.1.1.1.2.1,(zp false [3,17,23] [] 0 0 (by decide)),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨Z615,(zp true [26,55] [32] 0 1 (by decide)),Z615,Z615⟩,⟨(R Z1517 u94 94),(zp true [19,47,55] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(zp false [5,17,27] [] 0 0 (by decide)),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,⟨(R u124 Z3295 124),(zp false [23,39,54] [] 0 0 (by decide)),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z992,(R (zp true [7,11,35] [] 0 0 (by decide)) u8 8),Z992,Z992⟩,⟨Z1731,(zp true [31,38,62] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 26 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 33 5 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1018,(R (zp true [7,19,31] [] 0 0 (by decide)) u8 8),Z1018,Z1018⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [37,38,41] [] 0 0 (by decide)) u102 102),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨(R Z2654 u60 60),(R (R (zp false [15,18,57] [] 0 0 (by decide)) u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z187,(zb 62 0 (by decide)),Z187,Z187⟩,⟨(R u87 Z1197 87),(zp true [11,26,31] [] 0 0 (by decide)),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2066,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),Z2066,Z2066⟩,⟨Z2850,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2850,Z2850⟩⟩,⟨⟨(R Z483 u26 26),(zp true [11,47] [32] 0 1 (by decide)),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1409,(zp true [14,31,41] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨Z2242,(zp false [3,20,51] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R u124 Z3096 124),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),(zp true [31,47] [32] 0 1 (by decide)),(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1602,(R (zp true [26,37,55] [] 0 0 (by decide)) u102 102),Z1602,Z1602⟩,⟨(R (R Z2460 u16 16) u64 64),(R (zp false [5,27,29] [] 0 0 (by decide)) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3351,(R (zp false [27,51,63] [] 0 0 (by decide)) u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 41 2 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1038,(R (zp true [7,26,62] [] 0 0 (by decide)) u8 8),Z1038,Z1038⟩,⟨Z1875,(R (R (zp false [5,15] [46] 0 1 (by decide)) u16 16) u80 80),Z1875,Z1875⟩,⟨bk113.2.2.1.2.1,(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z244,(R (zp true [7,11] [16] 0 0 (by decide)) u8 8),Z244,Z244⟩,⟨Z1244,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),Z1244,Z1244⟩,⟨Z2100,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u94 94),Z2100,Z2100⟩,⟨Z2875,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Z2875,Z2875⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [14,47] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u124 Z1446 124),(zp true [19,26,28] [] 0 0 (by decide)),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [3,27,53] [] 0 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨bk109.2.2.2.2.2.1,(zp false [20,33,51] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [35,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u87 Z1618 87),(zp true [28,35,47] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk113.1.1.1.1.2.1,(R (R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3434,(R (R (zp false [29,39,63] [] 0 0 (by decide)) u64 64) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,(zb 47 5 (by decide)),Z88,Z88⟩,⟨(R u22 Z1104 22),(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u102 102),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1956,(R (R (zp false [15,51] [46] 0 1 (by decide)) u16 16) u80 80),Z1956,Z1956⟩,⟨(R (R Z2782 u86 86) u126 126),(R (R (zp false [15,27,54] [] 0 0 (by decide)) u16 16) u80 80),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z336 87),(R (zp true [7,31] [16] 1 0 (by decide)) u8 8),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1293,(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),Z1293,Z1293⟩,⟨Z2201,(R (R (zp false [3,15,18] [] 0 0 (by decide)) u16 16) u80 80),Z2201,Z2201⟩,⟨Z2942,(zp false [17,33,39] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z579,(zp true [26,28] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1471,(zp true [19,31,41] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk109.2.1.1.2.1,(R (R (zp false [5,15,18] [] 0 0 (by decide)) u16 16) u80 80),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R Z3235 u64 64),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z959 u23 23),(zp true [47,55] [16] 0 0 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1673 u94 94),(zp true [31,35,41] [] 0 0 (by decide)),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨bk49.1.2.2.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3505,(zp false [51,53,54] [] 0 0 (by decide)),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 55 3 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u87 Z1179 87),(R (zp true [7,41,62] [] 0 0 (by decide)) u8 8),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2022,(zp false [17,54] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨(R u87 Z2820 87),(R (R (zp false [15,33,53] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z401 u80 80),(R (zp true [7,55] [32] 0 1 (by decide)) u8 8),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1360,(R (zp true [14,26,37] [] 0 0 (by decide)) u102 102),Z1360,Z1360⟩,⟨(R u43 Z2225 43),(zp false [3,17,33] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨bk45.1.1.2.1.1,(zp true [28,35] [16] 1 0 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨(R u62 (R u22 Z1528 22) 62),(zp true [26,28,47] [] 0 0 (by decide)),(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨bk109.2.2.1.1.1,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3299,(R (zp false [23,51,63] [] 0 0 (by decide)) u64 64),Z3299,Z3299⟩⟩,⟨⟨Z996,(R (zp true [7,11,47] [] 0 0 (by decide)) u8 8),Z996,Z996⟩,⟨Z1754,(zp true [31,47,55] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 27 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 37 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1023,(R (zp true [7,19,41] [] 0 0 (by decide)) u8 8),Z1023,Z1023⟩,⟨Z1837,(R (zp true [37,41,55] [] 0 0 (by decide)) u102 102),Z1837,Z1837⟩,⟨Z2667,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z191,(zb 62 3 (by decide)),Z191,Z191⟩,⟨Z1201,(zp true [11,26,41] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2082,(zp false [23,53] [40] 1 0 (by decide)),Z2082,Z2082⟩,⟨Z2859,(zp false [17,20,23] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨(R u90 Z488 90),(zp true [14,19] [32] 0 1 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1413,(R (zp true [14,35,37] [] 0 0 (by decide)) u102 102),Z1413,Z1413⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,23,27] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u124 Z3100 124),(zp false [20,27,53] [] 0 0 (by decide)),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z724,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),Z724,Z724⟩,⟨(R u87 Z1606 87),(zp true [26,47,55] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2485 u80 80),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3359,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 42 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z1068 u23 23),(R (zp true [7,28,38] [] 0 0 (by decide)) u8 8),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1884,(R (R (zp false [15,17] [46] 0 1 (by decide)) u16 16) u80 80),Z1884,Z1884⟩,⟨bk113.2.2.2.1.1,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (zp true [7,14] [16] 0 0 (by decide)) u8 8),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1253 u86 86),(zp true [11,31,55] [] 0 0 (by decide)),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [51,54] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2880,(zp false [17,27,51] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [19,26] [16] 1 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u90 Z1450 90),(zp true [19,26,38] [] 0 0 (by decide)),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨bk45.1.2.2.1.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R Z3153 u126 126),(zp false [20,51,53] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [37,41] [32] 0 0 (by decide)) u102 102),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1627,(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),Z1627,Z1627⟩,⟨bk113.1.2.1.1.1,(zp false [6,17,20] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3463,(R (R (zp false [29,53,63] [] 0 0 (by decide)) u64 64) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 48 5 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u22 Z1108 22),(R (zp true [7,35,55] [] 0 0 (by decide)) u8 8),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1967,(R (R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64) u80 80),Z1967,Z1967⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u87 Z345 87),(R (zp true [7,35] [32] 0 1 (by decide)) u8 8),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 Z1341 90),(zp true [11,47,55] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2205,(R (R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2205,Z2205⟩,⟨(R (R Z2970 u26 26) u60 60),(zp false [17,39,53] [] 0 0 (by decide)),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [26,35] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1503,(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),Z1503,Z1503⟩,⟨bk109.1.2.1.2.2.1,(R (R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3246,(zp false [23,30,39] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨(R u87 Z969 87),(zp true [47,62] [32] 0 1 (by decide)),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R (R Z1677 u80 80) u94 94),(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [9,15,17] [] 0 0 (by decide)) u16 16) u80 80),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(zb 57 3 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u87 Z1183 87),(zp true [11,14,26] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2047,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z2047,Z2047⟩,⟨(R u87 Z2828 87),(R (R (zp false [15,39,54] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z405 u80 80),(zp true [11,14] [32] 0 1 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1365,(zp true [14,26,55] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk107.2.1.1.1.1,(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk107.2.2.2.1.1,(zp false [18,27,53] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [28,41] [16] 1 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1575,(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),Z1575,Z1575⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [5,18,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨(R u124 Z3309 124),(R (zp false [23,57,63] [] 0 0 (by decide)) u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z1000,(R (zp true [7,14,26] [] 0 0 (by decide)) u8 8),Z1000,Z1000⟩,⟨Z1773,(R (zp true [35,37,41] [] 0 0 (by decide)) u102 102),Z1773,Z1773⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 31 5 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z1005,(R (zp true [7,14,38] [] 0 0 (by decide)) u8 8),Z1005,Z1005⟩,⟨Z1781,(zp true [35,38,62] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨Z2628,(R (R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z177,(zb 61 0 (by decide)),Z177,Z177⟩,⟨(R u87 Z1188 87),(zp true [11,19,26] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2052,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),Z2052,Z2052⟩,⟨Z2834,(R (R (zp false [15,53,57] [] 0 0 (by decide)) u16 16) u80 80),Z2834,Z2834⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [11,31] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1385,(zp true [14,28,41] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u124 Z3083 124),(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [31,35] [16] 1 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1584,(zp true [26,31,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [5,20,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3322,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 38 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1029,(R (zp true [7,26,31] [] 0 0 (by decide)) u8 8),Z1029,Z1029⟩,⟨Z1856,(zp true [41,47,55] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2673,(R (R (zp false [15,20,51] [] 0 0 (by decide)) u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zp true [14] [16,32] 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R (R Z1226 u8 8) u23 23),(zp true [11,28,35] [] 0 0 (by decide)),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2093,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),Z2093,Z2093⟩,⟨Z2867,(zp false [17,20,53] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨(R u78 Z498 78),(zp true [14,31] [32] 0 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R Z1435 u26 26) u60 60),(zp true [14,35,62] [] 0 0 (by decide)),(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [3,23,53] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨Z3105,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R Z749 u16 16),(zp true [35,41] [32] 0 1 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1611,(zp true [28,31,41] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk49.1.1.2.1.1,(R (zp false [5,39,63] [] 0 0 (by decide)) u64 64),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,⟨Z3412,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u22 Z1097 22),(R (zp true [7,31,35] [] 0 0 (by decide)) u8 8),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1889,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u80 80),Z1889,Z1889⟩,⟨Z2731,(R (R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z328,(R (zp true [7,19] [32] 0 1 (by decide)) u8 8),Z328,Z328⟩,⟨(R Z1279 u26 26),(zp true [11,35,47] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2885,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z2885,Z2885⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [19,35] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u124 (R u90 Z1455 90) 124),(zp true [19,28,35] [] 0 0 (by decide)),(R u124 (R u90 Z1455 90) 124),(R u124 (R u90 Z1455 90) 124)⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R (R u62 Z3181 62) u64 64),(zp false [23,27,39] [] 0 0 (by decide)),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨(R Z907 u26 26),(zp true [38,41] [32] 0 1 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R (R Z1650 u16 16) u64 64),(zp true [28,41,55] [] 0 0 (by decide)),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨bk113.1.1.1.1.1,(zp false [6,20,53] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3493,(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 51 4 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u22 Z1113 22),(R (R (zp true [7,37,55] [] 0 0 (by decide)) u8 8) u102 102),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2009,(zp false [17,23] [46] 0 1 (by decide)),Z2009,Z2009⟩,⟨Z2801,(R (R (zp false [15,30,51] [] 0 0 (by decide)) u16 16) u80 80),Z2801,Z2801⟩⟩,⟨⟨Z383,(R (zp true [7,41] [16] 1 0 (by decide)) u8 8),Z383,Z383⟩,⟨(R u90 Z1349 90),(zp true [14,19,31] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨bk43.1.2.2.1.2.1,(R (R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u90 Z2992 90),(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z612 u80 80),(zp true [26,47] [16] 1 0 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1514 u94 94),(zp true [19,38,41] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2329,(zp false [5,17,18] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3261,(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),Z3261,Z3261⟩⟩,⟨⟨Z989,(R (zp true [7,11,26] [] 0 0 (by decide)) u8 8),Z989,Z989⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [31,38,41] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.2.2.2.1,(R (R (R (zp false [9,15,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 33 2 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1009,(R (zp true [7,14,62] [] 0 0 (by decide)) u8 8),Z1009,Z1009⟩,⟨bk43.1.1.2.2.2.2,(zp true [35,47,55] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨Z2651,(R (R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2651,Z2651⟩⟩,⟨⟨Z184,(zb 61 3 (by decide)),Z184,Z184⟩,⟨(R u87 Z1192 87),(zp true [11,19,38] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2060,(zp false [20,39] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨Z2844,(zp false [17,18,20] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨Z463,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),Z463,Z463⟩,⟨Z1395,(zp true [14,31,35] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u124 Z3090 124),(zp false [20,23,51] [] 0 0 (by decide)),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z715 78),(zp true [31,38] [16] 1 0 (by decide)),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1599,(zp true [26,35,62] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨(R Z2457 u16 16),(zp false [5,23,51] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3326,(zp false [27,33,53] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 39 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1033,(R (zp true [7,26,41] [] 0 0 (by decide)) u8 8),Z1033,Z1033⟩,⟨Z1863,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1863,Z1863⟩,⟨bk49.2.2.1.1.2.2,(R (R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [38] [16,32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u87 Z1235 87),(zp true [11,28,55] [] 0 0 (by decide)),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R Z2097 u102 102),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2871,(zp false [17,23,39] [] 0 0 (by decide)),Z2871,Z2871⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u90 Z1441 90),(zp true [14,41,55] [] 0 0 (by decide)),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,27,30] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R u62 bk45.2.2.2.1.1 62),(R (R (zp false [20,29,63] [] 0 0 (by decide)) u64 64) u94 94),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨(R Z775 u80 80),(zp true [35,62] [16] 0 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u87 Z1615 87),(R (zp true [28,35,37] [] 0 0 (by decide)) u102 102),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [6,15,20] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3418,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 47 3 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u22 Z1101 22),(R (zp true [7,31,47] [] 0 0 (by decide)) u8 8),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z1939 u102 102),(R (R (zp false [15,30] [46] 0 1 (by decide)) u16 16) u80 80),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u22 Z2750 22),(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u80 80),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u87 Z332 87),(R (zp true [7,26] [32] 0 1 (by decide)) u8 8),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u90 Z1286 90),(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2176,(zp false [3,6,20] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z2891,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z2891,Z2891⟩⟩,⟨⟨Z559,(zp true [19,47] [32] 0 1 (by decide)),Z559,Z559⟩,⟨Z1466,(zp true [19,28,62] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk109.1.2.2.2.1,(zp false [3,53,54] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3229,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3229,Z3229⟩⟩,⟨⟨(R Z932 u86 86),(zp true [41,47] [32] 0 1 (by decide)),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1660,(zp true [28,55,62] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨bk49.1.2.2.1.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3500,(zp false [39,51,54] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,(zb 54 5 (by decide)),Z141,Z141⟩,⟨(R u87 Z1176 87),(R (zp true [7,38,55] [] 0 0 (by decide)) u8 8),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2018,(zp false [17,51] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨Z2815,(R (R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2815,Z2815⟩⟩,⟨⟨Z395,(R (zp true [7,47] [32] 0 1 (by decide)) u8 8),Z395,Z395⟩,⟨(R (R u90 Z1356 90) u94 94),(zp true [14,26,28] [] 0 0 (by decide)),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,17,27] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk43.2.2.2.2.2.2,(zp false [18,23,27] [] 0 0 (by decide)),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨(R Z616 u80 80),(zp true [26,62] [32] 0 1 (by decide)),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1518,(zp true [19,47,62] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨bk45.2.1.2.2.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u124 Z3296 124),(R (zp false [23,39,63] [] 0 0 (by decide)) u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z993,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u102 102),Z993,Z993⟩,⟨Z1742,(zp true [31,41,47] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [15,17,18] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 35 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1019,(R (zp true [7,19,35] [] 0 0 (by decide)) u8 8),Z1019,Z1019⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u124 Z2659 124),(R (R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z188,(m.conC 6 (by decide)),Z188,Z188⟩,⟨(R u87 Z1198 87),(zp true [11,26,35] [] 0 0 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z2072 u8 8),(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2852,(zp false [17,18,51] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [11,55] [16] 1 0 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1410,(zp true [14,31,47] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,20,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u124 Z3097 124),(zp false [20,27,33] [] 0 0 (by decide)),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u94 94),(zp true [31,55] [16] 1 0 (by decide)),(R (R (R u78 Z721 78) u80 80) u94 94),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨(R u87 Z1603 87),(zp true [26,38,41] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨Z2482,(zp false [5,27,51] [] 0 0 (by decide)),Z2482,Z2482⟩,⟨Z3352,(zp false [27,53,54] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 41 3 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1040,(R (zp true [7,28,31] [] 0 0 (by decide)) u8 8),Z1040,Z1040⟩,⟨Z1878,(zp false [6,20] [46] 0 1 (by decide)),Z1878,Z1878⟩,⟨bk113.2.2.1.1.2.2,(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z247,(R (zp true [7,11] [16] 1 0 (by decide)) u8 8),Z247,Z247⟩,⟨Z1245,(zp true [11,31,38] [] 0 0 (by decide)),Z1245,Z1245⟩,⟨(R Z2101 u102 102),(R (R (zp false [29,63] [46] 0 1 (by decide)) u64 64) u94 94),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2877,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z2877,Z2877⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [14,55] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1447,(zp true [19,26,31] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk45.1.2.2.2.1,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk109.2.2.2.2.1,(zp false [20,39,51] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1621,(zp true [28,35,55] [] 0 0 (by decide)),Z1621,Z1621⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [6,15,53] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3439,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 48 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u22 Z1105 22),(R (zp true [7,35,38] [] 0 0 (by decide)) u8 8),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1964,(R (R (zp false [15,53] [40] 1 0 (by decide)) u16 16) u80 80),Z1964,Z1964⟩,⟨(R (R Z2783 u86 86) u102 102),(R (R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R u87 Z340 87),(R (zp true [7,31] [32] 0 0 (by decide)) u8 8),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1306,(zp true [11,38,55] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2202,(R (R (zp false [3,15,20] [] 0 0 (by decide)) u16 16) u80 80),Z2202,Z2202⟩,⟨Z2946,(zp false [17,33,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R Z586 u16 16),(zp true [26,31] [16] 1 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1477,(zp true [19,31,47] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u80 80),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R Z3236 u64 64),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z960,(zp true [47,55] [16] 1 0 (by decide)),Z960,Z960⟩,⟨(R (R Z1674 u80 80) u94 94),(zp true [31,35,47] [] 0 0 (by decide)),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [6,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3506,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(m.conC 9 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u87 Z1180 87),(R (zp true [7,47,55] [] 0 0 (by decide)) u8 8),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2043,(zp false [17,57] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨Z2821,(R (R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2821,Z2821⟩⟩,⟨⟨Z402,(R (zp true [7,62] [16] 1 0 (by decide)) u8 8),Z402,Z402⟩,⟨Z1361,(zp true [14,26,38] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [28,35] [32] 0 1 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨(R u62 (R u22 Z1534 22) 62),(zp true [26,28,55] [] 0 0 (by decide)),(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [5,18,20] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3300,(zp false [23,53,54] [] 0 0 (by decide)),Z3300,Z3300⟩⟩,⟨⟨Z997,(R (zp true [7,11,55] [] 0 0 (by decide)) u8 8),Z997,Z997⟩,⟨Z1755,(zp true [31,47,62] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.2.1.1.2.2.2,(R (R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 28 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 37 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1024,(R (zp true [7,19,47] [] 0 0 (by decide)) u8 8),Z1024,Z1024⟩,⟨Z1841,(R (zp true [37,41,62] [] 0 0 (by decide)) u102 102),Z1841,Z1841⟩,⟨(R u124 Z2668 124),(R (R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z192,(zb 62 4 (by decide)),Z192,Z192⟩,⟨(R u22 Z1212 22),(zp true [11,26,47] [] 0 0 (by decide)),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2083,(zp false [23,53] [46] 0 1 (by decide)),Z2083,Z2083⟩,⟨(R Z2861 u64 64),(zp false [17,20,27] [] 0 0 (by decide)),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [14,26] [16] 1 0 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1418,(zp true [14,35,38] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u124 Z3101 124),(zp false [20,27,54] [] 0 0 (by decide)),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z738,(zp true [35,38] [16] 1 0 (by decide)),Z738,Z738⟩,⟨(R u87 Z1607 87),(zp true [26,47,62] [] 0 0 (by decide)),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R Z2486 u80 80),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3385,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3385,Z3385⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 42 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u87 Z1082 87),(R (zp true [7,28,41] [] 0 0 (by decide)) u8 8),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1885,(R (R (zp false [15,18] [46] 0 1 (by decide)) u16 16) u80 80),Z1885,Z1885⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z300,(R (zp true [7,14] [16] 1 0 (by decide)) u8 8),Z300,Z300⟩,⟨Z1254,(zp true [11,31,62] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2881,(zp false [17,27,53] [] 0 0 (by decide)),Z2881,Z2881⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [19,26] [32] 0 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u90 Z1451 90),(zp true [19,26,41] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨(R u62 Z3163 62),(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),(R u62 Z3163 62),(R u62 Z3163 62)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1630,(R (zp true [28,37,55] [] 0 0 (by decide)) u102 102),Z1630,Z1630⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3465,(R (R (zp false [29,54,63] [] 0 0 (by decide)) u64 64) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 51 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u22 Z1109 22),(R (zp true [7,35,62] [] 0 0 (by decide)) u8 8),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1968,(zp false [17,18] [46] 0 1 (by decide)),Z1968,Z1968⟩,⟨Z2787,(R (R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z346 87),(R (R (zp true [7,37] [32] 0 0 (by decide)) u8 8) u102 102),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1342 90),(zp true [11,47,62] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2206,(R (R (zp false [3,15,33] [] 0 0 (by decide)) u16 16) u80 80),Z2206,Z2206⟩,⟨(R u124 (R u90 Z2976 90) 124),(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1505,(zp true [19,35,38] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u80 80),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3252,(zp false [23,30,53] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨Z970,(zp true [55,62] [32] 0 0 (by decide)),Z970,Z970⟩,⟨Z1678,(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),Z1678,Z1678⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [9,15,20] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(zb 20 5 (by decide))⟩⟩,⟨⟨⟨Z172,(m.conC 2 (by decide)),Z172,Z172⟩,⟨(R u87 Z1184 87),(zp true [11,14,28] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2048,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z2048,Z2048⟩,⟨(R u87 Z2829 87),(R (R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zp true [11,19] [32] 0 1 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1367,(zp true [14,26,62] [] 0 0 (by decide)),Z1367,Z1367⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,18,20] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [28,47] [16] 1 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1576,(zp true [26,31,38] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [5,20,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R Z3314 u126 126),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z1001,(R (zp true [7,14,28] [] 0 0 (by decide)) u8 8),Z1001,Z1001⟩,⟨Z1777,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),Z1777,Z1777⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.1.2,(m.conC 11 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z1006,(R (zp true [7,14,41] [] 0 0 (by decide)) u8 8),Z1006,Z1006⟩,⟨(R Z1782 u102 102),(zp true [35,41,47] [] 0 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2647,(R (R (zp false [15,18,20] [] 0 0 (by decide)) u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z178,(zb 61 1 (by decide)),Z178,Z178⟩,⟨(R u87 Z1189 87),(zp true [11,19,28] [] 0 0 (by decide)),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2054,(zp false [20,23] [46] 0 1 (by decide)),Z2054,Z2054⟩,⟨Z2840,(R (R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64) u80 80),Z2840,Z2840⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [11,31] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1388,(zp true [14,28,47] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,18,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u124 Z3085 124),(zp false [20,23,27] [] 0 0 (by decide)),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [31,35] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1585,(R (zp true [26,35,37] [] 0 0 (by decide)) u102 102),Z1585,Z1585⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3323,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 38 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1030,(R (zp true [7,26,35] [] 0 0 (by decide)) u8 8),Z1030,Z1030⟩,⟨Z1858,(zp true [41,55,62] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R u124 Z2674 124),(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u80 80),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [19] [16,32] 0 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u87 Z1232 87),(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2094,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z2094,Z2094⟩,⟨Z2868,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u90 Z499 90),(zp true [14,35] [16] 0 0 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R (R Z1437 u26 26) u60 60),(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨bk107.2.1.2.1.1,(zp false [3,23,57] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u62 bk45.2.2.2.2.1.1 62),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u62 bk45.2.2.2.2.1.1 62),(R u62 bk45.2.2.2.2.1.1 62)⟩⟩,⟨⟨(R Z772 u80 80),(zp true [35,47] [16] 1 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u87 Z1612 87),(zp true [28,31,47] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨bk49.1.1.2.2.2.1,(zp false [5,51,53] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,⟨Z3413,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 47 0 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u22 Z1098 22),(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u102 102),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1890,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u80 80),Z1890,Z1890⟩,⟨Z2734,(R (R (zp false [15,24,30] [] 0 0 (by decide)) u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u87 Z329 87),(R (zp true [7,26] [16] 0 0 (by decide)) u8 8),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u90 Z1281 90),(zp true [11,35,55] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2155,(zp false [3,5,17] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z2886,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2886,Z2886⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [19,37] [32] 0 1 (by decide)) u102 102),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u124 Z1457 124),(R (zp true [19,28,37] [] 0 0 (by decide)) u102 102),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2312 45),(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u62 Z3182 62) u64 64),(zp false [23,27,51] [] 0 0 (by decide)),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R u90 Z923 90),(zp true [38,47] [32] 0 1 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R (R Z1651 u16 16) u64 64),(zp true [28,41,62] [] 0 0 (by decide)),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R (zp false [6,20,63] [] 0 0 (by decide)) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3495,(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 51 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u22 Z1114 22),(R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u102 102),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2012,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z2012,Z2012⟩,⟨Z2804,(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u80 80),Z2804,Z2804⟩⟩,⟨⟨Z386,(R (zp true [7,41] [32] 0 1 (by decide)) u8 8),Z386,Z386⟩,⟨(R u90 Z1353 90),(zp true [14,19,35] [] 0 0 (by decide)),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨bk43.1.2.2.1.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z2999,(zp false [18,20,51] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R Z613 u80 80),(zp true [26,47] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1515 u94 94),(zp true [19,38,47] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk45.2.2.1.1.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3262,(zp false [23,39,51] [] 0 0 (by decide)),Z3262,Z3262⟩⟩,⟨⟨Z990,(R (zp true [7,11,28] [] 0 0 (by decide)) u8 8),Z990,Z990⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [31,38,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 33 3 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1016,(R (zp true [7,19,26] [] 0 0 (by decide)) u8 8),Z1016,Z1016⟩,⟨bk107.1.1.2.1.2.2,(zp true [35,47,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R Z2652 u60 60),(R (R (zp false [15,18,51] [] 0 0 (by decide)) u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z185,(zb 61 4 (by decide)),Z185,Z185⟩,⟨(R u87 Z1193 87),(zp true [11,19,62] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2061,(zp false [20,53] [40] 1 0 (by decide)),Z2061,Z2061⟩,⟨Z2846,(zp false [17,18,23] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨Z474,(zp true [11,38] [32] 0 1 (by decide)),Z474,Z474⟩,⟨Z1407,(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),Z1407,Z1407⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,20,33] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u124 Z3091 124),(zp false [20,23,53] [] 0 0 (by decide)),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R (R u78 Z718 78) u80 80) u94 94),(zp true [31,38] [32] 0 1 (by decide)),(R (R (R u78 Z718 78) u80 80) u94 94),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨(R u87 Z1600 87),(R (zp true [26,37,38] [] 0 0 (by decide)) u102 102),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R (R Z2458 u16 16) u64 64),(zp false [5,23,53] [] 0 0 (by decide)),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3328,(zp false [27,39,53] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 41 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1036,(R (zp true [7,26,47] [] 0 0 (by decide)) u8 8),Z1036,Z1036⟩,⟨Z1867,(zp false [3,54] [46] 0 1 (by decide)),Z1867,Z1867⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [47] [16,32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u87 Z1236 87),(zp true [11,28,62] [] 0 0 (by decide)),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R Z2098 u102 102),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2873,(zp false [17,23,51] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [14,38] [32] 0 1 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1442 90),(zp true [14,47,55] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [3,27,33] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨bk45.2.2.2.2.1.2,(zp false [20,30,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z776,(zp true [35,62] [16] 1 0 (by decide)),Z776,Z776⟩,⟨(R u87 Z1616 87),(zp true [28,35,38] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3432,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 47 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u22 Z1102 22),(R (zp true [7,31,55] [] 0 0 (by decide)) u8 8),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1949,(R (R (zp false [15,33] [46] 0 1 (by decide)) u16 16) u80 80),Z1949,Z1949⟩,⟨(R u62 (R u22 Z2754 22) 62),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u80 80),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨(R u87 Z334 87),(R (zp true [7,28] [32] 0 0 (by decide)) u8 8),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u90 Z1287 90),(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2177,(zp false [3,9,23] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨bk49.2.2.2.1.1,(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z565,(zp true [19,55] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1467,(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),Z1467,Z1467⟩,⟨bk109.2.1.1.1.1,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R Z3232 u64 64),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z957 u23 23),(zp true [41,55] [32] 0 1 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1669,(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),Z1669,Z1669⟩,⟨bk49.1.2.1.2.2.1,(zp false [6,27,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3501,(zp false [39,53,54] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z156,(zb 55 0 (by decide)),Z156,Z156⟩,⟨(R u87 Z1177 87),(R (zp true [7,41,47] [] 0 0 (by decide)) u8 8),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2020,(zp false [17,53] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨(R u87 Z2817 87),(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z398,(R (zp true [7,55] [16] 1 0 (by decide)) u8 8),Z398,Z398⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [14,26,31] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z617 u80 80),(zp true [28,31] [16] 1 0 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u22 Z1521 22),(zp true [26,28,31] [] 0 0 (by decide)),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(zp false [5,17,51] [] 0 0 (by decide)),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,⟨(R u124 Z3297 124),(zp false [23,51,53] [] 0 0 (by decide)),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z994,(R (zp true [7,11,38] [] 0 0 (by decide)) u8 8),Z994,Z994⟩,⟨Z1743,(zp true [31,41,55] [] 0 0 (by decide)),Z1743,Z1743⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [15,17,20] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 27 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 35 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1020,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u102 102),Z1020,Z1020⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [37,38,55] [] 0 0 (by decide)) u102 102),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u124 Z2663 124),(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z189,(zb 62 1 (by decide)),Z189,Z189⟩,⟨(R u87 Z1199 87),(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2080,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z2080,Z2080⟩,⟨Z2853,(zp false [17,18,53] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [11,55] [32] 0 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1411,(zp true [14,31,55] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,20,54] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u124 Z3098 124),(zp false [20,27,39] [] 0 0 (by decide)),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(zp true [31,55] [32] 0 1 (by decide)),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1604,(zp true [26,38,47] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R Z2483 u80 80),(zp false [5,27,53] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3355,(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 41 4 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1041,(R (zp true [7,28,35] [] 0 0 (by decide)) u8 8),Z1041,Z1041⟩,⟨Z1881,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1881,Z1881⟩,⟨bk113.2.2.1.1.2.1,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u78 Z275 78),(R (zp true [7,11] [32] 0 0 (by decide)) u8 8),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1246,(zp true [11,31,41] [] 0 0 (by decide)),Z1246,Z1246⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [30,53] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2878,(zp false [17,27,30] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨bk43.1.1.2.1.1,(zp true [14,62] [32] 0 1 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R u124 Z1448 124),(zp true [19,26,35] [] 0 0 (by decide)),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨bk45.2.1.1.1.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [20,39,53] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [37,41] [16] 0 0 (by decide)) u102 102),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1625,(zp true [28,35,62] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [6,15,54] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3460,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 48 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u22 Z1106 22),(R (zp true [7,35,41] [] 0 0 (by decide)) u8 8),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1965,(R (R (zp false [15,53] [46] 0 1 (by decide)) u16 16) u80 80),Z1965,Z1965⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u80 80) u94 94),(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u87 Z342 87),(R (zp true [7,31] [32] 0 1 (by decide)) u8 8),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u90 Z1335 90),(zp true [11,41,47] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2203,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u80 80),Z2203,Z2203⟩,⟨(R u62 Z2952 62),(R (zp false [17,33,63] [] 0 0 (by decide)) u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [26,31] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1489,(zp true [19,31,55] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk109.2.1.1.1.2,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u80 80),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3237,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u87 Z967 87),(zp true [47,55] [32] 0 0 (by decide)),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R Z1675 u80 80) u94 94),(zp true [31,35,55] [] 0 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk49.1.2.2.1.2.1,(zp false [6,30,54] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨Z165,(zb 55 4 (by decide)),Z165,Z165⟩,⟨(R u87 Z1181 87),(R (zp true [7,47,62] [] 0 0 (by decide)) u8 8),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2044,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z2044,Z2044⟩,⟨(R u87 Z2822 87),(R (R (zp false [15,39,51] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z403 u80 80),(R (zp true [7,62] [32] 0 0 (by decide)) u8 8),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1362,(zp true [14,26,41] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,17,53] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [18,27,30] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1572,(zp true [26,28,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u124 Z3307 124),(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z998,(R (zp true [7,11,62] [] 0 0 (by decide)) u8 8),Z998,Z998⟩,⟨Z1756,(zp true [31,55,62] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 28 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 37 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1026,(R (zp true [7,19,55] [] 0 0 (by decide)) u8 8),Z1026,Z1026⟩,⟨Z1849,(R (zp true [37,47,55] [] 0 0 (by decide)) u102 102),Z1849,Z1849⟩,⟨(R u124 Z2669 124),(R (R (zp false [15,20,30] [] 0 0 (by decide)) u16 16) u80 80),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z193,(zb 62 5 (by decide)),Z193,Z193⟩,⟨(R u22 Z1214 22),(zp true [11,26,55] [] 0 0 (by decide)),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2084,(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),Z2084,Z2084⟩,⟨(R Z2862 u64 64),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u78 Z492 78),(zp true [14,26] [32] 0 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1419,(zp true [14,35,41] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,23,33] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u124 Z3102 124),(zp false [20,27,57] [] 0 0 (by decide)),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z746 u16 16),(zp true [35,38] [32] 0 1 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1608,(zp true [28,31,35] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3388,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 44 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u87 Z1083 87),(R (zp true [7,28,47] [] 0 0 (by decide)) u8 8),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1886,(R (R (zp false [15,20] [40] 1 0 (by decide)) u16 16) u80 80),Z1886,Z1886⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z315,(R (zp true [7,14] [32] 0 0 (by decide)) u8 8),Z315,Z315⟩,⟨(R Z1275 u26 26),(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [53,63] [40] 0 0 (by decide)) u64 64),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2882,(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),Z2882,Z2882⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [19,28] [16] 1 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u124 (R u90 Z1452 90) 124),(zp true [19,26,47] [] 0 0 (by decide)),(R u124 (R u90 Z1452 90) 124),(R u124 (R u90 Z1452 90) 124)⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨(R u62 Z3176 62),(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1636,(zp true [28,38,47] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨bk113.1.1.2.2.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3467,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 51 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u22 Z1110 22),(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u102 102),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1969,(zp false [17,20] [40] 1 0 (by decide)),Z1969,Z1969⟩,⟨Z2790,(R (R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u80 80) u94 94),Z2790,Z2790⟩⟩,⟨⟨Z348,(R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u102 102),Z348,Z348⟩,⟨(R u90 Z1343 90),(zp true [11,55,62] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨bk43.1.2.2.2.1.2,(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u80 80),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u124 Z2986 124),(zp false [17,51,53] [] 0 0 (by decide)),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z593,(zp true [26,38] [32] 0 1 (by decide)),Z593,Z593⟩,⟨Z1506,(zp true [19,35,47] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u80 80),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3255,(R (zp false [23,30,63] [] 0 0 (by decide)) u64 64),Z3255,Z3255⟩⟩,⟨⟨(R u87 Z979 87),(zp true [55,62] [32] 0 1 (by decide)),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 23 0 (by decide))⟩⟩,⟨⟨⟨Z173,(m.conC 8 (by decide)),Z173,Z173⟩,⟨(R u87 Z1185 87),(zp true [11,14,31] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2049,(zp false [18,51] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨(R u87 Z2831 87),(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u80 80),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,26] [16] 1 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1381,(zp true [14,28,31] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [28,47] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1578,(zp true [26,31,41] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [5,20,27] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3317,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z3317,Z3317⟩⟩,⟨⟨Z1002,(R (zp true [7,14,31] [] 0 0 (by decide)) u8 8),Z1002,Z1002⟩,⟨(R Z1778 u102 102),(R (zp true [35,37,55] [] 0 0 (by decide)) u102 102),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 31 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
