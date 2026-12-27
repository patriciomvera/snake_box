import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s40139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 93469494558756) (lf 57349)) (node (lf 105014031999119) (lf 1117015863829921888) (lf 105014031999119) (lf 105014031999119)) (node (lf 117111478853765) (lf 1134993975837982750) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 7674485120582419595272) (lf 16443613413) (lf 16443613413))) (node (node (lf 110510650499205) (lf 3260741) (lf 103366038880306) (lf 110510650499205)) (node (lf 33538124898317) (lf 9664200720) (lf 33538124898317) (lf 33538124898317)) (node (lf 113813078204559) (lf 9298059832039456702516) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091627) (lf 6936714439023520940044) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44531361898505) (lf 3375485) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325524332597) (lf 7822230218754297856024) (lf 64325524332597) (lf 64325524332597)) (node (lf 103367511432038938879508502) (lf 9298086864632337252424) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727597867061) (lf 114358739402766) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 2080579607) (lf 1080953531370700830) (lf 2080579607) (lf 2080579607)) (node (lf 12685041835) (lf 109955995140124) (lf 12685041835) (lf 12685041835)) (node (lf 6510321693) (lf 936826793389326350) (lf 6510321693) (lf 6510321693)) (node (lf 8389615723) (lf 846768000148668454) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 7158066364012550996100) (lf 3424537) (lf 8781496945983028166692) (lf 7158066364012550996100)) (node (lf 319523) (lf 1144050655733727352) (lf 319523) (lf 319523)) (node (lf 13893165191) (lf 9150539910550412492830) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 90169080578056) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3490133) (lf 104466221613116) (lf 11476770955)) (node (lf 11611185293) (lf 138548129792016) (lf 11611185293) (lf 11611185293)) (node (lf 53331750363153) (lf 9150666023434607001652) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584211023) (lf 8707664920497642422284) (lf 7584211023) (lf 7584211023))) (node (node (lf 114909770817677) (lf 734173610343907344) (lf 114909770817677) (lf 114909770817677)) (node (lf 134702322573477) (lf 9298059816646293913624) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777753) (lf 138552693194836) (lf 1777753) (lf 1777753)) (node (lf 139104933028021) (lf 6567779561946705330196) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10330573028832560988168) (lf 1135006073083625524) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1548349) (lf 1144024264971190300) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1004417077119418404) (lf 1843297) (lf 1843297)) (node (lf 68727329366077) (lf 11409817642) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 103365233573926) (lf 11074117765)) (node (lf 99517413499013) (lf 79169132396560) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455614601) (lf 9371756731943835041836) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789388489) (lf 8707745983091911983112) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9887652997286160605188) (lf 3162467) (lf 7674728344649111994430) (lf 9887652997286160605188)) (node (lf 7449600039) (lf 810731499300290584) (lf 7449600039) (lf 7449600039)) (node (lf 1080978823360086160) (lf 16107044928) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1144046262788374734) (lf 8707800028486463782924) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 1220629) (lf 1135014318682636312) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 9298239960631389061144) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16711950553) (lf 9298276019115222040654) (lf 16711950553) (lf 16711950553)) (node (lf 8523817079) (lf 7674674278363839266836) (lf 8523817079) (lf 8523817079))) (node (node (lf 7969822190145161576584) (lf 131952334995520) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 139100905971885) (lf 1144030862041055260) (lf 139100905971885) (lf 139100905971885)) (node (lf 942183) (lf 950362887816708152) (lf 942183) (lf 942183)) (node (lf 1139548161054572732) (lf 12349341752) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11208417415) (lf 3506487) (lf 107763548586026) (lf 11208417415)) (node (lf 15637717129) (lf 9297870661063897497616) (lf 15637717129) (lf 15637717129)) (node (lf 13893197963) (lf 9371954890327439704108) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 6936642381429482881036) (lf 16846266603) (lf 16846266603))) (node (node (lf 5301854223) (lf 3506545) (lf 134155988795496) (lf 5301854223)) (node (lf 12148170899) (lf 7822131139562495524888) (lf 12148170899) (lf 12148170899)) (node (lf 134705007206597) (lf 1117015860944044096) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175194321) (lf 10738581518) (lf 16175194321) (lf 16175194321))) (node (node (lf 83418980840616371656237060) (lf 123158389325852) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8120705081) (lf 810742494416699420) (lf 8120705081) (lf 8120705081)) (node (lf 1810643) (lf 950360685572194312) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164280) (lf 134150351650836) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10478164998020038606868) (lf 14228414548) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1441187619047702584) (lf 7379508364282998194206) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 936853181668393022) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1148553160883421374) (lf 13959954512) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 1204357) (lf 3375377) (lf 8707664933691781955620) (lf 1204357)) (node (lf 8191210140627843072142) (lf 1135030259721961539) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 954873085387358340) (lf 9298059819944828796958) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443547813) (lf 765699906710355976) (lf 16443547813) (lf 16443547813))) (node (node (lf 10268844169) (lf 3424585) (lf 134152364916786) (lf 10268844169)) (node (lf 59927477723173) (lf 1080943082922835984) (lf 59927477723173) (lf 59927477723173)) (node (lf 8191291231262545068174) (lf 131953475846196) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091565) (lf 8707601870102859120652) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1225023080250851336) (lf 3473789) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 33538661720085) (lf 9297969744653746339864) (lf 33538661720085) (lf 33538661720085)) (node (lf 2023641) (lf 9150666034429723279432) (lf 2023641) (lf 2023641)) (node (lf 68727329169461) (lf 738678309751390228) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 253975) (lf 1144021518340046878) (lf 253975) (lf 253975)) (node (lf 12819259563) (lf 123151745286172) (lf 12819259563) (lf 12819259563)) (node (lf 15101305045) (lf 950357387842568212) (lf 15101305045) (lf 15101305045)) (node (lf 16980599027) (lf 1062940782262845478) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 2483101701) (lf 3375389) (lf 8560172045895129923620) (lf 2483101701)) (node (lf 1368227) (lf 5829855753602429288464) (lf 1368227) (lf 1368227)) (node (lf 40136939708425) (lf 9298167906335885885470) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642343) (lf 8560054936911655288840) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624270987) (lf 3490135) (lf 107764756545596) (lf 13624270987)) (node (lf 15906218125) (lf 9150539902853831098384) (lf 15906218125) (lf 15906218125)) (node (lf 123709085573321) (lf 9372062981116543303732) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449927759) (lf 101164465455116) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940553) (lf 13087408144) (lf 14026940553) (lf 14026940553)) (node (lf 134702859493557) (lf 131951596797976) (lf 134702859493557) (lf 134702859493557)) (node (lf 5973385241) (lf 138553498501216) (lf 5973385241) (lf 5973385241)) (node (lf 139104664461525) (lf 8707601874500905631764) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88520954929289) (lf 109962102112320) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738221912093) (lf 16107044892) (lf 35738221912093) (lf 35738221912093)) (node (lf 1585320401457348688) (lf 14966620196) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 14020088513050138345532) (lf 1044932980823097394) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 6789203553321033809962) (lf 13221798021)) (node (lf 319495) (lf 1008885487810871312) (lf 319495) (lf 319495)) (node (lf 128107668906181) (lf 113261241024556) (lf 128107668906181) (lf 128107668906181)) (node (lf 16712081641) (lf 127552476479496) (lf 16712081641) (lf 16712081641))) (node (node (lf 79174300680324) (lf 3211625) (lf 114362363281476) (lf 79174300680324)) (node (lf 1360147564766511118) (lf 927825091356753944) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 696403) (lf 954876376337989696) (lf 696403) (lf 696403)) (node (lf 62129856946281) (lf 127552744914956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46731190509587) (lf 4295254044) (lf 46731190509587) (lf 46731190509587)) (node (lf 3825524759) (lf 9372080980121890029592) (lf 3825524759) (lf 3825524759)) (node (lf 16711884953) (lf 9371954912317672259668) (lf 16711884953) (lf 16711884953)) (node (lf 974951) (lf 101165002326036) (lf 974951) (lf 974951))) (node (node (lf 1946378259) (lf 138549404860480) (lf 1946378259) (lf 1946378259)) (node (lf 4362592287) (lf 1144037459110920220) (lf 4362592287) (lf 4362592287)) (node (lf 1990885) (lf 1062965522885083192) (lf 1990885) (lf 1990885)) (node (lf 2089087) (lf 1062952876890751036) (lf 2089087) (lf 2089087)))) (node (node (node (lf 9739988966106397196292) (lf 3277117) (lf 8707908131370195288106) (lf 9739988966106397196292)) (node (lf 1044936279761125512) (lf 8855211853688846254096) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 61028331806735) (lf 900818886352961588) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943819) (lf 765699906978791436) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124972175) (lf 3277173) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538930286643) (lf 9297870665461944008728) (lf 33538930286643) (lf 33538930286643)) (node (lf 9003002018649834406084) (lf 1135039055815114816) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175145169) (lf 6936741461720796839950) (lf 16175145169) (lf 16175145169))) (node (node (lf 99516071190661) (lf 139651063988252) (lf 99516071190661) (lf 99516071190661)) (node (lf 66524279119897) (lf 954857684640038940) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827019) (lf 950349690724188172) (lf 1827019) (lf 1827019)) (node (lf 136905775554793) (lf 828752502127525924) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10551960965571011592206) (lf 16107724912) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 175926223028280) (lf 8264952079822667284510) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047258181) (lf 15839420524) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 15570567272) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204359) (lf 3490065) (lf 7674674287159932289060) (lf 1204359)) (node (lf 123705863954577) (lf 1135039058432458864) (lf 123705863954577) (lf 123705863954577)) (node (lf 1630279) (lf 131951999451166) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 936836692550746120) (lf 7449927751) (lf 7449927751))) (node (node (lf 7379382255801213173892) (lf 3440975) (lf 103366441533496) (lf 7379382255801213173892)) (node (lf 12684992683) (lf 109960827043856) (lf 12684992683) (lf 12684992683)) (node (lf 1712209) (lf 8265069185507607035956) (lf 1712209) (lf 1712209)) (node (lf 1080994218402152620) (lf 6567806579146423091212) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 114908697059469) (lf 3383707) (lf 114908697059469) (lf 114908697059469)) (node (lf 93091568025198314593337364) (lf 927825091357048856) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728663) (lf 123159127523406) (lf 1728663) (lf 1728663)) (node (lf 139104933028083) (lf 828750302298963988) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10671546515) (lf 107214463828020) (lf 10671546515) (lf 10671546515)) (node (lf 12013887643) (lf 139646432968732) (lf 12013887643) (lf 12013887643)) (node (lf 794719) (lf 14161182740) (lf 794719) (lf 794719)) (node (lf 17114816747) (lf 801734202898137130) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 127554355527716) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 83572547584016) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259970569) (lf 9372026940224896368670) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004680) (lf 7231970428395444469768) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1155085) (lf 3318163) (lf 114361826410556) (lf 1155085)) (node (lf 8707709974640019669132) (lf 9150666003643397701648) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573265) (lf 954873077803057216) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203907735783) (lf 8707709956493916209164) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3422724115) (lf 810737553325326360) (lf 3422724115) (lf 3422724115)) (node (lf 103915996881045) (lf 9150512885654113337368) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901705) (lf 139654083887216) (lf 8120901705) (lf 8120901705)) (node (lf 9298276040563618513108) (lf 6789167512429386874900) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 101715094446217) (lf 548928) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723570810925) (lf 954876376337989660) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709622460577) (lf 14966669354) (lf 123709622460577) (lf 123709622460577)) (node (lf 139105067245757) (lf 846777895753318456) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2617319431) (lf 3359023) (lf 7231970447087142141994) (lf 2617319431)) (node (lf 1368229) (lf 1143993478645252112) (lf 1368229) (lf 1368229)) (node (lf 8560262142083443769540) (lf 136350985551916) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 720654015100207116) (lf 7449976939) (lf 7449976939))) (node (node (lf 94567664820356) (lf 3244397) (lf 134153572876356) (lf 94567664820356)) (node (lf 16174653585) (lf 1116976278524887064) (lf 16174653585) (lf 16174653585)) (node (lf 1990867) (lf 1135020364117164096) (lf 1990867) (lf 1990867)) (node (lf 1657386792662171752) (lf 134149814779916) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 46730922074117) (lf 1335324) (lf 46730922074117) (lf 46730922074117)) (node (lf 11437512784544570687510) (lf 10603446300) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 761883) (lf 9372026976508780085344) (lf 761883) (lf 761883)) (node (lf 17114783987) (lf 103364025614356) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671579283) (lf 139648916504640) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956063) (lf 1135043453861691420) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990887) (lf 950367286131720252) (lf 1990887) (lf 1990887)) (node (lf 14093884494345342271550) (lf 936853186835775550) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 9740205143287027277828) (lf 3440961) (lf 130853293113386) (lf 9740205143287027277828)) (node (lf 11611234443) (lf 7379508356586416799760) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929432590) (lf 1008905279020466228) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224444023324234301610) (lf 882793497290637324) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7600770206283894702214) (lf 3408249) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 33538661834789) (lf 7600833261072361553944) (lf 33538661834789) (lf 33538661834789)) (node (lf 9003002017000365523092) (lf 1144052852273938496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662515) (lf 7231970431693979353102) (lf 16443662515) (lf 16443662515))) (node (node (lf 810731505810817156) (lf 107212987432990) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711622837) (lf 1144008871808172060) (lf 16711622837) (lf 16711622837)) (node (lf 1728667) (lf 950367282910494732) (lf 1728667) (lf 1728667)) (node (lf 1121531563521933496) (lf 1044925284241702948) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 86441664369572064459407374) (lf 16913031292) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1614019) (lf 9371756724247253647390) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 16376389748) (lf 7315693605) (lf 7315693605)) (node (lf 3350935) (lf 16375873652) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335435) (lf 3195157) (lf 7231970443788607258660) (lf 1335435)) (node (lf 123156108132496) (lf 1144046257687216240) (lf 123156108132496) (lf 123156108132496)) (node (lf 13893181639) (lf 8265069173412979130398) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 10738532360) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885804043) (lf 3244369) (lf 114361557975096) (lf 2885804043)) (node (lf 95119232770189) (lf 116557896908816) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192783) (lf 8855446060660679245876) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 8560054939110678544396) (lf 1957999) (lf 1957999))) (node (node (lf 114909770817679) (lf 3506559) (lf 114909770817679) (lf 114909770817679)) (node (lf 103915996995749) (lf 1116976278525181976) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023623) (lf 139651802185806) (lf 2023623) (lf 2023623)) (node (lf 139104664576181) (lf 1062937482922655764) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31337759285257) (lf 1080962874132037667) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004373065187482) (lf 1008916274136809500) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1843423) (lf 1826976) (lf 1843423) (lf 1843423)) (node (lf 2072701) (lf 936842191719497770) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000343173) (lf 3440927) (lf 93469628776486) (lf 10000343173)) (node (lf 12148121765) (lf 9297843639466133225488) (lf 12148121765) (lf 12148121765)) (node (lf 99135754527527676485877768) (lf 98967589650476) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835915977) (lf 8781496930589865377800) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 80999653353768227677749252) (lf 3473761) (lf 8781713131959281877052) (lf 80999653353768227677749252)) (node (lf 4228210703) (lf 9372062961325334003728) (lf 4228210703) (lf 4228210703)) (node (lf 132505178546321) (lf 1135017065582231616) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203773452495) (lf 104463000387596) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10403094675) (lf 13087473688) (lf 10403094675) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 9150593950447406153752) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564368585) (lf 8265096221399022469198) (lf 14564368585) (lf 14564368585)) (node (lf 9298262528114529304756) (lf 8707664924895688933396) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 6789122479188201341064) (lf 116561319460928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11658900734476825231388) (lf 1144027563506122780) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1013431976714698912) (lf 1044951123972915250) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 139104664395965) (lf 1044936279357980728) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13355786375) (lf 3326259) (lf 8781496949281563050026) (lf 13355786375)) (node (lf 1908903) (lf 86871082516496) (lf 1908903) (lf 1908903)) (node (lf 8560262142083443769480) (lf 9150512896649229615148) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8255299691) (lf 8781289767206029213708) (lf 8255299691) (lf 8255299691))) (node (node (lf 2080514063) (lf 3375473) (lf 130855843250256) (lf 2080514063)) (node (lf 3557187603) (lf 6641539518842936737816) (lf 3557187603) (lf 3557187603)) (node (lf 102762974726248130400632900) (lf 1117009263874179136) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107241) (lf 747685508603494414) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 83417800140907063963435012) (lf 116561319460892) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362543157) (lf 1080950779503951900) (lf 4362543157) (lf 4362543157)) (node (lf 1007691) (lf 9298276037806919712880) (lf 1007691) (lf 1007691)) (node (lf 66528440393785) (lf 114359142055956) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1269899) (lf 954873085252239432) (lf 1269899) (lf 1269899)) (node (lf 8523341855) (lf 8264916051025648255006) (lf 8523341855) (lf 8523341855)) (node (lf 1925315) (lf 12617146428) (lf 1925315) (lf 1925315)) (node (lf 140204310388927) (lf 1098986071956291652) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 110511187370119) (lf 3547567) (lf 8707691962986127622194) (lf 110511187370119)) (node (lf 1417261) (lf 9150395787665754980368) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 1144013269854847028) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930605) (lf 10738565132) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 927828394254614662) (lf 3506553) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64324987412517) (lf 9371720692151699734552) (lf 64324987412517) (lf 64324987412517)) (node (lf 778263) (lf 131954818023496) (lf 778263) (lf 778263)) (node (lf 2007157) (lf 104463134605326) (lf 2007157) (lf 2007157))) (node (node (lf 954862087049461892) (lf 927831144039825438) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819341491) (lf 1008905279020367900) (lf 12819341491) (lf 12819341491)) (node (lf 9224371956932425629850) (lf 1071972719187050508) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121530463204868280) (lf 11007164452) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 88521357582479) (lf 1008922877850550356) (lf 88521357582479) (lf 88521357582479)) (node (lf 11953940559313576148996) (lf 954849988058808350) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906709733) (lf 7674476113383164837896) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 6936741473815424745508) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 6789203550022498926628) (lf 77978150488493595035746308)) (node (lf 8191075032088930599054) (lf 1117015865977405536) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125907571875973) (lf 1144001175226941470) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676933) (lf 81372987424776) (lf 15906676933) (lf 15906676933))) (node (node (lf 10268778629) (lf 3293509) (lf 104465550524466) (lf 10268778629)) (node (lf 59927477723179) (lf 927820693310537744) (lf 59927477723179) (lf 59927477723179)) (node (lf 131405532717199) (lf 9371846808334429126708) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127639725) (lf 7231862344203410636812) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361882121) (lf 3391869) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638464533) (lf 8264952076524132401176) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777875) (lf 8855392028460266979400) (lf 1777875) (lf 1777875)) (node (lf 66528306045013) (lf 129751902421006) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1677910023) (lf 1080971123556745246) (lf 1677910023) (lf 1677910023)) (node (lf 12685041819) (lf 524316) (lf 12685041819) (lf 12685041819)) (node (lf 8389369941) (lf 14161133582) (lf 8389369941) (lf 8389369941)) (node (lf 8523833459) (lf 882796797167697958) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 1089541) (lf 3473689) (lf 9002857874867945439268) (lf 1089541)) (node (lf 352291) (lf 1144052854756982908) (lf 352291) (lf 352291)) (node (lf 15503777927) (lf 9298113863140357341214) (lf 15503777927) (lf 15503777927)) (node (lf 15503777959) (lf 6936723444023752441864) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 3539285) (lf 7674728343549600366652) (lf 13624254603)) (node (lf 15906218149) (lf 139647641436176) (lf 15906218149) (lf 15906218149)) (node (lf 62127843385361) (lf 9298239976024551850036) (lf 62127843385361) (lf 62127843385361)) (node (lf 7449960527) (lf 97865930522636) (lf 7449960527) (lf 7449960527))) (node (node (lf 14026940557) (lf 878288798419763216) (lf 14026940557) (lf 14026940557)) (node (lf 134702322573461) (lf 9371846792941266337816) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510288981) (lf 139652204838996) (lf 6510288981) (lf 6510288981)) (node (lf 136905641205973) (lf 6789140490831622602772) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330573028832560971784) (lf 1135006070465912884) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738221977645) (lf 13825064988) (lf 35738221977645) (lf 35738221977645)) (node (lf 12986944728738600517712) (lf 1062965521542905892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675347548) (lf 828760198708920370) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 114360350015526) (lf 13221601413)) (node (lf 125906229502117) (lf 900799095143366672) (lf 125906229502117) (lf 125906229502117)) (node (lf 119311039013061) (lf 11543248940) (lf 119311039013061) (lf 119311039013061)) (node (lf 16712016101) (lf 107761266884616) (lf 16712016101) (lf 16712016101))) (node (node (lf 95117487743115) (lf 3260771) (lf 114361960628286) (lf 95117487743115)) (node (lf 7449403407) (lf 83567178907672) (lf 7449403407) (lf 7449403407)) (node (lf 1080987069898670224) (lf 16643981376) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1144046262788341966) (lf 8781587004781436207116) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 15944596496403) (lf 1144003925751349272) (lf 15944596496403) (lf 15944596496403)) (node (lf 4228325427) (lf 9372026936926361485336) (lf 4228325427) (lf 4228325427)) (node (lf 15101272217) (lf 9372081009808703979598) (lf 15101272217) (lf 15101272217)) (node (lf 8121147495) (lf 8560117993903508357140) (lf 8121147495) (lf 8121147495))) (node (node (lf 7969822190145161560200) (lf 131948912074816) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 138551150149804) (lf 1080987063388209180) (lf 138551150149804) (lf 138551150149804)) (node (lf 106994141370981130044981282) (lf 950367285863284792) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548160517701820) (lf 882808891795603516) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 7305658333200028598407) (lf 3178809) (lf 8560226092389193351210) (lf 7305658333200028598407)) (node (lf 1515657) (lf 9371657637358869921808) (lf 1515657) (lf 1515657)) (node (lf 15772246155) (lf 9150666019036560490540) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 81373255860236) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365067) (lf 3539313) (lf 130857722298476) (lf 87420906365067)) (node (lf 16308936883) (lf 8264852997332330070040) (lf 16308936883) (lf 16308936883)) (node (lf 121510330671253) (lf 1135030259721961536) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057856721) (lf 6936714440123032567822) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 99516071190675) (lf 131954482479132) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639513) (lf 900814488306286620) (lf 8120639513) (lf 8120639513)) (node (lf 1810635) (lf 14161084424) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466033208) (lf 747687708834709540) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10478164998020038606860) (lf 14228676692) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1441187619047702584) (lf 98966650126366) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 14966833214) (lf 1876069) (lf 1876069)) (node (lf 9408965512754617893054) (lf 1062977066146562152) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335429) (lf 3408145) (lf 9002812838871671652388) (lf 1335429)) (node (lf 8191210140077751713934) (lf 1135030264486920288) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026930679425286276) (lf 113260301500446) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15369543845) (lf 801728703729385480) (lf 15369543845) (lf 15369543845))) (node (node (lf 110511187435657) (lf 3457353) (lf 7010609525898806263864) (lf 110511187435657)) (node (lf 59926403915789) (lf 1116971880478670864) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125297806) (lf 136351522422836) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104127590573) (lf 90169349013516) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1225023080250834952) (lf 3506557) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 64325524299813) (lf 9371756720948718764056) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777815) (lf 9298239987019668127816) (lf 1777815) (lf 1777815)) (node (lf 112434676557187077582389300) (lf 747685509006147604) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10268893331) (lf 98960341893155) (lf 10268893331) (lf 10268893331)) (node (lf 12819259547) (lf 131948912050204) (lf 12819259547) (lf 12819259547)) (node (lf 16980386013) (lf 950360686377500692) (lf 16980386013) (lf 16980386013)) (node (lf 16980599019) (lf 1071947981517602854) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630585349) (lf 3391773) (lf 8707800041680603316260) (lf 4630585349)) (node (lf 1400995) (lf 6346364587667236257808) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 9371954882630858309662) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 93467615510536) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476885643) (lf 3539287) (lf 8560226102284798001212) (lf 11476885643)) (node (lf 130304812884133) (lf 8855446040869469945872) (lf 130304812884133) (lf 130304812884133)) (node (lf 132505178595529) (lf 9372080995515052818484) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523735119) (lf 7231970430594467725324) (lf 8523735119) (lf 8523735119))) (node (node (lf 14027071633) (lf 1135014318145765392) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 136349643374616) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288969) (lf 139653010145376) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461493) (lf 9002749779680795328532) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 101715631349911) (lf 109964249595968) (lf 101715631349911) (lf 101715631349911)) (node (lf 68723839311917) (lf 16643981340) (lf 68723839311917) (lf 68723839311917)) (node (lf 1585320401457315920) (lf 950362886608748582) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 114852565098911132447113276) (lf 1062947379332612146) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 7231862348606289805445) (lf 3326245) (lf 8707664936990316838954) (lf 7231862348606289805445)) (node (lf 843815) (lf 1080943082922541072) (lf 843815) (lf 843815)) (node (lf 128106595131529) (lf 116559775957036) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145161) (lf 129751499767816) (lf 16175145161) (lf 16175145161))) (node (node (lf 774698310208405636) (lf 3309929) (lf 127556503011396) (lf 774698310208405636)) (node (lf 1360147564766478350) (lf 954846689523630104) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 679955) (lf 1008919572671742016) (lf 679955) (lf 679955)) (node (lf 62129856946257) (lf 9003074034455920082956) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 15944596496389) (lf 10939269148) (lf 15944596496389) (lf 15944596496389)) (node (lf 7986421799) (lf 810734797835190300) (lf 7986421799) (lf 7986421799)) (node (lf 761939) (lf 9298239993616737894484) (lf 761939) (lf 761939)) (node (lf 16712130803) (lf 7010609506107596963860) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946378251) (lf 138546787147840) (lf 1946378251) (lf 1946378251)) (node (lf 8523358271) (lf 1117024657037197340) (lf 8523358271) (lf 8523358271)) (node (lf 1876163) (lf 1098994319904112696) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902529118) (lf 1071960076145508412) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 9740205138888510980100) (lf 3350935) (lf 127554758180906) (lf 9740205138888510980100)) (node (lf 1400875) (lf 9150359758868735950864) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465414) (lf 12080119860) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943787) (lf 801728703997820940) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124955787) (lf 3342709) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339638579237) (lf 9371657641756916432920) (lf 31339638579237) (lf 31339638579237)) (node (lf 8117540287063797563540) (lf 1144046255204073536) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919587536) (lf 93468018163726) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117108257235077) (lf 810737553727979550) (lf 117108257235077) (lf 117108257235077)) (node (lf 66524816023577) (lf 1008900880973791260) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826971) (lf 950350790235832332) (lf 1826971) (lf 1826971)) (node (lf 136905641238713) (lf 846766900637040676) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10551960982613777399830) (lf 16644333688) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223011896) (lf 8855247890182446678046) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047258149) (lf 15839518828) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 1099008062188847212) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3522833) (lf 8707691955289546227748) (lf 1335431)) (node (lf 123705863905425) (lf 1135039055815114819) (lf 123705863905425) (lf 123705863905425)) (node (lf 5302198343) (lf 136350046027806) (lf 5302198343) (lf 5302198343)) (node (lf 6912794663) (lf 1044923083607834632) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 3457359) (lf 104465953177656) (lf 1138699)) (node (lf 11611234445) (lf 9150485859658302554128) (lf 11611234445) (lf 11611234445)) (node (lf 53331750412361) (lf 9150512901047276126260) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135039063399415980) (lf 6789167508031340363788) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 9731956873) (lf 3408255) (lf 9731956873) (lf 9731956873)) (node (lf 93091568025198314593222676) (lf 954846689523925016) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1827015) (lf 131955220676686) (lf 1827015) (lf 1827015)) (node (lf 136905641320661) (lf 846764700808478740) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10671546503) (lf 900818886352863267) (lf 10671546503) (lf 10671546503)) (node (lf 16845791403) (lf 13422362652) (lf 16845791403) (lf 16845791403)) (node (lf 778319) (lf 14966489108) (lf 778319) (lf 778319)) (node (lf 2089211) (lf 828755800662409258) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630683653) (lf 3522845) (lf 129753378816036) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 8264825971336519286800) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874249) (lf 9298275992726942973982) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196226605860044872) (lf 7674692286165279014920) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 15944059559947) (lf 3375457) (lf 8707908141265799938108) (lf 15944059559947)) (node (lf 4228210727) (lf 9298239956233342550032) (lf 4228210727) (lf 4228210727)) (node (lf 132505178595473) (lf 1008916274136809536) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192058063) (lf 8781496932788888633356) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3422773267) (lf 89620398735384) (lf 3422773267) (lf 3422773267)) (node (lf 134702859460773) (lf 9298086838244058185752) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973286937) (lf 138555109113976) (lf 5973286937) (lf 5973286937)) (node (lf 9298276040563618513076) (lf 6789203541226405904404) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 119309428007061) (lf 1597504) (lf 119309428007061) (lf 119309428007061)) (node (lf 68723570810909) (lf 1008919572671741980) (lf 68723570810909) (lf 68723570810909)) (node (lf 1013431976714764496) (lf 950362887414054962) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 139105067180221) (lf 855785095008075832) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 4764852231) (lf 3457327) (lf 7674692304856976687146) (lf 4764852231)) (node (lf 12416508069) (lf 6641539514444890226704) (lf 12416508069) (lf 12416508069)) (node (lf 7969930299079227113608) (lf 138550008840236) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8255283307) (lf 6051171644292049518604) (lf 8255283307) (lf 8255283307))) (node (node (lf 1171471) (lf 3309933) (lf 8707908152260916215888) (lf 1171471)) (node (lf 1974417) (lf 1134990677302804504) (lf 1974417) (lf 1974417)) (node (lf 1728659) (lf 1144027563506122816) (lf 1728659) (lf 1728659)) (node (lf 1657386792662171728) (lf 7010429358823966933006) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 46732801155093) (lf 1597468) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512781245633052694) (lf 927828389891653660) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 680011) (lf 9298276029010826690656) (lf 680011) (lf 680011)) (node (lf 17114783975) (lf 104463537258516) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671579275) (lf 139646432993344) (lf 10671579275) (lf 10671579275)) (node (lf 516127) (lf 1144050653250650140) (lf 516127) (lf 516127)) (node (lf 1892547) (lf 1062965523153518652) (lf 1892547) (lf 1892547)) (node (lf 115457101795695841518534718) (lf 12751994942) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 84122371432583) (lf 3473729) (lf 134151828045866) (lf 84122371432583)) (node (lf 15772000427) (lf 98965710602256) (lf 15772000427) (lf 15772000427)) (node (lf 100949364644899552838074382) (lf 1080962874132135988) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 936836692819181580) (lf 1941613) (lf 1941613))) (node (node (lf 927820697673220230) (lf 3424633) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 33538661834773) (lf 7822194189957278826520) (lf 33538661834773) (lf 33538661834773)) (node (lf 729159) (lf 113263120072776) (lf 729159) (lf 729159)) (node (lf 16577880243) (lf 8781496933888400261134) (lf 16577880243) (lf 16577880243))) (node (node (lf 954846693886673028) (lf 900806791725080606) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136901614280857) (lf 98960341893148) (lf 136901614280857) (lf 136901614280857)) (node (lf 2056395) (lf 950373879980359692) (lf 2056395) (lf 2056395)) (node (lf 1121531563521802424) (lf 1062939682751217700) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88521357615255) (lf 17046986878) (lf 88521357615255) (lf 88521357615255)) (node (lf 1630403) (lf 900806791725056030) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 720652915320127496) (lf 7852564549) (lf 7852564549)) (node (lf 3514795) (lf 6936723459416915230756) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597579) (lf 3277077) (lf 7674692301558441803812) (lf 1597579)) (node (lf 1008894837821472912) (lf 1144046255204073539) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15503794375) (lf 8855364983772758523934) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 6936714436824497684488) (lf 16577847527) (lf 16577847527))) (node (node (lf 2885902347) (lf 3375445) (lf 127555697705016) (lf 2885902347)) (node (lf 130303739125925) (lf 123154966773776) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412305) (lf 9150593965840568942644) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826572574827) (lf 8707628891700623392780) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14026940559) (lf 3539327) (lf 14026940559) (lf 14026940559)) (node (lf 103915996995733) (lf 1134990677303099416) (lf 103915996995733) (lf 103915996995733)) (node (lf 1630359) (lf 123159530176596) (lf 1630359) (lf 1630359)) (node (lf 134706483601589) (lf 1098966279941685268) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10330428896601853558792) (lf 1080962874132160564) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004373065121946) (lf 1080973869248479260) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1827023) (lf 950357388916310052) (lf 1827023) (lf 1827023)) (node (lf 68727732084845) (lf 1044928582776586282) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 11074084997) (lf 3473695) (lf 7674674288259443916838) (lf 11074084997)) (node (lf 15369347237) (lf 9371630615761105649680) (lf 15369347237) (lf 15369347237)) (node (lf 114912455614661) (lf 7822230229749414133804) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712016103) (lf 103363220307976) (lf 16712016103) (lf 16712016103))) (node (node (lf 9887580933094851559428) (lf 3490145) (lf 129754989428796) (lf 9887580933094851559428)) (node (lf 7449600043) (lf 9372080975723843518480) (lf 7449600043) (lf 7449600043)) (node (lf 132506252353681) (lf 13825065024) (lf 132506252353681) (lf 132506252353681)) (node (lf 9372026984762366017742) (lf 7674728317161321299980) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12013707411) (lf 954870333587488792) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 9298167903037351002136) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711885013) (lf 9298167932724164952142) (lf 16711885013) (lf 16711885013)) (node (lf 9298276040562678857908) (lf 9002812830075578630164) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7969714099905612644488) (lf 123156241842240) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12685058221) (lf 1008922871206674460) (lf 12685058221) (lf 12685058221)) (node (lf 1013431976446263456) (lf 1062965522482430002) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 139104127525053) (lf 1062950677867495480) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 10134610055) (lf 3391797) (lf 103365502009386) (lf 10134610055)) (node (lf 1515685) (lf 8264852992934283558928) (lf 1515685) (lf 1515685)) (node (lf 8560262142083443753096) (lf 9371873825534146887724) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960523) (lf 78074720927756) (lf 7449960523) (lf 7449960523))) (node (node (lf 43432789811215) (lf 3441009) (lf 134154378182736) (lf 43432789811215)) (node (lf 7717953587) (lf 711652308303462424) (lf 7717953587) (lf 7717953587)) (node (lf 102762089264516544363790356) (lf 1135023662652096576) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107217) (lf 846764700405825550) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 83418980732527781374738436) (lf 123151745048604) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825639449) (lf 1116979577059786780) (lf 3825639449) (lf 3825639449)) (node (lf 614427) (lf 9372081028500401651824) (lf 614427) (lf 614427)) (node (lf 66528440295481) (lf 127553281785876) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 33537050976269) (lf 1135017070347386952) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325151) (lf 9150359766565317345310) (lf 17114325151) (lf 17114325151)) (node (lf 1925283) (lf 14161510460) (lf 1925283) (lf 1925283)) (node (lf 1148555360443678942) (lf 13154648132) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13490004103) (lf 3178821) (lf 9002839868166017318962) (lf 13490004103)) (node (lf 33538124898341) (lf 9297969740255699828752) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405666967751) (lf 109963242962996) (lf 131405666967751) (lf 131405666967751)) (node (lf 68726792429613) (lf 6272631652368769122316) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1187857) (lf 3539321) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 810731500105793560) (lf 64324987412501) (lf 64324987412501)) (node (lf 974919) (lf 136352864600136) (lf 974919) (lf 974919)) (node (lf 68727329415253) (lf 7674728318260832927758) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 954862087250813060) (lf 1008893184392323102) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12819341483) (lf 1080962874132037660) (lf 12819341483) (lf 12819341483)) (node (lf 1810525) (lf 1098994316951322636) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 765703206855852070) (lf 2056315) (lf 2056315))) (node (node (lf 105014166282391) (lf 1080980471888609364) (lf 105014166282391) (lf 105014166282391)) (node (lf 97926681115941660810297348) (lf 1008893184392560670) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 76974940848136) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 7674611236765148987428) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 1106053) (lf 3244301) (lf 6936777502612443775012) (lf 1106053)) (node (lf 8191210140627843104918) (lf 1135030259721961507) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377182341) (lf 109961766567966) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676901) (lf 738678308946083848) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187370117) (lf 3342661) (lf 9002947954557074407474) (lf 110511187370117)) (node (lf 59926403964941) (lf 954842291477413904) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405532684431) (lf 116560312827956) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091621) (lf 7674584201973245181964) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1224988445433233416) (lf 3416479) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325255864357) (lf 8855247886883911794712) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827033) (lf 9371900862525073948744) (lf 1827033) (lf 1827033)) (node (lf 66528305913909) (lf 130851414065166) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 204823) (lf 1134993975837745182) (lf 204823) (lf 204823)) (node (lf 12684976283) (lf 113254932676636) (lf 12684976283) (lf 12684976283)) (node (lf 6241820701) (lf 950349691261059092) (lf 6241820701) (lf 6241820701)) (node (lf 8523833451) (lf 936839992696242214) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 872488965) (lf 3490073) (lf 103365099356196) (lf 872488965)) (node (lf 417827) (lf 1144052856904466556) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 8855446048566051340318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 7231889363602151653384) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10403045515) (lf 3359063) (lf 8560172059089269456956) (lf 10403045515)) (node (lf 12684992653) (lf 9150512881256066826256) (lf 12684992653) (lf 12684992653)) (node (lf 62128917192721) (lf 9372026952319524274228) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826438291535) (lf 6936804511016068513804) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805715081) (lf 89619861864464) (lf 10805715081) (lf 10805715081)) (node (lf 103916265447589) (lf 116558433779736) (lf 103916265447589) (lf 103916265447589)) (node (lf 5973385289) (lf 131956428636256) (lf 5973385289) (lf 5973385289)) (node (lf 136905641205941) (lf 6936714443421567451156) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88520954929301) (lf 1144013272338382900) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738221977629) (lf 14227767324) (lf 35738221977629) (lf 35738221977629)) (node (lf 12986944728738600517712) (lf 1071972720797663268) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050675347516) (lf 846774597218435122) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 129753513033766) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 9663905808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035269) (lf 109962706092076) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 8707800026287440527368) (lf 15638241481) (lf 15638241481))) (node (node (lf 95117487743109) (lf 3309923) (lf 130854635290686) (lf 95117487743109)) (node (lf 7449600015) (lf 900803493189877784) (lf 7449600015) (lf 7449600015)) (node (lf 8855446076609906933904) (lf 16912449600) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1144045712696983758) (lf 114358605185036) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 46730922074131) (lf 1144021517937393688) (lf 46730922074131) (lf 46730922074131)) (node (lf 3825623079) (lf 9298275989428408090648) (lf 3825623079) (lf 3825623079)) (node (lf 16711885001) (lf 8855446078252865290324) (lf 16711885001) (lf 16711885001)) (node (lf 991351) (lf 8707691946493453205524) (lf 991351) (lf 991351))) (node (node (lf 1269787) (lf 131954482479168) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1117015860944044060) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 950373882933149752) (lf 1892581) (lf 1892581)) (node (lf 9335178535360133824700) (lf 936852087324147772) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1122313) (lf 3277113) (lf 8707800044979138199594) (lf 1122313)) (node (lf 1908921) (lf 6641602564839673528336) (lf 1908921) (lf 1908921)) (node (lf 1053955576127045770) (lf 9372026947921477763116) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726059) (lf 738678309214519308) (lf 15906726059) (lf 15906726059))) (node (node (lf 113809185431691) (lf 3178869) (lf 134156257230956) (lf 113809185431691)) (node (lf 1089970077883973778) (lf 8855148807692109463576) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 134705007206549) (lf 1144037459110920256) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175177961) (lf 90169483231246) (lf 16175177961) (lf 16175177961))) (node (node (lf 117108257235091) (lf 138551552344092) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953542169) (lf 11543085084) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056413) (lf 950340894631034892) (lf 2056413) (lf 2056413)) (node (lf 13872496543862660726840) (lf 765702107344224292) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10478164998020038557708) (lf 15033983072) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1441187619047702584) (lf 7600869293167915466782) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 14161576004) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 1071984265401319528) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3440913) (lf 97867541135396) (lf 1597573)) (node (lf 88521357598865) (lf 1144037459110920227) (lf 88521357598865) (lf 88521357598865)) (node (lf 8412670170696942895236) (lf 116558836432926) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 828750301493657608) (lf 7449944167) (lf 7449944167))) (node (node (lf 13490069641) (lf 3359055) (lf 8707709980683172020280) (lf 13490069641)) (node (lf 59927477723149) (lf 1134986279256588304) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092566125265038) (lf 138550545711156) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135039063399416036) (lf 6936723446222775697420) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 79724190736521) (lf 3539325) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325524299797) (lf 900803493190172696) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728711) (lf 9298276015816687157320) (lf 1728711) (lf 1728711)) (node (lf 112434528969722038816768052) (lf 765699907515662356) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10671562903) (lf 98966985769012) (lf 10671562903) (lf 10671562903)) (node (lf 12819194011) (lf 136347495432220) (lf 12819194011) (lf 12819194011)) (node (lf 16980353237) (lf 950362885400789012) (lf 16980353237) (lf 16980353237)) (node (lf 2072827) (lf 1098969579281874982) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483134469) (lf 3440925) (lf 114360215797796) (lf 2483134469)) (node (lf 1466531) (lf 6641512492847125954576) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 9150666011339979096094) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196226605860044900) (lf 97865662087176) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624500363) (lf 3359067) (lf 8707800054874742849596) (lf 13624500363)) (node (lf 130303739076749) (lf 9150593946049359642640) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858284177) (lf 13422362688) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735787) (lf 7674692288364302270476) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7674566190327676371080) (lf 1144021517400522768) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 134702591025317) (lf 138548666662936) (lf 134702591025317) (lf 134702591025317)) (node (lf 8120967257) (lf 136355548954736) (lf 8120967257) (lf 8120967257)) (node (lf 139104664330421) (lf 90169885884436) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88520954912905) (lf 524323) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723839311901) (lf 16912449564) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709890961569) (lf 1062965521677123622) (lf 123709890961569) (lf 123709890961569)) (node (lf 14020088509751603462204) (lf 1098976176351641650) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1105927) (lf 3162411) (lf 8707691958588081111082) (lf 1105927)) (node (lf 15503515783) (lf 1116971880478375952) (lf 15503515783) (lf 15503515783)) (node (lf 128107668971721) (lf 123156845821996) (lf 128107668971721) (lf 128107668971721)) (node (lf 16712016073) (lf 130851011411976) (lf 16712016073) (lf 16712016073))) (node (node (lf 94567664820362) (lf 3342697) (lf 129755526299716) (lf 94567664820362)) (node (lf 1417361) (lf 1008889885857382424) (lf 1417361) (lf 1417361)) (node (lf 1745107) (lf 1080977167783411776) (lf 1745107) (lf 1745107)) (node (lf 62129856913489) (lf 129751768203276) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 29139004497941) (lf 13086752796) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437260579666500304918) (lf 86865713807388) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 761931) (lf 9372062998708729348180) (lf 761931) (lf 761931)) (node (lf 17114800375) (lf 8707709960891962720276) (lf 17114800375) (lf 17114800375))) (node (node (lf 2080595987) (lf 138551552344128) (lf 2080595987) (lf 2080595987)) (node (lf 4362592287) (lf 1135039055815114780) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 14161477688) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902398014) (lf 1098981673909780540) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 9740205143286557491204) (lf 3375425) (lf 9003074050948594499626) (lf 9740205143286557491204)) (node (lf 3020251147) (lf 9371720687753653223440) (lf 3020251147) (lf 3020251147)) (node (lf 100948774286038799349235726) (lf 927840484519837748) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846250155) (lf 828750301762093068) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955783) (lf 3252619) (lf 113810124955783) (lf 113810124955783)) (node (lf 31339638579221) (lf 6641602569237720039448) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834406036) (lf 1135043453861691456) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852679219) (lf 9002839848374808018958) (lf 7852679219) (lf 7852679219))) (node (node (lf 117110136316053) (lf 878300893987373086) (lf 117110136316053) (lf 117110136316053)) (node (lf 11511308769138242387992) (lf 1080958476085461020) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1728715) (lf 950357387305697292) (lf 1728715) (lf 1728715)) (node (lf 136905641107641) (lf 882795697656070180) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10551960982613777399822) (lf 16644595832) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 565315) (lf 9150395795362336374814) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 15973638254) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 15839002732) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597575) (lf 3522835) (lf 9002839860469435924516) (lf 1597575)) (node (lf 88521290481808) (lf 1135039060579942512) (lf 88521290481808) (lf 88521290481808)) (node (lf 4899528711) (lf 138549069316126) (lf 4899528711) (lf 4899528711)) (node (lf 16040927463) (lf 1062937482117349384) (lf 16040927463) (lf 16040927463))) (node (node (lf 1006739467) (lf 3490127) (lf 107764488110136) (lf 1006739467)) (node (lf 15906218155) (lf 9298059812248247402512) (lf 15906218155) (lf 15906218155)) (node (lf 62127843434569) (lf 9298086853637220974644) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135037413930598572) (lf 6936741460621285212172) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 114908697059465) (lf 3441023) (lf 114908697059465) (lf 114908697059465)) (node (lf 103916265447603) (lf 1008889885857677336) (lf 103916265447603) (lf 103916265447603)) (node (lf 2023647) (lf 136353267253326) (lf 2023647) (lf 2023647)) (node (lf 136905641320629) (lf 882793497827508244) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 711652314142883974) (lf 1008905283517022260) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 855787295240175770) (lf 927851479636181020) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1040479) (lf 1310803) (lf 1040479) (lf 1040479)) (node (lf 2056435) (lf 846770199171924010) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630814725) (lf 3359007) (lf 130852890460196) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 8855121781696298680336) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99135754527527676485877828) (lf 9372062969021915398174) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282196226605860028488) (lf 8560136001704948105224) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 15944059559941) (lf 3408225) (lf 8781695117560772362300) (lf 15944059559941)) (node (lf 2886000655) (lf 9372026932528314974224) (lf 2886000655) (lf 2886000655)) (node (lf 132506252353737) (lf 1080973869248479296) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735759) (lf 9002857861673805905932) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 82814444134824463330082835) (lf 107212584779800) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702859460757) (lf 9150539907251877609496) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120901657) (lf 139654620758136) (lf 8120901657) (lf 8120901657)) (node (lf 9298276040563618382004) (lf 6936777493816350752788) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 101715631349897) (lf 113260637044800) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723570745373) (lf 1080977167783411740) (lf 68723570745373) (lf 68723570745373)) (node (lf 8302034753247350751392) (lf 950367285460631602) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 139104664527069) (lf 882806692772347960) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9597689991) (lf 3162419) (lf 8560136020396645777450) (lf 9597689991)) (node (lf 1515687) (lf 711647910256951312) (lf 1515687) (lf 1515687)) (node (lf 8560226109437932765320) (lf 139649520484396) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742795) (lf 6272532573176966791180) (lf 7315742795) (lf 7315742795))) (node (node (lf 1140973579) (lf 3342701) (lf 127557308317776) (lf 1140973579)) (node (lf 16107536528) (lf 1143997876691763224) (lf 16107536528) (lf 16107536528)) (node (lf 1744981) (lf 1008922871206674496) (lf 1744981) (lf 1744981)) (node (lf 1657386792662138960) (lf 81373390077966) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 46731190509573) (lf 113260637044764) (lf 46731190509573) (lf 46731190509573)) (node (lf 11437512784544570589206) (lf 954849988058529820) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1007699) (lf 9372063005305799114848) (lf 1007699) (lf 1007699)) (node (lf 1144050661371822310) (lf 107762072190996) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 1302683) (lf 139651063988288) (lf 1302683) (lf 1302683)) (node (lf 1040447) (lf 1144052852273938460) (lf 1040447) (lf 1040447)) (node (lf 1892515) (lf 1071960072789844028) (lf 1892515) (lf 1892515)) (node (lf 140204578889919) (lf 1044942876427747396) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 9731907719) (lf 3506497) (lf 6936804531906789441586) (lf 9731907719)) (node (lf 15771984011) (lf 8264952072126085890064) (lf 15771984011) (lf 15771984011)) (node (lf 114912858300615) (lf 1116991671687970868) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930667) (lf 1044923083876270092) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 927828394321764490) (lf 3449251) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 64325524299827) (lf 8855211858086892765208) (lf 64325524299827) (lf 64325524299827)) (node (lf 974937) (lf 116561655005256) (lf 974937) (lf 974937)) (node (lf 16846315699) (lf 103363622961166) (lf 16846315699) (lf 16846315699))) (node (node (lf 954862087250813074) (lf 10940039198) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16711622809) (lf 900818886352863260) (lf 16711622809) (lf 16711622809)) (node (lf 1663131) (lf 1004417075508805644) (lf 1663131) (lf 1663131)) (node (lf 9187586568371679461560) (lf 1071946882005975076) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 88521357615247) (lf 17047249022) (lf 88521357615247) (lf 88521357615247)) (node (lf 1663171) (lf 10603724830) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 6936606350433440595976) (lf 7852564517) (lf 7852564517)) (node (lf 3547567) (lf 6567806592340562624548) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335443) (lf 3375385) (lf 8560136017098110894116) (lf 1335443)) (node (lf 123156108083344) (lf 1144046259834699888) (lf 123156108083344) (lf 123156108083344)) (node (lf 13490512007) (lf 9150512888952648220702) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 7231862342004387381256) (lf 16040911047) (lf 16040911047))) (node (node (lf 9597722763) (lf 3391829) (lf 129754720993336) (lf 9597722763)) (node (lf 130303739125901) (lf 131951059927056) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843434513) (lf 9298167918430513791028) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826572574799) (lf 9002776796880513089548) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9731940489) (lf 878285499884830736) (lf 9731940489) (lf 9731940489)) (node (lf 134702859460787) (lf 1143997876692058136) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023575) (lf 131955623329876) (lf 2023575) (lf 2023575)) (node (lf 139104933028069) (lf 10738630676) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330573011789929414664) (lf 1116991674574110772) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1126003272882405530) (lf 1117002666804314140) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 2089183) (lf 950362886474530852) (lf 2089183) (lf 2089183)) (node (lf 68727732084797) (lf 1062942981286101034) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 7231970444888118886438) (lf 13221568645)) (node (lf 12148056197) (lf 711647907975233552) (lf 12148056197) (lf 12148056197)) (node (lf 128106595147973) (lf 8264952087519248678956) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 7674701293364533772296) (lf 15638257865) (lf 15638257865))) (node (node (lf 9887652990688889487364) (lf 3514795) (lf 130854501072956) (lf 9887652990688889487364)) (node (lf 7449436175) (lf 711652306021744664) (lf 7449436175) (lf 7449436175)) (node (lf 1080987069898670280) (lf 14227767360) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1144046262788374758) (lf 107761535320076) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12013723795) (lf 1080947480969109528) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 9371954879332323426328) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564368537) (lf 9298239990318203011150) (lf 14564368537) (lf 14564368537)) (node (lf 2023543) (lf 97866467393556) (lf 2023543) (lf 2023543))) (node (node (lf 7969822190145161576596) (lf 123158389325888) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091061) (lf 1117009263874179100) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 14161428530) (lf 843877) (lf 843877)) (node (lf 1139548161054703836) (lf 1071957877122252856) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 7674728333653995716650) (lf 11208351879)) (node (lf 1351817) (lf 8855148803294062952464) (lf 1351817) (lf 1351817)) (node (lf 1663051) (lf 9150539918246993887276) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 720657313635139596) (lf 7449960491) (lf 7449960491))) (node (node (lf 5301739535) (lf 3457393) (lf 129757942218856) (lf 5301739535)) (node (lf 7717937171) (lf 7379409281792660979736) (lf 7717937171) (lf 7717937171)) (node (lf 102762974726248130400632852) (lf 1144030862041055296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194349) (lf 855771899660582926) (lf 16175194349) (lf 16175194349))) (node (node (lf 83418980840614172431630340) (lf 123156241842204) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8120639541) (lf 1134993975837704220) (lf 8120639541) (lf 8120639541)) (node (lf 1007643) (lf 9372081032898448162936) (lf 1007643) (lf 1007643)) (node (lf 66528306077753) (lf 129752305074196) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10478020865789331144716) (lf 1144024269602144328) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17047216286) (lf 9371720695450234617886) (lf 17047216286) (lf 17047216286)) (node (lf 1990851) (lf 12617244732) (lf 1990851) (lf 1990851)) (node (lf 1148555360443547838) (lf 1062963872007028816) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 84122371432581) (lf 3195205) (lf 101167015591986) (lf 84122371432581)) (node (lf 24741897609229) (lf 9371756716550672252944) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858267791) (lf 8855337974269622157364) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429734148749317144620) (lf 6567779557548658819084) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9346855575561) (lf 3187075) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538930286629) (lf 7379508360984463310872) (lf 33538930286629) (lf 33538930286629)) (node (lf 581655) (lf 138551887888456) (lf 581655) (lf 581655)) (node (lf 68727329415221) (lf 8560226076996030562318) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1237015) (lf 1008895937332641822) (lf 1237015) (lf 1237015)) (node (lf 12819341467) (lf 1116991671687872540) (lf 12819341467) (lf 12819341467)) (node (lf 6510321749) (lf 14161117196) (lf 6510321749) (lf 6510321749)) (node (lf 8523849851) (lf 801732003874881574) (lf 8523849851) (lf 8523849851))) (node (node (lf 105014166282383) (lf 1135023667417153620) (lf 105014166282383) (lf 105014166282383)) (node (lf 11953940565910645915652) (lf 1080950779504230430) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241477) (lf 720654014831771656) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 8560054952304818077732) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 1138821) (lf 3293453) (lf 7674647265562168016932) (lf 1138821)) (node (lf 8191210140627843104910) (lf 1135030262339436640) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1026937276696404162) (lf 8855337962174994251806) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443547845) (lf 747685508200841224) (lf 16443547845) (lf 16443547845))) (node (node (lf 13490004101) (lf 3375433) (lf 129754318340146) (lf 13490004101)) (node (lf 33538124849165) (lf 1008885487811166224) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125297862) (lf 123157382692916) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057823917) (lf 8560027917512914272268) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1225023080250851340) (lf 3441021) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64325255864341) (lf 9150395792063801491480) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777863) (lf 9298167929425630068808) (lf 1777863) (lf 1777863)) (node (lf 68727329300533) (lf 134149948997646) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 188435) (lf 1134993975838007326) (lf 188435) (lf 188435)) (node (lf 16845873323) (lf 116553870213148) (lf 16845873323) (lf 16845873323)) (node (lf 8389369885) (lf 950350790772703252) (lf 8389369885) (lf 8389369885)) (node (lf 17114833147) (lf 1044926383753330726) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1409359877) (lf 3522841) (lf 104464611000356) (lf 1409359877)) (node (lf 1351843) (lf 684626310076760080) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 9150593953745941037086) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 7674611221371986198536) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3424599) (lf 8707746011679214305340) (lf 11476787339)) (node (lf 15906349229) (lf 9298086833846011674640) (lf 15906349229) (lf 15906349229)) (node (lf 12396716465226540187664) (lf 9298276004821570879540) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8523735143) (lf 8707691942095406694412) (lf 8523735143) (lf 8523735143))) (node (node (lf 114909770817673) (lf 107212047908880) (lf 114909770817673) (lf 114909770817673)) (node (lf 103916265447573) (lf 123155503644696) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120901717) (lf 136354475212896) (lf 8120901717) (lf 8120901717)) (node (lf 136905641074869) (lf 7674584206371291693076) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 101715094462613) (lf 1144021519816441908) (lf 101715094462613) (lf 101715094462613)) (node (lf 68723839311925) (lf 15033171996) (lf 68723839311925) (lf 68723839311925)) (node (lf 1585320401457348696) (lf 14161313828) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050675216444) (lf 936846589766008882) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 134151559610406) (lf 13221666949)) (node (lf 1368103) (lf 927820693310242832) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 7822320301741961707564) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803273) (lf 114358336749576) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 774698310208405636) (lf 3178857) (lf 8707800059272789360708) (lf 774698310208405636)) (node (lf 1360121175145234446) (lf 10200776728) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 1080987069898621072) (lf 17046683712) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1974385) (lf 8707908114877520871436) (lf 1974385) (lf 1974385))) (node (node (lf 29139004465171) (lf 107214463729692) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228325415) (lf 9372062965723380514840) (lf 4228325415) (lf 4228325415)) (node (lf 14564270233) (lf 9150593983432754987092) (lf 14564270233) (lf 14564270233)) (node (lf 1040503) (lf 9002839851673342902292) (lf 1040503) (lf 1040503))) (node (node (lf 2080612379) (lf 136350381572160) (lf 2080612379) (lf 2080612379)) (node (lf 532543) (lf 1135030259721961500) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 1044951124375568440) (lf 1925349) (lf 1925349)) (node (lf 1139544861982818492) (lf 1044938478381236284) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 40133852274697) (lf 3244349) (lf 114360618450986) (lf 40133852274697)) (node (lf 1908873) (lf 94567664025616) (lf 1908873) (lf 1908873)) (node (lf 1695823) (lf 9372062976718496792620) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 747685508469276684) (lf 16846282987) (lf 16846282987))) (node (node (lf 87420906365063) (lf 3195253) (lf 134156391448686) (lf 87420906365063)) (node (lf 1482805) (lf 9150296712871999160344) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 1117024657037197376) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175177937) (lf 6936723447322287325198) (lf 16175177937) (lf 16175177937))) (node (node (lf 117110136283283) (lf 139646432731164) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524816023605) (lf 927836086473162780) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810587) (lf 116009215295500) (lf 1810587) (lf 1810587)) (node (lf 13872496542763149099064) (lf 801730904363253796) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1302559) (lf 16107044899) (lf 1302559) (lf 1302559)) (node (lf 175926223028284) (lf 7822230222052832739358) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852597349) (lf 14161674320) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 1099005863165591656) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3457297) (lf 6936804524210208047140) (lf 1138823)) (node (lf 123705863954585) (lf 1135039055815114787) (lf 123705863954585) (lf 123705863954585)) (node (lf 1026937276495052932) (lf 123155906297886) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274535) (lf 846764700003172360) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490135177) (lf 3408207) (lf 9002857885863061717048) (lf 13490135177)) (node (lf 11611234469) (lf 1143993478645547024) (lf 11611234469) (lf 11611234469)) (node (lf 8781650092016033906830) (lf 139650057355316) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167084) (lf 91268860657676) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731956877) (lf 3359103) (lf 9731956877) (lf 9731956877)) (node (lf 64324987297813) (lf 10201071640) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023635) (lf 116562057658446) (lf 2023635) (lf 2023635)) (node (lf 112434676543674628493180980) (lf 801728704534691860) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10268893319) (lf 98960543318068) (lf 10268893319) (lf 10268893319)) (node (lf 16845889707) (lf 138546787123228) (lf 16845889707) (lf 16845889707)) (node (lf 138553499295956) (lf 1098994317488193556) (lf 138553499295956) (lf 138553499295956)) (node (lf 17114816755) (lf 11141382182) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 4630618117) (lf 3473693) (lf 8707908128071660404772) (lf 4630618117)) (node (lf 1351717) (lf 684626312492679184) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 9298239963929923944478) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 101164197019656) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7453250302387237781643) (lf 3440987) (lf 8781587031169715273788) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 9298167898639304491024) (lf 130304812884109) (lf 130304812884109)) (node (lf 132506252353743) (lf 927851479636181056) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192090831) (lf 8560136003903971360780) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1204243) (lf 107212584484888) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 139648178307096) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288921) (lf 138554572243056) (lf 6510288921) (lf 6510288921)) (node (lf 134705544077493) (lf 6567806583544469602324) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 101715631349909) (lf 1335360) (lf 101715631349909) (lf 101715631349909)) (node (lf 33538661785629) (lf 17046683676) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709890896033) (lf 14161362986) (lf 123709890896033) (lf 123709890896033)) (node (lf 139105067245805) (lf 11946688562) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1006706695) (lf 3244331) (lf 101166478721066) (lf 1006706695)) (node (lf 126455045701766) (lf 1134986279256293392) (lf 126455045701766) (lf 126455045701766)) (node (lf 128107132035209) (lf 131952938975276) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579048063176) (lf 134149546344456) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 94567463469188) (lf 3178861) (lf 130855037943876) (lf 94567463469188)) (node (lf 1974445) (lf 1080947480969052184) (lf 1974445) (lf 1974445)) (node (lf 1728707) (lf 1117005965339246656) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 130851279847436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46731190542357) (lf 286748) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544570687526) (lf 900806791724777500) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1007709) (lf 9298240000213807661152) (lf 1007709) (lf 1007709)) (node (lf 16712130791) (lf 9002857866071852417044) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080595979) (lf 139646432968739) (lf 2080595979) (lf 2080595979)) (node (lf 8523358271) (lf 1144046255204073500) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 14966784056) (lf 1925351) (lf 1925351)) (node (lf 14093884496544365527102) (lf 12617777212) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 9740205143287027277830) (lf 3408193) (lf 129753781469226) (lf 9740205143287027277830)) (node (lf 10994736873683535806474) (lf 810727102059282448) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100949364644900102929465358) (lf 954862082686713908) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772246187) (lf 846764700271607820) (lf 15772246187) (lf 15772246187))) (node (node (lf 711647915559436422) (lf 3375481) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64325255864371) (lf 94568200896536) (lf 64325255864371) (lf 64325255864371)) (node (lf 9002984002601856041108) (lf 1144050653250650176) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896691) (lf 101164599672846) (lf 16577896691) (lf 16577896691))) (node (node (lf 117110136283269) (lf 89620801388574) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416622745) (lf 1116987273641295900) (lf 12416622745) (lf 12416622745)) (node (lf 2056403) (lf 950360685840629772) (lf 2056403) (lf 2056403)) (node (lf 1121531563521933528) (lf 936838893184614436) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10551960982613777367054) (lf 16912769148) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 581699) (lf 9297969747952281223198) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 16376291444) (lf 7315693637) (lf 7315693637)) (node (lf 3326211) (lf 15973220462) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204363) (lf 3178773) (lf 101166076067876) (lf 1204363)) (node (lf 123156108132504) (lf 1144046255204073507) (lf 123156108132504) (lf 123156108132504)) (node (lf 6912860231) (lf 139648580960286) (lf 6912860231) (lf 6912860231)) (node (lf 16577798375) (lf 1071944681372106760) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885787659) (lf 3539279) (lf 9002947957855609290808) (lf 2885787659)) (node (lf 103915460059301) (lf 113259361976336) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535523123217) (lf 9371900851529957670964) (lf 44535523123217) (lf 44535523123217)) (node (lf 1135039063399366828) (lf 7674611223571009454092) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10805715087) (lf 3473791) (lf 10805715087) (lf 10805715087)) (node (lf 101716973740181) (lf 1080947480969347096) (lf 101716973740181) (lf 101716973740181)) (node (lf 1826967) (lf 138552290541646) (lf 1826967) (lf 1826967)) (node (lf 139104664576213) (lf 1044923084413141012) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1253401) (lf 1008913530995081268) (lf 1253401) (lf 1253401)) (node (lf 1126004373065187498) (lf 954873077803057180) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 778271) (lf 1728672) (lf 778271) (lf 778271)) (node (lf 2056427) (lf 882798996190953514) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9463472261) (lf 3408159) (lf 134151425392676) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 9150269686876188377104) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99135164195684672269221896) (lf 9372080983420424912926) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905372803303) (lf 8707709954294892953608) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 24740957921293) (lf 3440993) (lf 127555966140476) (lf 24740957921293)) (node (lf 7449436199) (lf 9298275985030361579536) (lf 7449436199) (lf 7449436199)) (node (lf 123709085524113) (lf 1117002666804314176) (lf 123709085524113) (lf 123709085524113)) (node (lf 140203773485263) (lf 103363488743436) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10134659219) (lf 900827138058944536) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 8855446045267516456984) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272277) (lf 139654889193596) (lf 15101272277) (lf 15101272277)) (node (lf 9150688575524852891828) (lf 7674647256766074994708) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 119309428072601) (lf 116559171977280) (lf 119309428072601) (lf 119309428072601)) (node (lf 11658900736126696718380) (lf 1135020364117164060) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1013431976714764448) (lf 950373882530496562) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139104664527037) (lf 936849888300892216) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10134560903) (lf 3277107) (lf 8707709972986590625834) (lf 10134560903)) (node (lf 1368201) (lf 7379409277394614468624) (lf 1368201) (lf 1368201)) (node (lf 8560262138234951729288) (lf 8855364991469339918380) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742763) (lf 6936615359831718608908) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140973575) (lf 3285391) (lf 129756331606096) (lf 1140973575)) (node (lf 1466419) (lf 6346391613663047041048) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 1080980466318344256) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792527921232) (lf 738678309348737038) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 46732801187861) (lf 116559171977244) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 1008893184392282140) (lf 1515577) (lf 1515577)) (node (lf 679963) (lf 9372081019704308629600) (lf 679963) (lf 679963)) (node (lf 2039929) (lf 9002947938064399990804) (lf 2039929) (lf 2039929))) (node (node (lf 1269907) (lf 13423370312) (lf 1269907) (lf 1269907)) (node (lf 8523341855) (lf 94568603549726) (lf 8523341855) (lf 8523341855)) (node (lf 1990891) (lf 1098994320172548156) (lf 1990891) (lf 1990891)) (node (lf 140204578824383) (lf 1062957274937262148) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 10268778631) (lf 3522881) (lf 7674674294856513683506) (lf 10268778631)) (node (lf 1053936882281627786) (lf 8855247882485865283600) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 131405666967755) (lf 1135006070465888308) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930661) (lf 1062937482385784844) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 927828394321764486) (lf 3473785) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 29140480991253) (lf 9150359763266782461976) (lf 29140480991253) (lf 29140480991253)) (node (lf 729111) (lf 123158724870216) (lf 729111) (lf 729111)) (node (lf 9224480056519836713138) (lf 8781505941087655018510) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7822230218758660702340) (lf 13087522846) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 136351858458776) (lf 12080021532) (lf 136351858458776) (lf 136351858458776)) (node (lf 2056347) (lf 1062965519932293132) (lf 2056347) (lf 2056347)) (node (lf 1121531562716496056) (lf 1098968479770247204) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 105014166282395) (lf 1008919577168183374) (lf 105014166282395) (lf 105014166282395)) (node (lf 1613893) (lf 927828389891932190) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 7231754255613330292744) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 6789167521225479897124) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597587) (lf 3408153) (lf 8707709969688055742500) (lf 1597587)) (node (lf 303139) (lf 1135043456478969976) (lf 303139) (lf 303139)) (node (lf 15503843527) (lf 8265096195010743402526) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 8560027915313891016712) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403029131) (lf 3424597) (lf 134152767569976) (lf 10403029131)) (node (lf 12684992677) (lf 136349106503696) (lf 12684992677) (lf 12684992677)) (node (lf 62128917192777) (lf 9371954894725486215220) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523751535) (lf 93467883945996) (lf 8523751535) (lf 8523751535))) (node (node (lf 10805715085) (lf 107212047613968) (lf 10805715085) (lf 10805715085)) (node (lf 99517816152213) (lf 109961363914776) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002143725928598) (lf 136353669906516) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104933028053) (lf 6272631656766815633428) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10330573028832560988180) (lf 1135006070465789987) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1126004372394033306) (lf 1135017065582231580) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1826975) (lf 950373881590972452) (lf 1826975) (lf 1826975)) (node (lf 68727732019261) (lf 1098971778305130538) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 10000375941) (lf 3522847) (lf 8707709970787567370278) (lf 10000375941)) (node (lf 15369412773) (lf 774698303697944592) (lf 15369412773) (lf 15369412773)) (node (lf 128107132035271) (lf 9150395803058917769260) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803301) (lf 104462731952136) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9887652997285959254020) (lf 3539297) (lf 134153036005436) (lf 9887652997285959254020)) (node (lf 4228177935) (lf 774702701744455704) (lf 4228177935) (lf 4228177935)) (node (lf 1008921229322158224) (lf 15033172032) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1080995317913796814) (lf 8560226075896518934540) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 7748434236364146507923) (lf 1080947480969371672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 9150666008041444212760) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272265) (lf 9372026966613175435342) (lf 15101272265) (lf 15101272265)) (node (lf 8121147507) (lf 6936804515414115024916) (lf 8121147507) (lf 8121147507))) (node (node (lf 7969822186296669536392) (lf 131948912050211) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16980091053) (lf 1135023662652096540) (lf 16980091053) (lf 16980091053)) (node (lf 942181) (lf 14966734898) (lf 942181) (lf 942181)) (node (lf 1139548161054703804) (lf 1098979474886524984) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 8560172049193664806954) (lf 13355835527)) (node (lf 1908901) (lf 9150296708473952649232) (lf 1908901) (lf 1908901)) (node (lf 15772278987) (lf 9150593961442522431532) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 6051198665889813790732) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080497671) (lf 3482023) (lf 130857453863016) (lf 2080497671)) (node (lf 11289920812058490978322) (lf 86871619387416) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 102762974726246480931749908) (lf 1080987063388209216) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194345) (lf 1062937482520002574) (lf 16175194345) (lf 16175194345))) (node (node (lf 83418980840616371454885892) (lf 123151745310748) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543129) (lf 1144001175226662940) (lf 4362543129) (lf 4362543129)) (node (lf 104576584825608356753915930) (lf 950357387037261832) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543863466164312) (lf 130851816718356) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10478164980977407000588) (lf 13826023502) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738356260921) (lf 810734798640676894) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990819) (lf 14966816828) (lf 1990819) (lf 1990819)) (node (lf 1148555359906676926) (lf 1071971071261786192) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 9731907717) (lf 3227973) (lf 9002857882564526833714) (lf 9731907717)) (node (lf 59926403964965) (lf 900799095143661584) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405666967695) (lf 9150485879449511854132) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429788193594314358828) (lf 6789140486433576091660) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 44531361898509) (lf 3219847) (lf 44531361898509) (lf 44531361898509)) (node (lf 33538930286613) (lf 98966247473176) (lf 33538930286613) (lf 33538930286613)) (node (lf 974871) (lf 139651399532616) (lf 974871) (lf 974871)) (node (lf 68727597867093) (lf 8781587005880947834894) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1677910035) (lf 1008913529518686238) (lf 1677910035) (lf 1677910035)) (node (lf 16845889725) (lf 1144013269854748700) (lf 16845889725) (lf 16845889725)) (node (lf 8389402717) (lf 14966423564) (lf 8389402717) (lf 8389402717)) (node (lf 8389615731) (lf 828753601639153702) (lf 8389615731) (lf 8389615731))) (node (node (lf 105014032031887) (lf 1144030866671910996) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377215173) (lf 1116979577060065310) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 6936615357632695353352) (lf 15638241445) (lf 15638241445)) (node (lf 3326217) (lf 8707628904894762926116) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p40139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bda8b4c4cd22d120f641e921b07cd495e2ce879307b61f8a92ac0e90911494e26684eca4a321d48e381eca49f1334274524d917a22ea925c65f0db2219a924c5852361491e297921f0b4d49160c2819ea4870784920c82b103d46be0e38181235e07aa889d113033d48fe1af83e4a47b064c20e851ea477162c3e051d18c7e474291cc35f07d148de2cb80d903dd48d627b85a6a46742048128f5105d606bc84852318e2a1c942f0522d8e9a1674388871d0f0e48b2917c14f23af13248eb522d8fb648ae35686b10bc148a62c890f91166244441a90f4a44f15240de51df8b2a477a912c9111165477e2d388b3122220d448791dea3fb16548fe51e18b0e4782902c5992409488e0e980e3040522761b2889ca3cb14a426491e4a44343e490fc3e5243b22ec90dc8bd10e9227626485290302054c0cf881d103e24444828835113a07ac2a884dca41b15f490652198a8a191c3bb51e7a3ce227290bc8b3242b2444487521381fa077a908c77d241f16543a383cb0f9948360a991eca417055c8f752098b2a1d1c1eb87cca3c30f448f052078a5e169a902c53b0b1216da901c7cd2403243c48891ff90da0f928fec57f236647ac48184f5120a22d42d351fb8e8e0f2c8f551f98e8e47aa8ecc59923b147de20c8458a24b44943d351f5920a240a8f9c907113e13728f8c8a1117a242c3d3489f91ea227a8f7c58523db132429184dd0c6a43e28f5c5950efa46cc3e691e99206479e4828912a3cb13740cf91e3913a241440f51e18b2a1df48d98903120a20dc48991df83d613fc3e651dd906a244445985a6a3b722744828836a3b315048e251d789ba227c47a882d03c1475630a87daa3a71e9c2d39125a24a240a8e8c74d0b3a18dc2f087910d5a1f6a8e7c4cd0e46473633385e0a3971be43d351c98e221c742f051c7917a20f2415c905105547162c585b6a38714743b951c18ec646fe45d88bd11f146f61e4910923770f948dcc835236f244443651b58b3a1d343ee51b38efa1e9a8d8c1c7221246be0f091ad906a244441451ab831a4412231c4630af11a5e2cc8696a3531d3439391a78a761dca119c035046546961b585350341188e050915e8c43188c310851ea34719ac35e51a1807e033a8bcc8f9104b22f441248678bf21a42157c2af22f1034630087c0819b033400380d0908b219c42251678c3e19ac8b3824ea33f14740df519d8c0e1cca8cdc65f0561452e2838509229521a646b8868a333185435e51978b1213b28cac5450c9a1dd28c9c0a704ed0ff61f683fca2f300fc06791790785464687880ce910722c4441518f883611628c6c7b70785462e3078630a31310740105187812e02fa8c2c3ed09ae0fea899c5390a3d23ae02384e702f11fc602391328ef31fc447547718ee214243bc518383b2075c010480391fe200a8c0c91111dd1f963f28002a2ff075c1cc47e78fce000a8bec6050d1d219e4768866a2f7080407751798f761ecc87848e9844e0114198824490ab14e4276482791fa21523fac7f5104d1efe3df85650f8d103e1f8840e8fd7235c474470d82621bb444087eb103623a4386836302b923563f888d4919f233c33e517787e6017c242861d084945d634691738cc2198c2bc5171844e1824378824500120b928b7c66504ed215e3f5885690032134400516d87e20124305840aa2d70fc4024860b081945a629d84ee909b23f44265167801e09da8b2c8d3100f22c44035163900a21fe476887e91a323448b0c8ed1089457e33582768d2f162429b85b48d271a4c2e38696a2bb20248adc911106903de30187bc81eb03d400780f6a2b345748ad9158a2bb456467c849d19e50f7e85883df21852aa653c8aa90e122ada8adc4a3092e344a8a9d15308624342872d0e521c1456654b8a9d092a2a42872d0e50d92439a8abc64f04be17e41585155815a15e28a9ce2f0eba393a8a8c0a90af1453e1f4914d91e623d4438514b8b3216c43ed8573090d452646f888aa28f166429f84b70b6945165f08bed0c562faa8a1c599099a14dc28f51418b3215042db51198b36446289fc0a10526031a224c449087a147a89ec66b0d7d19b63368276a2770e7489cc7970f2a178289bd10d041644d60e9802088b7106c20e824e88ab116c2838454a2670fc42738607081d199e33486670af144c622f85790cce123a897c547037d44b62a381c08c6b22d4319c905113916f631a85bd0c6544ae0e980aea25316040ef85a5224f20ac892c9051169448e1d2836707c14486230848e9edb096c7b6511f84b6399244ac59d0a3e1f542bc47f38fe6225288ec53f0b3212a488b85630b65446e1b7816d037d13e627f84f90f99446620c848ca22f10642cc84a9091144563c987de8d871e343e246c18d86173c3605113906a244440e51118a920702887c7cd072f20f445e8918838719bc2bc41b98386142c0dc4395872e15dc1ca510d83220744105510b8bf6193a884c597038e43fa883c6830d161782882c1d50409440e28c8509011e115a880c53506c61d8a87fc3c921e943f636686cb216543ee04481baa1f31644291857d0b4d43de87b835f06b631d287bcb1906b22c1a87ac18903d543ce2c884a50a5e16aa878c09f014615e2877c5db0b8e011412250ed82760b92875c21f04653a0e741802d005237da741ce83004a3872874c03f0191) (q (ReplayFast.packedGroup 6 0x16743ef42e5845a0b92876c22d21d908262cf82088407167c10151058b3e4412102c59f0409081e2cf82068fbb16743ee47e18b3a1f829dfc7872369486e3a8921aa21b167c88653bd831606ea105c59f04154eee0f4855b08d94ee620c84ad08b14ede2a293b58c8e1dba9d9d2b70ec54c1e2668729260d47563a991d4a7631ca438b922aa75f1a0495a47c78d0a1cac3e353ad837a07040b28072a447167c91151f38e1247ca9d5c5990a8a12d42dd53a18e124e828f9c4c90b0e0ecc8f953a99142242a9d3c59f078a46aa8f9c7a702ae47ca9d2c74d06e64e8e3b987770e2a474293dc59124f5222e46f84fb111610e2071c0e301ce0082969c5350b0e4b4a9d0c58707664d229cfc18d251d169e2c885a6a73b071c94c539b8e8a1d8a9ccc9030f4d4e5e0d091790ec94e5610781bca727071c93453918b32083c8d5538f8e821df42c383b30e024b743d3538d87aa4a4a9c5c597030207aa9c4c49f0da94e1e3908772a70b46dc1f453838282494a9c0c14103794dfe3c587890bc1222647a8888a66f4cdc3b853798d0a4de2410c82111ea21c41f2483390f220ca9bec3a10f814dee2c59290a6f31a042f05377831a083404581baa6eb0f1c1f453738b164ab29b8c329066a06f2487c9110b2a243c3e6536f8b3247128efd1df09ee13d4887536d8e424dae1b98770a52316641089290a4ab167c20c84ad24a94da63a28764a51b14f494644db8992136a274c4e907fe1a429b3c3a5029a4c5a9b2c12b04294d8e0a685850e0a47929b0c5990b6e16cc9afc4bb04294d762c2935b829e4792967c597259d4d6627f8764a6af20ac4375355882610e29a9c88d10114d4636b88f311ea236a9a7c14124ff14ec93f534d87924cea8ebc58523ad4d2e3bb86190a3d4d260ab91d6a3bb16040e391dca68b4d143b753478e9a1dca8eec59723ba43fa9a2c6d906f21efa9a1c15703c14d0617d82f503c14cfe2cb92cd21fd1fb600188b10fd94cf64598835922220d4884533b8b02071c93bc59724ed4a36396928ca2bf08ac8af53398302067a276c4cd0b1a13b299bc6d90f7d43d62cb83d721e94cd6264814109b94cc62c081c70b2e4cc4999c8b3122220d494cc59725314cc629685a6a4b7106492d48a1917a2282409c87910254cbe936880c911b2444446532b8f1a0ef439087c0a2df16543a0932a834708ac8b7419b834613dc0cd532d8b164b1e2cc820f258d4cae34f86d50fa2485446c53298ede486c8e8532790ba21b2992c55d0a9e0782991c19f264349b4438527f899a49fa98fc4f709ea0d5298ec4c90a4e055c382858509b94c6e43b83eaa40f16442c088bb240d4c660c29317833e4c5641088f5262721c41f5531187960f92987c591252a4874891530d8b224a5445dc8bb117a21d41f548dd91be23728e1c50b23854c2e3a786370edd4c2628f876f0c8e109297fc59125fd4c1e1ff84e890ab13342c6872d10a94c161e783e8a6070dcc39087bf26061dca93fc71f24fd4a76294929ca51b13342c6928ca60306342cf820d040607040de80e326014c0e342868124d54c060b18072a5ff4ac494a52fd90da0fa297dc91710a7237c42952f9829e0782933c59724cd4bde266928ca5eb1d043be83cf24054b763b18903a5ba240a928c59701b249441f352f3a3ea21ba943c587029a4a1c920819ea21f165488752e18a6a4b82978c5350b0e13240a786ff09ba4bbe95f8762a407165490152ed8df21f02969c4c9029e4b4a975c16f02ce0082974c6f90f7d4b9e0b28020a5cb1c5c2f051c18a5a43e438291c0a5c70e941f252938b2215fc3be9292a5c3067c8bc8762a5bf055c2c2870523ad4b7648288f0a5b720c445e890aa5b316140a7818123c9443e88781eaa54b167495252d78aca159c1cc52d589924b4e37f84dca5a3161c29a86ff245d4b3e0f592cda3720fa2965c599258d4b2623f80f4a58f150c2db52c5a36e0f9a961c08b22594b062cc9290a57f18cc478407380fa01cc01052bd8e0a1d8a95dc74123d5474e2c8852d0afe474a8c0d18106a12176488885ca57323c43b15181a302217295bd21511dd229648888a50a014ad63a887530bc14ace16b8350a56348741f452af8aba4822276c53d09d94ab62cc84b50a7e16ca955c2f11ed121de43c8876a553245c449c8df11254a9e0a786ff23c94a963c387dca547019c0d052a18e5a16343e0529f878e0f9294dc1c70b2e4a6a94ec14f033d49a62cb83d724d14a6e2c085a71166244441a929987a643d294bc7010ec54a5629685810b4d4a4e3e692170b4d4a4625d85b8a51f167c1ed9104a51b05b4276528b8a6218ac3b245a38a56127c2d1528989661232943c14d07660782942c06703394a0e340878b0f7949a63be926921e94a0629584a10b4949fe2c684eca4fb2444487920ea4f71604903523590da21d448888bd106a22ec91a81eaa4f31a7c36a5197899a465a93bd207030222fc0f5883f90f220fa93ac30b201949ce41c835110bf23d442f52718b0214bc903819f24df22dc936c8f5104149ae3a7874b0bc149a61cb9208a4cf46ec0f55265920a240c3d452638efa0eb492e52618b161e343e0525f90da21d448888bd106a22ec0f585510b4d49761e59201241d46de8db890ea48f16542c09246a4b71ad42435225a44a20d292cc7910f1e178290dc4d10f1e) (ReplayFast.packedGroup 6 0x63ca4a53af8d0a4ebaa5dc5090a3a06eaa5cc043081152de2a48375296252d628e81bca967181c20654b18a9219241ba8776a95f19241ba8770a81b503426e54ad80ba093aa55c75d1f7552a63c683bd0f89233e45588cea94f1d343bb53a38e9a4e8aa52d2250b49528e04481b8a9431e1ca4fc74d0fb5527604481c0a937141c28d81bea9331d1ca0054978c861782a4ac54906ea06fa39dc4130e75524e305840ea92314740e0548f912622e2a46c18d0381522e27e846ca913156c0f454878832130aa42d215111a1df434e87cb09f611c2a41c65f0d2149c629b9270a5a7061496954818a7e12d42dd547f87ee1be4927547d80ce50923acc1850eb151ee3248770a8f34bbc26e54778086102a3f7c595030a1d1c3f789190f9551d623592a90f9551ce93691ae8197027406554718c920dc43b8546f8826036ca3691aea79f4f3c26e546d911210e23fac7f5253951ae3268643081551a63c687bca2f318ac8bc54538efa1d04a29546787b6517aa32c09128c700440b854618e4e0dc43b9545f8f261f72a2ec8931075516e0a991e4a8b31e342bc53358df24cd2a2bc369033e515627f8762a8a71a743e554518b1616caa27c03f018d513644692152891512e98e870525dd512623594478ab21f2aa22c55d0f99510e2008452a883456c90a92afa55e43d2a1fc45f0d5e121a9c7c53506d24e3aa1ec77d28771d043e54393872615e28bcd42522f24da2a1cc14f06c64ae2a1bc01702e11fd63fa891aa86b029c8af51af907222448d75433a84a45e4880443789fa10daa18c0370196003c048542f8ce61b4aa16c7410f9950ae35587d0a7071be49c154298cce120c232536986c64da2a13c419091150960c283630341508e3a09292a843104c236541f807a1022a0ec09d019d506e8e381eea83315042d954178a0e16caa0ac1d50415504e2be86ff21f218d426c54118b02169c0e3940f9166456c0f453b9811a151432693b8a81b18cc45a85a6a81715f438293e2a81311c495487ce91c3136c31988b50b491fce3f988e0a7f74fec3f1540786c6067aa02c1910041500e3a094018efa1f329ffc1d504054ff699287a6a7f71a6423853f98a5e16aa9fbc5450c9a4e969d28456a7eb241c3d353f38c66205421484daa7e3189c3ba53ef8c0e102a9f6d2bf09b14fae2098470a7d3162c2dc473b8d4211c239ac73b0b921cd295cc5290dfe160c26e91e50c6613fc95c53e78a8216ea9f2c55b08d94f8e2d2863509b94f860c8813ea7bf187c12753dd8f0e1f7a9edc7ed11514f669c591c712324f5e34f87d08eb30d8c94e45018eb214029eac53f0b654f4e21588a4a7a317f42055359a4da22b429a935925394b4e29a814f25a64f3e8f1819ca7774eec3af53cd8b1214dc2d953cb8fca205a9e4c6ff22014f1e024860b04894eee27d8434a7631e1c3ed53ada7621f6a9d2c5190ee94d9e927925302de102a9a4c64d0ee14c4628c8776a52b011c20552898d3e0f543e848638fca218a3f3c3c5277d0516013814500d61f9c3fc5281883211428f6c53b23d949c62c485b6a4bf00f492dc603081548f601c803d09d5016602c851ea46b1a84369522f8df2050427751ed8b1216ca8f0c7470f95473e38991cea35f164c9dd51678a7a4eb2274c4cd09d144de1b29366a26315249d251298b0a4d2288dc59124e124462c8925e920b165c8d748ff8b0a48ba47ec59124691c36177870c91eb167c89b48f38b2244a2476c57d23d922762cb889c91cf0eb48f048df86c24c4246bc59b22612336255925a918b166c94448c38b224a02119c5f7046523062c89294917b167c91e48b18456459a43cc53d223507b62cb81ec8b5716442d542df844a0b7a137c22304dd0fe61f683f887f70fb41fd4237843e08da236c59308d9137626484dc89b3132426c44df8992137a2d4c5910b511f362ca87cc83e3165c0f841e98b2e07a20f7c59703dd1f3e2ca87ce8f9716543e547d38b2a1f4a239c59308e511c62c9847088d7164c235446f8b2611ba11ac21f046908c610f8230826b21e409a47ef917a1fba408c8bd102120c645e88308ff723b43fd47e791fe1f9a457c8ff11cd21f647f887c903323fc40c484391fe210a407c8df101d205647a8814915b23d4479485b920a216a453c911114d2146488885090d721ac466488590d622123fec8b10ff9219646b88649037235c40d48ab91fa22aa3f2c8fd0fc9170e46185c2915723042e148a9918a170a2afc8af0abd229e456855e8a0322ac2804815914e14023f7c8a90a0104d640a813480071fbc00147e98fd2000a2d1c5910b454f160c481eb8b2e07aa9e1c52f0b4b16442d2413d827a0b929e0c18d04091f462ca87d0a2031d1488050ff8b2e43fa983c58d260d47562ce91d4a6ef151c9bb51ab8b3e46aa8e2c59d2389464e11591928c4708ac3115171864245c222dc22908b519b6115866ca22b167488a51218b364482122c2270489101e1f88406881b0fc420646f789a21bda09fc4d3027d093e114824e8b7316642dc45b78b3216da2dac5990b6916ce2cc85b289e3133427844eb899a13aa277c4cd09dd11961fa846488130fc4204440b87e2102a244c59b091116ee2cc85ba884b0fcc2124277845609da245c59b0915121e2cd8486891b166c246448f8b36123a3f1c59d0fc51f6e2ce87da8fbf))) (q (ReplayFast.packedGroup 6 0x3dc927560185f23d82ab5ce7920973fb41428fa09feb0bac7bc4ea1aad61d92748c077004139f67488e7d04fe09f47504e7da0120a1473e4e91a0963fd41458e90abff005c0bc40c7a1e244d406355fdabfa57fc80583071e4157fe18283031e7557f683d8f33061e400a96fc52725bd57ee01f8178a95b002c00692b483cb187ca5641dd83ba15440f255f99462129459455f78b1a1a1439487bcabeb11bc2a685a4abe71f7c3f0875324b157c63259552abdf03b40758020abdb010caf5c09d019157a63a28becabcf011402484eaabcb174c2ec86beabc7171c35f55e1849e1d4c30f87e2abbf0f14ae7c6992229557e0c487450a5a0f5caaf93cbaa3e169a1f7c3d302bf009c9c581ef0aae071c0e781cd009e20540af83ef2795038e3e180e30f810d4e456926d2b9d0896110822506a5577646e86d2abb70ed40f155d98afe16921cac22d04560e52aebc83b112620e42cb80db08262054aeac55308d9574e29a819ea2f314d48bc55cf8a6a573c88055d18ab211aaae7d383033d572e29b85892b921bc487695caaab31d14aac55c7a49e571c92955cda20e1f0aae5c7330c0e13aaae4d253249e04ecae3c04702e157162b28567073554261eb950921e94ade3be8763256e1f2a310c621049d570e2308020ab831234245851b0aea082aadfc66308c956b629c8458a75b173c3275135807e010c275407fab5a01fa071c787275e4eb203fc0e32b5a08241038193226901d603f807500410ab602082acab7b027407955bb8c5e56e6435884aab6f071c99990f8aa1706240e383d72a1607aaadac1d5040d56ce8ad939cab63142c28d8456a37f44048df927aaaf7175c39b5575811a55d27b3cf672af60bdc1798f6a9ecf3c3c7d283091ecd56be3a39292ab5b07440c88204ab571c24476540d8afa5032ad4c2f506a1569ea7383f8a7c307449f04003816a000aad2c62f00d6568e3fe88caab4311fc261559f829a54e2acec1571e39566e37c92e0a897149ca2555998d121f0aacbc1c70a6a05341e99112a3cb054c8f254cf8a7e533aacac78d0731564e34e87d0ab230364083540583265012ac7c14f0a52071c889558d8a7e12dc22c52ef8dfe4bbaac5c4b7011a14fc22c55898a7e12dc2dd5587994a18ac6415585829e3c729adc585030a4d6aac1c1c72715560634487bea8fb14d4a3e52efa5de1362a94c1532a5155fe2eb8690aafb0384a95d52b03e155ee78982f11e1147962c191e4a3e347c426e557981f212c40775577a2c22012abac64b09721152ab9c0452ae31824122516f8c5645baaa0d541033d444e0c091132715559e023840eaacb153c2d352178fa2485c2d2444d83120614573443f889a10fc28f46198c32185c28f555d8afa137293ad55d2aca49d4840556585ea0be4812555da06e557485f5561aac2559aaa1d5430b495586ab082f52ac90ab630282ad0489559e7e695671f594ea69d491b2aadf1c1453d556d8e024ece3be93b30f9955ae8df85a4aad314d4456926d0eca13fc0cf54f18a6a53c2a94c5832a51559e1788f76aacb0c2c7b35561aac23e92ab1c4af0b71558617c8f6a853b0a740d1555f8aa2153c887555d85e24222aadc5270dfe160ca3c5559830a4b82aabc53f0b6d55562188fdaa5e31d149785553883212ac22c5551894a16a2479c52d11e5553e1e4818912220f92a78c57f0e0253c42d3554d86b64a1aaa5c7dd0fbe1d449d7922b2a931cac3df5523829a548aa7ec18929f9551e41581e2aa8b49b494e5543921e22ca31ac635263905ee0a78f4882eb05ec0048174a237053c88d5541a4da22dc87c553fa91e11c2a9ec6ff0ec554ee2a2864708a154a60c287092a5154e60c2911aa7b30d5ca3d53cf8e820f649ec52138302071c294814f0b0a4f3c26e889b1146456c419921303d154de87a91c712320f5c3a393d6a3b707ac8ed84dcaa6b47d43d347ed838e49a4629469b8fda1a6a001c0b3000554ce0538020aa6301ec0104003800622141fc48a98efa47ca34dc69b115154be21488a4a2fb19948be552d838e4a648ad88b324f554aea2e8470aa530d6c8f255278ac616caa92c1532a470d6c0cf5521814209daa8fd441116554761a8885d1039546e3728770aa3312846225517807a103aa8ac3f50af1544e07081e8aa23493487c523787b248daa87c57d0b49543635a8486aa17489487c5509872e1f42a79c7770f861c74388861529e5541e3218770aa0b1bfca19550381b204229c6c7472719540630a9258a9ff1474105517980ce45e2a7ec3d3246d53ee8ad93c4a9f319bc0568276a55f245495754f780820912a7ac7410ec518f631e86450bc153ce32f85e0a9e346fc88054ef9152220c1fc54ed8f260e62a44c0db291211baa75c64d0eed53a606d81e8a9cf221442554e58d721adc2f054e3a4a6493c3de816b24b5538601094df83a603ac10150f5838e43d2a42c69d0efa4854a4287cf01a60f1410454dd838e07aaa24c891122a5122a63c8ad111220543b2843902fa0d5ca6354db86de0702a45d48b03d153662c5932aa9af03640f654d58bf6442ca69c5d10e6553463038406a99f192c25a8458a99b530489385a6a99749342d354c98a321162a63c0650381531620c8486a7370d749cd54c3916a4ff641591f527f94eee4568889277553060e381e0a97f49342d454bd80ee) (q (ReplayFast.packedGroup 6 0xe9c1f2926710de1574b80d1f52dff0e9c38087a6adfb0f3c9c29402adf70624b7952f387c64bcc3d256f98e821a7cb3ec3cf2cf95bde002800701dd5bd629f84a923ed5bce06c83cd259b4b340f75351a6a21d92993c3e9264e0d42b75c1810e820f44b7596e7a2b64854b7356f187460faab77c3c906d6453c88056ed87a2499c2ae9202add70dac43683e506d614d4477881d0ec60c34b4d56e98e820f441f492cf10da1574487463d8c7a54c629f84a90832114422c803d2a615b9e1e8942d0aba4e2ab72c53506d61d929cbc535272d5b8eb7187010dfe31bab71cc770e0a336a836d04d0eba41b2062c3f3099e147a061c0c3018a00829dec53d02ca4ef29f6c52727d95b86170813eadbf140c28881ba827f062c09f54b58a1252d2b6ec18f00c55b6e84f8f4909ae425295ec45908a625662fe840e92af151c04781ba90af149c95e45c392ae2564010407182da5b62037c8570b850006037800100e11d863b084f50ecd4fb69f68766adb30dbca5156d78e820f448f55427895a509ab6ac75105c95b4e29f84a90b695b462ca9215114a1554a1656b9896216d4283850b091215d410156438516590a95bc741256d479638491e4aa470614a9154338a6a50caa05c52d28155a7e1e69250ac7b1994b4f500799e6401aa60c4992c794a263a39288a7c715f49f154138a46504a9b4c53526d1509629a9424a8c314eca3044cb8b02530209ac4cb0269239e0e388e6a92f1674b5c50118c0e525a030c061202144ae230912a8533028414c48cd8a824d1a119c59d1199087e10f82328deb1bcc2eb85d10d7e1bd43f148e18a4615f447056938a6e5a4aab9c3372ae55b3e2c59418a60f14e498356cd8f1a0ef495056cb85c6486a953c587254d5b261b091bcad8f149c8f956c58d3a57443e754cd82ae53328efc77d07a2477ab61c83d03d9570e246848b0842570ab60c5a3093e22e446e86d6ad7f1d4c3a8925924561f7a899c4cd226511ae249841308d550a62bc80a928514b763a092dd236547ce9d0855d23e55af60338108ad7708340c681c1244601caa66c57d0a465332b5cc4cf07e615243a6851ead6f1c843df51f18e1247c2b5ac5370b12493ab58c3f50bb20fcc2e984b12d615ace1f885dd0b9614f4275924f02da1ccab58c6bd090d5abeafe8f4705d63caab56c6bd091d3ac62bb87c29d373ac474d56ab8f9a13fc0f5422f845e3a041448e88ad530e342bc56a78f1a1f0a8edc58523b55a964ef849313ad5a8e259950d87ea0fcca86553b87e20fcca9d56a18a7613aa8edc157038e476a924c3a524915a7e14a8690a493055c924569d8e4215241b99346ad370dacae9569987765a5e11c833a81cb03942308488ad2b58ec34686610fb51eae41591f5264a1eaa940c4ab25015a4e2c484eaad2302dc5eb549789ce103247fc63b292d1eb629488fe8f4b1e942a787acad1f19e4369568d8a864712b45c581279559760e3965caa3f547c2d452778a9e157493b568980865a1e301840ead0b019408556838b36167c002800701f15a061278268acff08b4115839c853b028414e567d87d246dc3e8567b92220fa2b3cc8bb21f136c66d8827d1afd59de08b80f4aceb1bb416f4deb851637aa034c8490ffa01a2b39c7fd109159c62e78690a72f06049cb566f85c61bdab36c6510cf959ae14d839cacd30e5c3e956678a5632c2b32c6ed0e15598eabb80b8acc316642cf8218acbf160429593caacbb1df48ef565b87ba0e62b2cc0fb01e9595e2cd859d0d815956306862eaca703ec0644de3aca6378c2ce859f07b9594e2ce859f2ca30f541e983c71805593e2cd859d0db21b02b26c1bf042d592e3bb87730c6e48c2a87c5232a1d59263a3852325250d3e2a48776869b0d3c27f834c817700bc1fc91630175591e01490eaac8b199414a9192ac8717c4b2088d191a219f2addc60d0bd656ecb20c02d21d558fe44287fe9e6758fc7998309200558fe17982f11e4557ae35587cea0ef104c249846c9a1314b42958d08a02314749ef87da9e831bc41724f279e4e3d0480882f720ed41e601b810d2bd5401e67c84931a253c9e7938f370606401a793c2eb05da3c9a804d07906060bb48045079a0260bdc83c563d892a33da679c499093e33cab1dc65f0d1958e678e8f7906063f02b1bcf59205a0c0c84c56358a76163438f924eac671acc20f8486a25703ac89553a58a8a4e92b18c5f90c021dbab17c52b09261692b16c139014a0082b15c52b2bb158a629585aaa89b14ac20984930d5616aca2688b2ac4f0174af056258a6218ac9dd407d8a7a01f40b581baac47487c2d356218c861dd2225c03d0bfa112c205561f8cca181414d869085330a6402080ceac3b1b74348561b8b1a103ab0cc00b0032033ab0bc6030c0e1efab0ac609065a1cdab03c0090191580e0d68268a0af415c8008e9f050e416a82bcfff050209ec7454fffac0e4092758ceb1203609f47564eb1850209ec7424e9ba0a63a5c1438ffa9d2b39e41438f789d033a6c7588e9504fe3a02758c2852c053a6e758901f04fa415a744ce8905020a1c7ff4e899d3609ec7445613850a42b2b08c007002e05cab07c1f5014a03bab06d2d70f854f8e29193e2ac17419c82182b51e01582640988beac0f3adc13e905aac0b39a413d8e64ac070a2c7fc5547aa8e20da07bc58d0e52) (ReplayFast.packedGroup 6 0x14c66253c9912e20fc0f4419f87de071c029819f25a20ed4bf2419f80a632f4938819f00a632fa4a4c5190a12192ca6943ef80a62e0a0cfd52d00a62e3c1b185352f5222dc93688ad1166456c02989490302165c0cf81a129e24f243a283eeafcb0b3462157e38a5a5ea4ad988b2afc35f8447c51e7a806479cba457e1a49a5ebaa95c6a12a5505662c18158aa7b149ca9e57df87ce4d5c0f157dd87ba3ecabedc02904695ee6ab2942cadc3075cb70405386c2014ab79c54d03c5547604181690371014e029933d838e4cfa455c8ab11c9014e0298baca38f4cf4460488b911607b2029d6c92f725f6c0cb951d238e0b9c0298bbb06c2471ca8e97db2f72062403896f3149145968b2867cafb75474b648ba7158e5f66296836b03020f24b3d57d58a5a0d841e481892cf55e861ee8fd2aab7150cbd0551daa3a065c8e382e72faa5b24029c6ff0b06149c26485970e8a0d841e481892efe4bbcaad88ef07da00cc8ad885d114a43fc0f7822500a55f5e1dd8fceafab49c4b648ba4afa70dbc7e057d18a4e5f3e37f977eaf9b071c1d6969eaf9703d477057c98d421fca11bc5f7046d5f1e05b81e2addf19e43d2551dad922b1ca8e8ba50dfe5bbaa8ec36b030214dc2c483c906a65472be2c05d01dd5f0e89a80c8af83100491e91352bce012a41ec83d03d55efe3f486b5095e158c2b284870a321f6abd7c52d2f515d262c19748aadb0d9c1e8956ca38f471cbd78c8caf7b0dac88957bb91fa0f9abdcc52d2f4a5ea2bd7d1c72d922ddabd6c4b70d2d475e2a185b4a38f5c0c8eb91c72f59218617a8745031221828e3c3671a5214b43a283c903125e7c17a886186a2218492691c72f5d5edebbf97b5a29a0f92bd6d70323ae0d9cbd683a5178e14b4bd9d77f11de23e48ad924d2f5f43fc2a885a6af5b0f341f28871115a5154694852d12215ea62bf85a6a59b21c44568760a3af5eb4bd7970306ce475c2a186970b125ea425b84a91542345c06d92cc8fe71b543f98470af53124467e97a917595ec61e692cea3af34848eb8bacaf5f5c0c1b397ad0a8634bcbd096fb15415eb6b81836723022cb2b81c3cd2e055eae98d88faae070e9c380836707ca21c445694552e061544933545589ee5152989c435262511ee23d851ea33b13ac8ce92529213237448457a986c2442441c84358c5614c4456843509f64a2abd3c1c72d3d5e9645f88772f470d84bb057a1897616ea99fc3c9267d475e293870523ad5b261d696c8a3af071c0ab83a523ad5e7e29683612a9d5e761ae8c78a59b0f240c492ccaf330f44bcc5753831e5d4a8aad1550af15e6e04795f0af331d04b7484f7229d5e5e0c496e8af2b1b743ed57938c06101a841d0831ea60bdc81357918e561c642f052fba5f60b22bc7c45f25695e3625793ccaf1714fc25485b2a29f453c3b151558f2645541cd97898cde1192bc3c3612df55e161bb8eeea32f14dc8cb57838a7e10642548452af030dacbb8c1812de546261f99188aec30f341f456ed8856205264bc701192d533e20894cea8ff4dfcbb848038e825bb23b3c8030ff110d645688890ece51fc21a570186d614d43a083d12ec14e5e3138268a3e35c04478488ba2ba041a411d3971116208a3f4c6b5095e558c8a585b2839b48ac3ed415982a647c2029c053039a073c3f4881b02b15dfe3a283610ec5057e2fc864e828b05140af577d82825a6abbdc6ff0f4d4996437855d24c95de61ee839aaeef0f64a0155d3a4da547643883e8a3030f240c0977523020f92970c72924a546063a2818123020c3417a951d2ba546063a281812202460497057758e8a14d4436887110ba22b4936835122020bec0cf57738f0e5662bb8c7c30f821c5c88354d3811a11622efc5cd0bbe1cca79fc5c529a53cce799900f20ea0bdc79f576f849e107c30f848eae871714ba147558ba617743aa80c4aedb18643274c978dfe325ab56c5d307e617641fa96aca8f3149ca3c576b852a1a4a8c0c2f323015da602a80ee9b7f36a46c982f71b7d524e0249492aecf1b6c3ed5765ac2e101a997d32f02115d8e300963caec31d8c477915b242a51149c5575f808a5c92baec23906815d6e2e685db0d215d6629b919727de5a4ababc447247a102abaad21525115d4e20e9132aaff1724abf575185e641f2ba7c62b21a95d16ba286030af21e5c34653d1888a4f42ba6c60b11d15d2e09d831705c95d2629392d4ae8f11e42bc57458c06198c34657438b9e1a32ba0c7a121b95cfe20e807b08ad5cf62588464ae77171c2eb8732ae73036c2365735ae6a3eeab9bc5c70bae1cc2b9acf1903323852b99c2a30d255cc6303972f8086103ab95d72b2e3d3ce61758f388a0b14142bc57118de25c42b96c6010c0613c2b95c5c90bae1a32b94c41d08b15c9e29c95f0ae4b181412257238e8a0d8c970c18925c15c86138839aaadb1d04ab6571f8c021cc2037c35106aa0b7c309806ea55f20e4957433d86c61d14456885f22020d4437c82d706795c763c387c2ae37166c20c9132ae331cd47a35717a162419c14190d6ae2b1ad43c387db275e1f0aa43c457290e1152ab3c6032acd5c4e20c80e4ae23182439942c5858a041ab87c48b091e106426351558b3a1e4c8aa839aaaf7171cabd44e98a7213a2b86c55d03d95c2e91e81baae131b54b83c8dd10e55c1631594c6ae07)))) (q (q (ReplayFast.packedGroup 6 0x477e2bf91deabaf125caeb55058a4e5412aa6c1852a994eee29893baae1b0c843788738a46f0f6491b53118a0e4c42887c189221d48de8ad970d246d517606d849b307216ac2a8854d09e607b4a2e9738b08313dc9e4570d81b25c32c1fc5510b514f2606d93c908dd60f624d93e4b0771284b145839893616a49f288b2b06f0384a4758358aae2292c19c8ff04d1553e1ac954eaacb499c1f2855d2a6b54d443749118c921dda487c90f10d913e61e8886d10ea244490a924d2aca13e2c18c77d074e60be1ac925ca46f48548ad83d909f248dac16c74f0eed60ae45985a8b05353f4c13d2250b5160960228244b04755ccbaf87c4b0431e8c18087a8b03f1df43d4581d89a61344172581b87560f9a455c8ab0e155b163e884fb2d8960663a686490edd57ae0708c92a837506caf5551d8a5e0d7caa7541b92320384a0d5449a892547465a5449893e5122887c747221d605e33c87a8a97f52fc48c581587b257aac09c01500360fcc0778488b02318fc3b853e5911a456c06d81ef03da13f49f2580f830207bac06c08f3009602e1b1835d15f560261b3836b15fd425684a843121355fc61b797f0b00f0dbc047864b30095c4e2569712b00b151cad881beb00708e462a5515899e5452c00c4a50b5532be53f849b195d5feebfd8a7f094a32d2bffd00120660a1474557fd8942124c54157fb8942127c5445153a2a64382bfcc4d10e6d2a16546928d15095fde40d8880afeb15f426c529786ce4a5abf9c3ab07d55fc6047912ea91722348ad855d0ab2522abf7c0e1154d566e0a0959aafb321f4464548981b6522427e8470afa71bfc3af548f8fb61f7434c83c52bea07b42a8855b0b4a523c23757b38aa21692bb0c0db291557d641d915b112622ccafa570588d6333295fc705263a4afc3b056dd893e4cce0e3858126661692a8ec49f2db9512624c8cae81870dbca8e40618a02030c03085972f665f4cbb08531197e32f42c585432d1a340c2da84c9198e330424884b10e8232ec209869d2e0a5122bb0c0c300c25d842c597d8afa75ecc28080c300c2163429e97d32fde32fcb468d030d2e0d746638cc1092212c41eb84351976224448a84132d895fbe03080c30b1a5d84becd14719595f4e9468c6a8c6b18d487c57c1872e07c2bdcc6f92735449e89384caa9231424a4857b3a6625bb2bb0d6ed01864cc465f53cf829e13729b1c18106d24d8a9c5c00b003a05c2280c0c3161e0184bb08d032dda071c0618501198e4f3c66045018a6a0604030858b228e071c0618597039e49c42dc8d95078a12c49c58837107220fc319926d195a32f465d8585029e4a74209850109b95d860619761161d5d761e0975caf4b1e1cafb96beaec35bb4061952d197d53d637c94f4addb030c5c156e7a4a613c429c916cad7f5afc3ee56e1893e32b2b6ec4931999585613f8f94a997480c9f7cc4707c9442e6cc857882bf47540af910b0f79030e43480c2a023011c80840c385a6030c1e6836107d221c44568ba90e8a4a2a9c4c49f0b554696315938896f313ac9f7925290c3532c43a47f3882612543f9455586d6060429885970e825b9c1e8910f11de20749c585550eca4694b768838818721a406180610b16451c5c940df82c65b82061c8692faa018406f886106c20f243a2818912ba2584045933916f25d84436887122b6217445681ef06aa215c06980e1048e2eec5d9858d277a4b3c2568419025a0394b6e80c3019d4ce61b097d2a58314b496052ed83120f240f752cf8a8e05acbe0486190c221a45cc52c190da21d490a924d2f712dd63a091c090c32184bd292c090c3037c030928d10c2471c5ba52c1a1f233d28c0c36f04d1311e437882b26490ee691288c081bf018406f83b9188d34161b096f89a07162c9604c478b16451c5628869838e06241b097b087731d5c1b5895f00c21e341b585350302037c2c591470eae0ef41dc83cd10d2071c88992670282053c1d4895b1a0a311cb7c95991a0521a62c58ba125da5c021dcc3bd05ce1e342c591470f3247140e792710b723f047e787c10f8614241e2976509761cac38c832f2c2a1f6c7ed8f1d1ef2197c01985f7046a1a44423884904f221a444183b92b1e0fea4afc3771f81256e3969196839f471428492a4828b1be48cb40dfaf662c9cbd980df06d60f340c092cf038e46045bc40df85ce5ecc1b58535030203ec2cb83cd259e0fa40e781c710da21c44ad895f22b649b40f7933903421d1406f8144af675f64bd297ee90c30d9c29683c92a9e2184bd957ef91822b1abf6cb7f02a62f02bf5c1812f615e76b0b840e80c3014c0308cc4ab1b15943ee52d58d823fba0cfc3d903d901860cf80530b2e018496a8b0f197a150c26486ff0a4e5624656955b198218ac0c487450ebe23bc8ad88a50822104c65d84b10b6a158c1e984891706034c0e381f0a93b4b0c28d958ca5ab49c4030c053197e01840cf80530a5a15fca4e8b83197a47ccbd48c6b116a18cc96a81412db152760298b0e87df4ef401040718fb65b2c915406180a60fbc0388cbf038e067c029852d2f5222cc8ad8b0f0a7a5a2c9e297eb068e0d5cbce8f8f0f260184a4e57eb8a5a5ea445b8745115a1d8cbf4c70118d55f9e3018601249d01c60cf80532fce01c458a57e7afc60fbabe4c701273553c624a94d388260384be4419f833e) (q (ReplayFast.packedGroup 6 0x6372ca2c6f924c1650e3909470b283487c93d593f8a5e49ec45b926d2a4564f60a09196a4c30ef4930593b86c24972c9cc3c528bd027e04f80c898430d6494f4be798422f9ac9bc22d04560e7ac9ac1bb04c606f2c99c267037164c63848d1e97cf2f9c5f7556f815203ca610d56f18661c24610556f8e021c146115163a2c602fa5f3c6ff17cd2aa6554956f15315f6eb718ced19b21c2463a45f58bea5f6ac97c66708ee1192ab7c6ff2add64b63a08856ae8f1a7c3558c5683ff07fcba35251838e494287ec77d075a480a3e3c3bd0f8d42e60c29523029a0e9440e881f114a20ac2ab854b03c142d696083e6a15f42bc87e90ab0d9242b2857d0af216a1b3c85c592b8a5206040e38157120a444c18091dab25346b49a1478f8dbe1e3aba0d74121c141d685f875d216d400e185900285eb0bd483d4085810a0bbc1829004810b403c17c907480f301e404297218042460cb9055498d0a5522c93c6af298964961d2992386b246f29a1c5852685522624e9488b24308349cf591f8a921d340c6859f041e4b2c2b085650ace147ca4f917704056476107900ab23715241ba94eab2330e942c091b0acef07f4b3b5917804e179c21884d707f66456bec8630836f06dc0d5851ea75f17c41459640a45b162c91647c78f0e162cc3e87c30f8e1c649d781ccb22714bc94958178b0e0ed4c0b591182ea3d42c87c74b21d955f6209957cb21b4ebc36e93b0b2170f2c1b092fea607152498152e386b24b8ac84d27b320f5d54459567b8a5e0d7cb3d590587b64efac81c3a131ed61e63449878a84714b4a1159018a5663fe43083e688e713ec23958fd838e0eb441e522da45a5b3ac7dc20f273d63e61d698f786c24a7ac7ac3ad31e71df4c6c58f186c24dd2b16d4290fc5082610785432c5a0822c77c36b2df163b61b2814d074a63ae3a398e98796532abb3c74d28cd48b63c3874d2ece48b43de58e7878e0f848dc98c4b1cb1d34c30478fa3a21e3ca4f562dac5a0812c71c8bf31c321dc9ba58df86ea4652c6ec373244d636ec4388b2a88b0e9cc22513ba27609cc91844f990da13e447e921509ea511230bc7c10ee21dcc30b937ea80f0614a0358d986be4972c6bc74106d6480ac6ac58b31a71a249e2c78d077e1f0a8ddc35923764f1291ed23d16f163462c4923d2eb1633e2fc8770a9df0fb4a7758cd8e9a1f8283fc42f07f1408e2228406a017150c2dd4f4f84f21a42253c6cb08d2129a79dc12301993cae04b8e898cae09ba740cf2b1d023a2418582f11e753cae7958f4f20460bec8024f4f85e60c348054f2b9e423c9417a8f2a9d133a0479a82f91e9d3a06187830905ee41fa73dce811d120a341418e7a82bb04c40ae40318bea0c3c0188234b19717ac11a58c9abda41e4229524586be4912c63c2112b11631607098c3831207bac60c4b727a962fe10992caa54714cc95158bd82825572c5dc0552b7962e60e88202b0cf12c4c3358b7831e08340738202b16b0f4491b92fcafef0574bfb83fcb16762cc18182f720f962ce7a482eb1e7962c678e82f71f5d62bec5798b11e5a0bcc80658b186120bc479e58afa04a3d4417b9080b15b38ec21890a8b1570c8c87658a98bf61da439958a788be123ac52c011002e03cac51c57d0b022e92a07c1c7281e16a2c50c1c72451627e2c38d289d4314b4750589d8a5a5042c4dc211228d5826b048106a397472c8cb589987b60754a2f91150a3a50d410558978bd210c4000963fac7e0fe2b16c1c1037a015401c962cae17134c2668178abef14f40b5970aa5cb1634afb92e50f796256027802501fa01aac49c5e50c1e10cc367862eb123126cc21588fa63a055c451883303b9623602a80913117001c079515587b607543c9859d22a953fea1494fe887313dc27e8438ac4f07543c99257286a0e6a0c9d5e12c4e064c10552f78a7a4bda83dd88b201641fc17e907ab117622c81182eb211d622e17482f12029243e3be83d1038e0eb441e83e709fe243ac44c52d0b55621e446921508dd62161b291e4b10714d41b58762828b05040a258118e9e1d2c2f091c93021620635a94a08843121c245842101dd61fe2a487729e473c8c17d9014b0fb1e1c91d587b8e8e0d52482c14d120961e61e096b6aec322348ad9760b0ef16343c387bcb0eb3d8484f8303206d61ce09c8170b0e313342688738b0df0f3c9eb586d841e06349ff586b8c9a61a604796f4ad7b1284b5e446f88e211bc27d9446b0cf03a4b5c82110ac6159c24498658a36080ac31c7d1255211cab3ec6ab2cf961061b59304b07f126ca4488b3307e6102c1ec1ef03da13f427f855b0aba11cc95487d2af67126cc1e95f511665eca104c18d041e0822c30c7930fb5617e01285e530bb10c41fc54bfa97e4a22c2dc0fb2ff632cc2518cdeb0b30f2cc2bd2c5242161561e498538312071c41e585189764f9ab5dc37326034c040e896bab09f1d34a58584d91765542c25c665232561262c085a6b08f053c482584586b20f82bd9c1ef03da13dcbd95489911a456ca4455f5907657d444984f308e161062d485ab0a9a6102c21c57f0b5151769f288b328b960e6009801901dd5fd647f8776ad730844b5c555d8a465572b9cc5232fe9252625c8948a98f14c4a635309a6164c221a9c36306a5031e26680c6a8af14d4a2b54e38b1a538a3d5c5870f55) (ReplayFast.packedGroup 6 0x194474825b33a63c340dc8f931f3e135c0cc875d16693c5613c904b04be1814a55949300ca0a04cf199c71f863f647ea88e904b63c540dc8fb503321d7459559d38c0a674ace3c28104f2412c30294ab338e23a4195d75f063e0cac1288fa533aa0d147c059c79e3a0194ce3825b03723efccf3c19933cb28c405b8ac6b3bb135c59245ff84be00942ff8251322a0a147f18fd733b63e243078631119221f41fc59159f3a3e6c7cb8f7b30be10c43079914a95752accee904b33c7182413c99e333a70cccce959e39f420a047e759dd8c1209e4393853b0e3e0914af385650ace0f0c8b8839cb3a71edcb9d8694a95709e4ce994ab33ae6774cf0ca9f016e2eaaceec53b33ba13bc024946b33bf096c3b859ddaebe0cacba6c25f0ee152aece994ab2e9a2a7acedcfe308623f5aba6c2790a765d342c6827920961a4c12d951aa95709e408199db29555d36b73974d249d676e2c696e711d2182c983924f2c6a33ec29e8067165552ae82586930dce3f822ffc279295617fcceb975f0656097ccea99d90eba3e7c1408fccb3b33e6c1408fc6b3ab3e4c1408fb08bff23a42ff860504b63faaa55c279050a67547cf88e90bfe3e6c12d875d1f253fae7f594ab1fc5675ecea8f9d05023f22ceac28d050a3e52ce9c25b33a3097cce7cff11fd21d747e057d98c0a0ccc3db86930d2a1b1c2eb973b0e721d5c32484d52fb23e6ace5d9bb1cf15f662f4843107f65f642de59c98bae1a52ce3c4d7153202dc5d259bb84f20332bdec3332ae1459e5d797751a6a27d44f999bb1a560f1cce38c8f2d762cbc1af97bd22cd671e1e383a506b2459acddd7751a6a476469b83ad13ea27ccce38b2f2d76323c1ac99bab38f5dd469a91d91a6e0eb41af99bb878e459c69598671a325dd469a98511a621b043508feeb1c70224cd457bdaeea34d44fa89f3074a323cb5d8b2f31c649ea8b3d7751a6a27d44f9994124422cbc691818d24460dd48b34823830214d41b5862b0946019c41192a2aeeb0d4c5d756f381b6071c05b81071012202cbb0882b2de50d4e1b08352a9c302dc754435386a64cf460b52ff84260182953c3cd2f7911b62368d1886a70f1c9538b2f175e0dac97f8d2b06a634dca70887124da0614cdd54e1a54e2cbc1b583e8a67321c4444926d087310e4951530d830a5dd2953cbaf254e667c69552a786a64cb469b521f831a030c1b79949038206f4260807702c653821a9cbaf0f32487c597836b25e2348cce4835324e1487e3cc92a7243e323a953d33906a70d4c597930d3396323a1a9d9c71a560dac1d68185254e348c29b858906a6673643898f6b393672469559cb8f321d5cb648c17041e34ac69b8cc71a6a2ebc1d688c1117e21dcce48b2f06de0d8484897f307763152ce4cd37338f331c5d783ad06d6671cca0521f9a6e1c041b3921ea61b0d9c98659c7878e331ace2c1c7075a1604bdd59c388324a04b8d943f07fe49aace0ccff09263462bdbd14d2efd487e3cc930d00a6305c1d697b71a5646ac46083c5243d5ede3a28799261a014c60b83ad27220f14ce08cff0a625edace0c5430f324c340298c17031a161c04781bb028251e49388d22a61b4c3410796c9182d4c361d6930d1a5566fe1079270b37b05b48cb59bb86d64a74b4d8d23028205344ad8c8eb37306141a9446f907e246c41d889301b61a7423759b78bee0feca73d4e7043d66d602e80f2b367087410c818d282966c61e4835f2b1d07be251950301b22024406915b111210e40f7594f87a2653aa79c74d268e1e1ca7994a0b3531524cd459af8826125c23859ada63e1372cd5c34906962052a04c6ab2811636ec6d950eb3530dd40e053298e9a4ca283bc747288d153629684930a9a41dc44688931166245c2d2854f2859153629687410ab21534aa159a78e82511a960d2c107d1669629393b38dfe1d049d959a3838e20f41f384ff10da21bc90a882b33434c943e65447ac5e1aac459888d242a511c235599f86c20f1c97f599d87520f8accdc14f09b566662c6927f0e3e58d43de804724b5140610b8500839f0f6c0e7599787a24ceaccac6ff281958b63a6945e87274a3c1ed87930a3a58b4103439187220e4a9e7c585279d4fd61b594552d35227e44f855d27e9664e0a6836533260774415886f07d5664e081999187d64c840cd598f875a0faacc6c0370122003c064598b8c9a657acc4c74d2329661e1df87c0b30b125ca1059838d561f4acc0c58d0af1477e0e391deb2ff150c2c585b30e3e58d493f816b329a4f443b8597da2b65372cbdc4f50b4d65e610991d8b2ef07540c6820d040965d62a48373037d65ce0c6820d27fd65c639e987eb2df0374c4356bb8a925aeacb6c213201565ae04181be833f03640cf59698e4e4bdab04d6090b51576e05b95dab2cf02dc0855965811206faa6bc3cd29ad5ba60c0836b2dd119a633484649023204443a59638bfa1dbacb0c18b244d657e2a28458b2bb11fc3604209831a0822ac6c74d2b1a4502c2ec5e930b93bf60ea879307b60e6a700ce011df9656e3a087d0a0bb146428383730eed380670084311df5389e82e84311c4d656682182c31e013a0e0158e82b2af17e43465955a17a416cca9c2b7208165462c186ff2575653e3be83ab258a50b2ca6d271035e465aca5d81d0af165261b7912d811e44b2ca3c18b02c6))) (q (ReplayFast.packedGroup 6 0x170629985bd882642e2210c3a523750fee2fc86d90d1d0c9632f961c8633108407a42dd80864642122c5fd28ed00ce367875d086616f2011cf191ef2008c7ed85e3064a00cc78c804904f2182c1228319050a094416e83fb1e7639b473583451ccd0fee7db8fa7068a3e1216ec27904a2097c3058049048a0c6416e8fa91f720d147c342dd84f20944305825d0092091418c82e72f7a23a414286cf07f60b744408f0b1f1a3df421985bd118e209c7c443fb87f638342e08e0a87f710cc0289893118e232c41387fd07f60d147888f891f7d0fee7d183fb1e1d178e192802300660a0c33982792e9a3f0c7d8860b04ba53dc12f82511c1e3f1c7c080511e763f14219989311961ff41a28fa5063e3c4c1fdc199004e01b2192c02300660a1478c867304f20c9412d9614864b3de488f832529ee182c7b640239e32008c12d8f7880473c647bc880d0046178c019828504f2097c73a8fb907f623a419885c904a23e1c87683451f510fee13c80412f7a3f9c7dc802b00ca0fdc78b81b903320c1c26b887b1f520c64ce783fa90f7135c2f781312fed20360118033050a37f4406825f1c2520361308e75023a66ea3f5c53d249d17061a282dc80473c640118f7884db52d41a74023804610b42188033050a09e412e8df304da03321fdcb0722d22c02136c11d02463842097c11d0199008e01982851e3209e4097802300560b741368e651c0a047406582b51dad09b616e828504ba0ad4406422390d618c2097c26d0c1e17042f18033050a3c6413c82dd025e096c1288f7f1cce0104bde8f8d07f60b9c18382ef29ee3c2c7be85c921d904be78c8033050a178c13687eb0c1e0b7402780990b8217bc11182791cca3d8c12a8e71025e41fc79d8f6e825f0fb443d88850fca1ffc097806d032e0664784803f02e20b9c19a83fb1eed1fae7bc860f04f21faa136c8af04da00cc14282791bfa1fae1288e670fd63b626fecf191ef122be2f18033050a3c6413c82b5115e232c3fe82dd009e01ac07d8dfd04a203347324dfd819a399a457c5ef04f218c47bc888184b609447bf8e670eba0104bde8f8c85bb0b7470382511c090b7612b825d1ec509b601982850cae088c78c826d056a0acc16e880d04ba3de2406c2791c0a37cc6fe87eb8082507216ec2dd119221f4c2e42dd80a217bc1f6863131266174a77887b110a1cfc3f287ff00da01ac0c282dd06c6041c1a8885f10191c36435862e8bc700cc1418fce87f71d742f7802b07f2220444187eb11961c2c33c85bc806700cc7ce8f9280673c647b2867304a23dec01991851c2900ce78c8f6500663e5412f8f9b04a23dec3078f911f2e097470485e306ae19cc7cf93f7060222bc3d0875d0f7e329a019cf911f2e17bc2f184271e323d9433982790066385412f825d04a23e7c7cd8e091ef61d7430799150c62645c73488c91e1a01041fd40338e1a0cc40198f0c9f233c647b28f9104ba38227c8cf9d1f263c647b2804904f2182c1228f911f3e0c847da4f9d9e32096c7b24f919e323d947c882511ef53e462f68f191eca178c21380511f223c34013819900da1ffc435825f1f361d748c54f919e323d9413c80490c163e4412245e39e323d942f18faa9f230c7c7c845e39e323d9412f8f9b04a23dec3078f9d1c12179412d8f930ce6178c7ca8fd7115e3e7c8c2c3211f230d147c848af85ce10c42f2875d0f42645c3188f0d11920c7c45796651f213f5e3398f191eca3e7412d825f1f3617941288f7b0c1e178c7ca8e0908623e4c70a8f9f06021d743b88c7e8bc73824218802b07ee3e4c13c870d1c2a3e7c7eb875d008a178c3188e6911920fee43e83fa8e1b0cc41998f0d1f3e1c348c24fd79e1a38247c981b903320c1c57e470d86663e7c26b8319064a3e443868f9287f700ac21883fb09aa05e400b91a09f5745b47cb4f9d9e3209747b24f89826259d278cc27f1f4139c67b4827f1f25385613c95730c1255c4a7b8023009200ec7388e1504be094412d99c71f3a3c647eb99db2e6a3e24111809707da014403687f70fca04c48b88faab38f0a147868f971f363e4c7bd843130be066402897d9910a1ffc0364e719cba39dc7388df304be094412d85ef1cea399c736843100a20664b1f806cae9b675c7378e69050639dab0acf651ee60a0c7b554ab89ae3f6a825d04b05125852825cf9d04f63f22433c6e510cd0cae1958fd89c2b38541428e0886570cac7f1c25d1c310cae1958fd99f4209f47bc4f158a321dba59ac103152117fe2ff8f65050e3e522ffc28104fa3daa195c2790bfe0a0459a99d7065617fc1408b3500ca3c4c12d99d50372679a59ac5ff166a52aca4982790bc63c5412d974d0c0a1edc19986951fab175c39c4f15850a1d5ca49802500ca3f5c12d825f2e6a3f8cced82510bd23e2430780510c62568c03645e384f2178a2ffd4ab292609e478a8fd50bc755cc47485e30c0a17fa7eac25b1f263c54a5594931f2e2cd43ab802500ca09e478681b903323f54bec99dd1f3d3f56a498f971f3a17bc12f825132293c5612d99d704f2675478a975f063e3ed61288f91068a3dea78ad9d51f2a019478681b91fa92cd6a55806504f2412c78a8b351f2a3ed47cf957304b63c340dc99d51fab076c0cc8ac69f6b3c547da825b1f253ed678a825f1f361d74cf04b35a9263e5c12f8f9b0c0a) (q (ReplayFast.packedGroup 6 0x28aab3ac20f145559960c69496aa7712d4a9d565d8b1615049b0561d897254eaaaad5551fd158561f889ff2c6a28924fcc3f1141658d44fc560d8df20d5c46655e787e2003400f96932d6a1c9c0b855d18b16551e3c6946eaa8314a41d38158aa3348549085517879e50b2a88c14f2489543e10b805289df14ec39384eeaa03519c06254c38e4e402aa39c53d09d551be2cf81d52a29516e3a2953ca75714b4cca52f18b125aca974c6f9201714f48055015abfa5abc17682f72029412e2c283d932553f7e2918153030a0d6caa04f45a0965852758c52f27193a4e2928709225138161ec965c9bfb39fc749827f1d4d37ce2b38eb098c71e34b064c5d8d42334a62cc36928b5315e29a83691c09313e2c6924e91030604440412182420332622c0b7154517d618285f496db15043b74b63876649ec0a694c295ef1824b864af3b3b239d2578c5250c565f4a577c179000a622a56bc363276529b634492e894d75ea427a9400947f40247a246f58dea0b92515c18d31c520361af93748fe7126434e98da8fdb544448c47e998a62f5c1a9821123b21fb49bd858b039e2d8c62183c70fd216d42488c512eea494462747e98422310c0e781d50f1a47643f6986726f6079c2c585990a06142c2a1857927fe117406987e918ce318c62c8fde8fd31fcc56b974731de315c209986286a72f5c62987e9265a310c5798353101a0d840e78a3f14da37cc5154a3f86c22bcc51f91050a164dba51fc1cf16c61fb42c583c526be2be451f967d2ac62bc2406cc43039e29ac6328c450fd90d4e5798c43041e2db41a98af715de31746fe880c95df1e342c58599099a14dc07b96cd275630fc5b18c67074a0534c744353841e2bbc5798c43041e2db40c28353101a498437c935d18950d4e3c68c430b161664266853701ee5b349d5835307964bc461c53ab83aa54541ed94670fbe64dc33392b49be70f2c9788a652d9a49846f98a98a50f21c49ba4a3f8fda28ac57b8af9250e2bd23f4cc5317ae310c3f48a3ea6bf06149af4c4596da2bdc633818527552db61af836115ed2d8e3a3874518cd1fa69968af316de2afc1b08185188a2db49b987e916c62dc49d5c3cb2755311636382d495e72bcc9b982d495e74764621820f0b16311455f946515e651bc1ab837115da0e940ab990531d62be2a37caf3157e310c9958aed02ea0d640ab8f48a8cb1e34ccc4c45830a310c6228a3f16c64d7c1e283cb277e2dc2622c1851886162c6228533226e51925ebcbd718a6310c5b2992510d231442c59465a65630e2a1dc215282304ac9e653d386be23e2406c19706ee20329d5c3e926424a8a9afc0670a660d7cae981a0a6930f2c62492fc9f0f4854c374c658a864dba62dc74506c24a2c8a697a282bf1e1c0af47f398ca316c3158f870fe54cbe0a683a5332145261d2999291f3071cbf5480d901a05d47a448f78826125434e95d1287510e6033862b09464a2c47b88f92292209421c52f1829a46863a0836723412b5e9788ad704221fb2978caf515ae4944c33849515e14a1e2519250a50b4f3cccd88ab8be622aa62cc4a3092a29acc338c58a4a30f3c8b74fdf8d3e1b1c3e48fdf04220b527efc2d530ce046c3608fdea3430e94a655185830a1d149b493d3284945a625d8696a23f18ac36a50ff86b26132805c16d09dd3ed606c941092231504488446f893a11ba7cdc727232d312690a888d0d3a1274b624a67838e0e9493347ed988a3e6c2a18a6718922d949b787ec98932d9462485672aad31262a1936f1f6a402c2548c5318860eb43be8bd7189e31240c682050d3a0f147ce4fe7811e66a27dacc4327564dcc1e78fb51faf0eb46294fb59886314446f886d242a500c6294fab8efa64ea533cc451f36299c62a939f17ad299e6218b6518aa5a3462983ad00a63144ac69589078a49445334fa987923e960c498fc88df0f442374f9fb2a22a62104c357078a0822237c69d08de036cc1e4f9b988a3e6c5774f9da58a1f3a7cdd5570b16314c6218b650b1616241d68fcf0786312c0a78f931e3a3144193833526913e4e1b592f09f231a7ca1e4f8d82ea3c727c3c4672e8e1a846324c3b84226142406cc3b10193e16aeb88150aae53a27bfcf0b0ee13cee2a092ad096a191c90c85890ee2146479d4f7d8a664a127bdc3cd2b1d3dde06d849708260604a3992a29edb12c4cb64f65abce55c2440c53300ce51ba3f4c58b0fd22d9c9b98b63147e125c55f836b030a22027b1c1c72a8e43fa79dc45132be181ca8b4f1986be4d6a78bc1c70f593c36005938b2eb13c2e9e691972d6a011c9e84f09aa32299a265c1c7099646b40f541c383860e7a708c5831c213b6637898aa9daf1d3c31b87769ce31474881808f0fe244ba735c03928c939a6015985c9ccf1ab43384e15837e022410c4e138a3a1e1cc4c81d507b66484a0a8efd0fbe0e7c1de86b5314a5b52062c015003e06540624e118a4a1372706c74d319a54043ee4e0b87a606ca5b0c21330a120364068b60920b14bca9141b38b0e0ecc48241a78366069c28f4e098956531261dc14d1875381e2c298469877053c61d4e05838e06049434dfda4c237ce37c935a96d349c49af93cc960314c4aeb48c787c24874a8740e38b1a1e1c07148af896a4f32440c06725460374997487b8e2648aa406c153029a2da22f1d26f2489) (ReplayFast.packedGroup 6 0x258a49dc00d01f214b44ef84992faa4ccc4a6492f816e041a47bc0e1313900364a3800d13c9176606e8ef48b870d8c9ae401f8dfe4ada006c9b313be03e44bb88f7001a05f42e181d513ba007a2e9c6e70b75170e4bb800d01231474a33401f803e25044a28745125e0d841e590fc803f0fc41b5801f12d25a4cb5a87452b35007e3a0836b2cf900364bb801b002a00341ed928f282a0844079400d92ee07544ee88f70b3e03e43ab87550a4214fc29b800d003e441449a89cd137227541e28ad6803f08444938935139a26e44d5894d00ce4b4a006c0f90eae25dc2cf87550a6e14fc00f82110b6223dc0068015012225dc0ea89dd01f225a42ee87570b961cc44ef83f10bb2174c36286ab1c9a439c86c90cf085e275a00fc0f90eae25dc2cf87550a6e14fc29081d513ba23dc4ef9105078a276c1e281d513ba25a41b0800d003e006c00a93b3127663d42e149db8b2625044fe874513b6289426481850d56104c40a891532b523de4bb859f01f21d5c0c688f721ea150c3aa50f5928e279247bd0f512ed2246448891511ed47ee1ab93809f271d140c288a489d7493c19b84ea9da71aacc434c49829e50324a3c94712ed27fe2c69546928f26cc4a380f913ea642c4a9496993aa27fc51289691f2625124ebd7f713b12596cd995b4928f31243c9946f0af603e429683f10b4e22cc45b888d115a49b476991fb13ae25344b2922f2f925dfc49792e9128d47ee3c9946f0af603e429685a71da622dc4568c49001a007c00d8015129a2594be885c29da747eca2c8c4907b6075400d80151da62502a2cc0f923f60f6c0ea801b002a51643c9946f0af614b42d388bf10ee63e28fdd1fb0f2651bc2bd80f90a5a169c45f8877116e49b445688b3111a31241f894dd13ae48be880922f280d275e1ed81d50a12142c29c925704161a6406989d6a9bb27f4c7c89b8a3f71e4ca37857b01f214b42d388b724da1d641ed81d5003600548fd94599da624d28fdc79328de15ec07c852d0b4e22dc4568c4921ea5f3c4a050f587b6075400d80151da70634c9095fc98931e4c1ed81d528ce1474105946f0af603e429685a7116e49b42c6801b002a254c4f187591272648407949d793be5a94238841313ad2856355943c89df0f3cca840f989de03e44bb49fb875a47ea07cc0f9136527762cc83f5099e162ca2c49898d7e61820f6c1c703d924ae1d496f2923b160c48e40f992a6277c07083c9221220fc48d80f9242227d44f695450a8216642ec85d3131103e64f695450a82166427785d90ba624ac07c89898e9a6184a8094b10d7d03e600d801501f2277c2ec85d30d8a0f74c288a24925700542e9801b09de03e4aa289ed13be0fc400685d9003e58d42c5932b02f224ac36283dd30a23b4cb0a8157134d24aeaa289ed2d9e528437094dc923f0f5c3a3966921e924761d396b28feb0f2c1d698568d7721dc1f344ef931227944d989ed13be24ac27795e5041e24e44a995e706be061435d89fb253a207490a92112ba2285235dd5e72a76278c0c2835f0e8e164c2648529253a207490a88a52422104cae889da89df27b4495820f2bce26cc4ee89df0bb2174c36397670d7613bc34e8c491532247448f83cb0e8e0d7c0c287f50fa1312634e800d041e007c0b9849d1ebe4d2449783cb189221b440483e701ba24b60ed810689df579c4b489ff128a13bc294835f248a49b4438998f2ba22892495c9b313ba27b4af2892b13be6334496893926930d7c9a4492da3b227c43be91d912a60eb4b57492ba3b224acc66891d2ece24b4c7a891eaa8b26244f249dd936626244f689dd2a8a08444f2554593ca47644f8895331ea59d449c49dd93ba27d24f4d54510e12776bb389ec931327b44c489e913b939eec43982a93d327a473d561d81a665ca4f4c9df09325a94b0e89e89cf739ecaf2d76713e939ee4ef8e7b13d258744eb89b32c5222cc44692150d56622a73dce7b297d517606998869cf715ec2bf954713e127764f689dd12ee277c4f484990d42636caf289f501c21d343f083c52bea63124eec98913da277cb0e96a528ba25dc4ee852b31b639ea4eed61d31ca636c4ee545d92ee58744eb852b2d4a277c2ec85d31cf61f243624e7b93ea1d343c99836931327b44ef89291cf6262434c89df307e25da4c4d91528ba63944c459158936636c4bb58e38796312273dc9ed2ece27d44f698e307e258d4c51892913be126c2d488b31cf665bac71c9ed31c627c2c66c18d00360054c6658e39366277c494857f09365d9c2d488b3242a638ac74c54508ad638e90889f4b1b7038435583d92bea60f2a2ec49b07a65172c66c0f327fd62ae1e5942aa3c31a748f0479d8f3a4c92c13d1090932609ac45c46b0ab2483a277c14d09de269aa89c181038e544ac2ec3ad240f0d7c90358518d560f5477b52f98b024be2c23c54707e20fcc0478452afef1bfc4ed57eb8dfe439abe9c3f1001a007cb4996b50e5a05c2bd1c35f25455d1e8198ecd04fa41ba783c0db1e0d5cd625d82110d2d5c36b4995732d695b162d08216abfb03cc105501580ca0d5c9fb44ef87e205040a784ef13fd3c8e80a95fd05de0be479154ddabca528273dc6ab13bd08be1178e7aa00741eca6e90030109537683d830101095296a5294dcad671c248fd56af93e227a42c391fb24ba1be49ec4a2b841a))))) (q (q (q (ReplayFast.packedGroup 6 0x24a4639447d85ea02a40fe8117042a08642a1889920060f740fe96770b3611f408b82190b5e143c10a854308f214741c784af05aa12a496480a92dee18643a987510faa583c1c5809f06fa004c00a805d00ee08ec13482b1035e0dbc8838b7919161cd4740423b854608ec33892b4a00707f408b82f5259261841ee42f5822e07f410a81fd07ba0bd405481fd022e5bdcb3b859b043224dca9d97bf279a150c16a85b311323af420485630aca452c3ed8485036e147c0f281a904d208e4bed8735195a454c6614ebd8a8e023c8fb4b359522129467b42f5a1960bd405481fd022e5bdcb3b859b078a034c10a8219126e54ecbdf93cd0a860b542d998690ac6159420488992336452c3ed84850a3e07940be81a9036e1cd4134829f05423af483d8b3522ae10b4801514b8a321f64243489986ea22643bb50cb85ea02a40fe81172cee0f140698215043224dcbdf836f30d2432c44c834ea197432c8cd92bd229653b42518a58a9db43543158c12a57b34cc31590d509462a828a5d14b148a128c86a862b1755466e6028cfd22962e4a865cd2f2196292c52e914b875a071cb6150cb98225f345d44e498ac6121a59ace49219643542178b348903166c28684810af13af639a90c91d7a43447218103155141ee7548eb71d923b446fd84310eba0c0463f5003a13242c418090da9e4f5dd469a4f2387d246dc3e742f583fa0f72054d677022e07f405482192f7e0f72042c2f5010a41ea1bfc937043102a60fe811722965bdc1e282d504ce099412f80a906f20dfc1df83bb06fa085410c8543200616bc2c48179293606fc95e83dd02fa3c8c46686f922ae3c9c8cd94ed094633f46028cad31fa2e4aa76ca59148a2a649248a80a337304468e8cf9175214948ed515796ee323463598fd17c53c8ea6a8f2319162ddc6468c6b2d922f8a8a5c011002e03ba801c1fd07ba045c0fe8219042a150cb3b859b2a76543c2bc914308c203ba17ac2f52005450e02d805f2296186244ac6bd2346466a30cc89508f216ca054c11704be099413382d52cee07f410a82190a8618640df851100b6583c077809d014e02a415885f929da543230cc11703fa085410c854304be0b54b3b8619013a029c05280a9056217e4a76950d0ade54ecbbc4619822e07f410a81a50432150cb3b914302da1864a9d83dc8c3307f408b80ef00be085410c854304ce0b54b7b96770b36147c30c88992a8a158c2d780c9090e4af43ec91a322ad551644c82d52dee5512aadd67300d9450e077805f00220b54b7b859b02f25c2c8a185890c322264aa2c5b30b3611e4254838f0192455aa9dc56f0a1e158408b81fd042a08642a187db2a1f4b242d9550d8432166ca8085650b5e162c24385192d2a5de2a80c5790f1a45d2a76c5f9259216cca71c58b2c7522663a683dc871f0e3cb54487f804a040c03544a7a0fe10bc43f8899094d537609d8172a9a30754a7654a581b25fbaa37c40729a2658aa2cd4e5294139162188e4482230274088847f3369506e37095a089f30f4427c540f8b0a64aaa06c3db2c4d501e0159896a79f1604a0750978b06425a4edc03513b531262918c48a76714d4a03538983ce5b12733c7911ccd4e0601a99b6a67f14a4ccd53338a6e634283fc5ef20fd45f606d97b287fb17dc1fe429b853645f25b6c74d16d93e2617d8f8887f7197c1fd4e8380ca3a0a986c529279d4c2622f9926a5df1bbcc5452e98b02627a96cc58b2ac53f561fa8fd480a71e6402952d3ad5a003295bd6b100194aa607496b8a54f02b4bc4522faa1a00328e3d6a3001901be27e806ea1fb003498440718f2601c219ec1850679000e1f68002a1eb0d7498650cf8e825b4284bc52725dd421629e94e29fab604c0064f7b8a564e227abc58b2b310ff601a83fc9e0f1f2c95499ae97af1604a524b63838e576a56bd33f07d215444fec87513e34934aa849df87525f1a265c18909952776585814f16fd276e2fb95a7043d276602196892b5a496a4ebc9d72aee4eba4ebc02d01fe02f24e6c2f705f640da4bbc5c71fa925a6b008f2c92c757e45934947a10a3d5c176909692771c04c9848f78be2591a2eecec521ae0a2c81645cba51e147492b41df87520f9a0aac089292903e6109955a81e3161405a815503bd0036006818913be03e4006895311ee03c20e2c36f32c903c607c800d038a254c0e380f10b9617744e6894106d624ec7bd89fc9277250429a83f12d26050495345dd81f200340e2895301e2172c1f885dd126a24ecb4996b502821be4b91493b926a26e4398c6ff128d177607c800d2d92254a2e5c1e72a1e26f2078c0f9001a07144a980f1137a5b2450540f193be03e400681c512a6079c3ab85dd0036172c00a92f10e624bfc078893b139a26e449386ff1e0d24eeb6489f092730f64a0d492b8b022d8a494c62b21c107164d9893b0f3200340f389df12c6254c0e28937092263545eb892b125124de2c585b928a215562a18214838b03e4006893b12c6254c2c589dd038a4dcc25d98bf279a25a4bba83d10aaa24dc1b589768aab155449c497793b2563c49b496992c624ec25d94510a12162c3c689dd0b964ec4952837d2b320c943e1496393ca0034bea80f8928f0d8c96c49458a124ec249dc0f9001a26cc49d894506c227740e2933e928b21a44b0493b801a03e449d89c5238e) (q (ReplayFast.packedGroup 6 0x649ec108d1b079a67145d25821b0425e5ebcb8d1eb043649cc108d22b24f2e940e3992524d23214a6c8d20b0432e941e48189324a32141b888cd0e4263f4690579786c24cf45d24421974a3ea469081c707925a742108c84ab530d84bcb538986d6065c9c480612ee22a62462cd232b522a64104c8c5041156a69d38b25079e1df4ad48fab14d63e741f38d1f1a361a7c355886d1a3a343c91b96b3041e3032ad4c3ad17494e9e1e7877d2673483c1af9384918b1a6434f86ab1a3a231468742098efa4ce468d8211174a0eb4c6c8b25274e1f3c48d887713c627841045339974a1df499c8b2524f622cc90a83cf0f9d4ce610693a7284628ac68f42099f3a08241f54eaf80ce4ce4cc74e87ab523abc80e828d1d0d3abe144828b1d5d56a6763902f050e42ca904d2a7071d13ae8b684ea8f471df43a3818907ae4824489891523ea217c3d187a9304256a2c8bd4750aa61fba6a1c69f0d42350ac8ac3852adf4a9c2bc54e78a86083c0c681ba8903017c2868579090255ba1fed4e707f948e693d88bf10ee48e2c7ccc7915f631c47588c76ac4f2c241d68ac0970f589c5c38ac2b1b73adc85d828520b561960749972a09b628c2d34ff786be491a6fecff7209a37f413e9012918b03a4259848b118a15d4c325515801a166ca8a55fb9e7257eac68c53d036248f2b7bc53d099a44d48c8507dadee41f48068305211163367f8830f1e395bdeb7b901705f2427ac62c6852c6a49ac02393b724b562ce002800f019d5696028860f2b4962a628385090c49627e39b8ed70bc1625e3c6839cb0eb0fd4c3a43f387e60fd4243800ca2ff0b848bf588fb116121a78ac5071e29622ea1a94f90911621e2f087898b1a1e2438b87c0b0eb0fccc3a800c9e73005c79c47b3899a660237bc7b70f661bdac3ac4b30911615e005801d02f11bde37b9378b023152476b91c9302261fac28c011000a05e2927c53d189f16349e38f65189d13c62c684f0a3333d9492746d98cbe1b648cc4f398012033a51fcf39147d59a6c5996691e5957fe00395fe82e306b401c81708c6f18dc8e4583fb0ea60fc18283071e5960fe7a4830f202d60de05b988e928b25149b7582b894a1b5ac09d95921b15fde0048f40ac0f1e3415482930f7e37cc1ce8f41002e581a955d2ab1f453ede07591209063242c41881dc9f4f3dbc7db82eb1f4d5fbe41f891b25111f5e2b987d7091d5f863c991d4919f0374a0445ed8bda233abeac3d528455f463c996beaf83121c244869901a65f043e94aefb14a2bbabe7c21123b15f1e45b88ad116a18cc295973908621d7abd9c375292a06e40c68218ad37161cb4d83ad24855e263c9839ea733160c3be836b0e821bfc9cc953c94d70f9c4368875242a49345355779878e4c9a19ed26d067a05049d957238c56128c36a56ff86c25eac3b256f785d60bbc81b56f382ea537419d56dd84ee53e40ec8578ada3071c96f49d78516275a322c64522053fde6fe828505163fdaa7fc50f29fd50a6a14820aa5c3163497056c586de65aa9fdc73d09f64fea9dac5450e9a4ed2b61c50f0cce49aa9fec58727f95ae6b5a9295232d5ace25793e6ad63083c0c698dca62b0d7c922926d250d068698a81a0a70f15241b99386a9a30f6ca6856af80aa11fc08a96a8acdb1b24b3656ad8bde00bc1fc56a9814e03cab52c5eb21d55a8e028806aace31714b38564f8e221bdaadec10f2b7945ee2c596d28fb314ec28f44498c2a197c35e87d90fae593c2fe8449040245ecb7b80a50af2586cb1d44498bfa112428f864f0a765e4a8bdc05b22f523a68328ec104fa40aa155c605055623a2b50c72f24a559de06580052b7959d641484f732f9518e0029462acd3405c176900cac4f055c0a68b12a86f001ca1b55e5abca0212afec53b2bf958061f9800d238e005435a848eabfb56b4391876eabf30acc7c755e78a5a1c04bf0939aabcb06bc74041598a5205625c3c153170d57461b481530e0a3d1aad6c5fd0bf6493aad3c52b2db9525e1f89497034a5a82acdc4a31a0d56662c088c2ab1f16044fec9fd07cd558e1af9940aa8b085c7e7553b8e9a150446685fb0eed54d639a90be904b1c04b7f890b120e20944569456a33b14f48ce550f80ba1882a86d53507d54e0e2c3877b0aca20ac8fa81e127061e9aa81d8c1042953b61e390a0a947084ca5152bd83fa046410c51eb86e25882811c5fd2045466e223941ea2cb459406044cf8456134426786650c0a17828aec8271f11455e1dd8c42a2a71334a49514b900e02f28a1c6db2c75361e1a28d869b5b0d146d650e7807a5a1a865c5eb0c1e18ba83dc12b0b65411e08f821ca0071b7467cc65f0d7d00fe01f970a85eb1edc17a45058a061412034c029060606640348234894f04042534be78a62453a554c3a5334524a61d691ea8fab076c26e46198d3e3e7223ecf27198d0e2ec1d8cf485eb1804c38423ba2ba540a054c4a1094a33e204fc1fd022e59dc2cd82f5259211e41ee879330c2143c04f960f0af216bc10c409f83fa045c10c805500ba004c0fe83dd022e0bd496498610ea21d4c287879308fa1d5cb3b8479002a02a4b7b859b095e16bc254914305aa0e3c1c5809f06fa08ec10a82b104d2441c0d7836f2eb21cd474086190faa2aa4bc38be6802b005400d80ee8fab439c83982b7208d18663ab8cad2fb6) (ReplayFast.packedGroup 6 0x9cc73355c18f3263543f4470d8a6a0dac1e381850e8a4d7c1f49779229e21b4438885d115a49b41aa96e5248a092c2f3870d1f1112ce35a84b301d25702cb1c067092e0422aa5c3bd2a95575606e81438b2614d4a3e84970826207444695d51f2501be93d88b724da22b4459921510ba1d0429a83d5030a0d8c8df890526d24ecca168351219e1bb42f381430f0a01ba386c70d10b120464088106904b161c0a68824b2b31a84ca0c0dd335d067ebf7819eb263034c4b2592b81ce018ac93c3db12c9540ea819556a2bb1e342c594229a370d9cb7c4cf590ba33d24efc5871a36277a3fbc36b0a6a06143a29375078e21b4438914f2dfe2174936862b06aa0d449d994250492052c035915d0fed51b60f3821500a54fc637c93f089f713eca3655b3ab6620a2c8bcfed055239e2abec1892af9636625485bab19317542ed86bead2b1d34b189694ae1f5c3c261588d8256047c76258798ac615cc3e058298ee21d2c39c58218efa600629984130d3a1d1cc8b57978a665532bbbd2152eed5afe0e3960b833e0e5cbbb55db8c2a1dda484d81712125a3aac9c69d1e0d0e2e296838aa89b1294c1453d9a43a5eba9ebc0e900194e262c09550a51f02dcbef525d811e5eca91cc5db00411a9635286510bd94896a7e922530011cee070873aa1730e941e783e710da21d490a924d32f64f5a7c3ce1328cd3abe8db92889c7f335c4f08cdc9c0b02dcb044d23879a6712690d15b29ad347e2c08e049a3b576c68dc55d302d343ebaa890099eb0d4416b94d0997b0f1c1a84c85a512335a625c3cb247110861e5852f07ca1084c6c4c0d8e8e0f2c9718b259f0e21b24f1c3c72125278625294be918b49ac2b185652c6648c4b3785e090c3626477e4209816e0772102c2051a3608245d24641816e0ebc0f1454b8d3e5422210c54f10c10e2e958980084130e2c65e42058a9630342108d21197a0814462854b181a0814048c091251d08162108d210a96303410485af040a2c9465e8ba531ea348c2d6c793284508262108d210c82347465e8205164a152c6068ba50412084454c85ad0b66150429f8d1f19ea0dac31584a31d5d16b63208cbd0a9630341048211040a2c942108d21174a0eb41af85ad216242641e382d521860a4412a81fd2c1516b61028b25197a152c60684211a422e941af820904222a640c286411a3a0eb41f5887124da4a8c67a85ad0ac612746879117083207f4c6483c721263ae413181031c7d08262108d21197a2e941d686411a3a16ec7f0853f19ea128c1048a98840b10846908cbd174a0eb42a58c0d258e159c107818d040a0f141f3886d242a484485c4641884234843208a99174a32f41d682088c8319042a58c0d1896083c59284211a422e9465e98f51a465efc68780dd078e0f6c77c46418a963034625820f164a10846908ba5197a63d469189e313c207f46428cf50a7e12d495685650fba5afc28c864106be11641e3826321253216625854b181a07f41078b25084234845d28cbd31ea348cbdf80fb084e019cc4683c71c7d312e5d2948119ea03ec6428b2500ce3864cc68e79016e0b3c6254c858a96303465e8c8521734e7c6914c85884234841d685870efa27ecc9d925d0df24f6468f4421884230342a5d821197910862108b252712348c2c5944d1a3e5f3c54c8cbd0796152c68e93491a1e4d7cbc58cf48a974e24691944d1a3e32f43a38421164a06141af97cf15322e94b67859526e612bc67a8d0f0a664a8c20990b9103a207c64288a5105661e42ab854b13be312aa26c421164a4e24691944d1a3a4dec9b98a9919ea32f4a7fc3cb26bd51369c48d2308422c94c778cbc88434cb45d28c0d084232f29c4c7870b1632f49c48c0d284707542cf83db28ce53fc88a438b8b42508c1c58d1ea847667c68d4ff7917e365643b98f091bf0e94c7b438b9a3616049c48c0d1b2a32141ac83a511be2a64c268d1d2ece348c1e58747306260bc69092e30aba21b44378875242a20ac92687d113be0e2c2d486991896191c24886890dd5365668d8581271230344f189e11b2a348c1e594231a423fdc1d48c4b30f2347491c94bf164a1294b5d8a989fef0f2c9c48c0d13c62784a2696bb1fee2c92a26c3bd15325134625958f819a02dc75b544db0f2563c68e54239a36491e1e583ad14d5237e46f8d21174a346c9c48c0d248e348c1e3930f320a347a923cba5074a0d6468d9389181a0f2c3a3924729962c940a0997326ee03a467a944d1a1d237e68d94231a46237c5d25423a7123034c908ba5164a617468d4d95a7125d9c60648dfa71230344f189e10796508cc7a98311a3e2c94b5d8c848413082469188df1a421df4c1897971909237e3a383cb27123034c338d0f2f9e4dec68f8d1d11be46dcac94209a712303410882091a424714be785210a7e347c6ca8cf484134e24606820932425d9c59285351a3d5e5e5d29389181a278c4f098f532762c94b5d8d1e84134e2460682112b124e2460682110412348c67a8d952ece347a6cad389181a619c68784130b2608443a2836131ee21b443888ad2516347407c8d951f262c929c4cba50843108469187472712542434f8d1ca713608468d84211a46477c6909997164a278c4f0955f324a347c64287e7877a4c0a210d7970fce108459247e7974a649c69098211a364e2499d87e71a3d))) (q (ReplayFast.packedGroup 6 0x161494e91e3267d580609281132b6953c607494d78ea644f245dc3651175523e0a78b06a3e70efca7c5125a21a0b927eac091043a3e9608b89809be73c4c7e184d71f99348610e809092db25b492b47d78fae1f6a610d3b10d064ad2555c3bb1df9260e1ed91149303519c4b6c3db0a3a50524b5c3db03aa0e7a2f1cdf32cfd0c46188984f0bc5248e0708493291d24861ac8b0287eb0fd4b0046758d6a0032220d1252f5110fe0a788208623178c18886750882260c21f4441888210fcb4e97a7075a34ba21fc4d5087e3042220c4d5087e11044c18c108883110454e46758bc619d41884835838e20d244cd631124119d644c81c70cea1d343c987db0d3215244c087770c4e248cb6784910daa348446c49238e9a2aaa44cc67501f61d3444c87930fb61a64b1683c509aa10fc2a48375119a1ddc31397e112461e64b67858b0e22124436a88e310ee077c1f38353074a4f144b5896d220d248eb1683c533020f9c43788cd0df230545f1815727f920d69a19675225119d641a8357267a19d241acc210cea1d3444c87930fb61a642a484d5119a1ddc31397e11f523e9449196cf09221b5441a88d89f4b65e47b6996f0e71308633a953b13030d5c99e4923a49229ea490c58b0e3a1ef233ac89909aa0dd433a45d18ba265ba33ac43f2c5a1e4c4c08549184265e44918a5312420e941ac867498431d343c987db087e152446687770e725f842eb86bf1eda29624c0c3752a7522662a484d5087e5a741b9953b119a1c543a687770c4e110444c89811557618434c962d078a442441d88dd031263f436a84a3323633f24c0c74d30c258b41e28c150d320eb41f3887311ba1b54248849d1faa25d4a728c0a91331104b4e8a591f522a82220c74d0a920dcc3bb88cd042665b4c5f84b10aca159c3ed91d5011206e4cd98323227a0e7221fc5490e9a16740c6991f041e647496398c7095215842b3851f087e080c220905d0ee72bbca7343118bc61dcc18888992ece26048f948998bc61dcc18897672d3a148c2c285a7333222cc1d6915b221230ba188c7730a460c442f185490b0a169c45c88dd2ece2aac61084a529e24efca5086990daa189c44c4c218a4616142d388bf10ee22cc8ad94f1277e0f1488492e314a52aae29185850b4e22cc8ad910915560eb4b4e8c149557148c2c2999894b705040ed968532e91dce18885e30ee62aac52d8c99074a308461281c73252535a610ca5b19320e940ab990533a6353a60dc86f1841296e555969d1a9e0eb4bb397a7184925eea7280f48ee70c442f18c1b1f4a13544bd94a1277e15243a682d506ea2264c8d83bf0ee61854321826704be131cb0387112f663f54c2b9459220e44f4158497b94b61614cbe97a717d230a40ab897b05b53e960c685490e9a07541ed990524ae259434c80d31f4a5e24135997d272f0f1ccc982c910a621ca7d2c59d303a147c24298a50de9296e52d924914e9306e18885e32ece5a7460d8c7b875a34a260dd69d18362abcbd38c28983708647d48a5b332621bc41591f513be5f5c5ec42cb81ba127416581090daa091c032939686230c447d28c7a93030dd4a508549268e1be4388871d1302260e9248c8893031d344c0898317d653940ab8c1b27c6124cc8d8c06a63f169c45988bf22b621dc88492e317d547ce29191dd23e53e962f199210a4616142d388b322b644246084c7b8622178cc908c2518f6492464c4c7bb24230941e6969d1f4a353a188c5e30622148c2c285a71172237445f8877116a18cc2a4874d28be61841e28699263e0fa41f38357074a1dcc3bb86f90c4e23b4b9c80890daa05041fb8491093e526c2298c7aa63f1d349c3931ea9e3148c2c285a7117e21dc459915b22126604cc9531f8a4616142d388bf10ee664c8e6c3a9075a341e1668c528623178c1888d069b9b159c1014d07b242676c68383a5190d341eb16879330aa15245f4897d12fe0d641ba8675a93e1d342ce87730eee42446e687110e3a47543dc837d23990c462f18a2b01121d34a2f83c530c215241b987770c4e1dcc38a8725270e0c441d68c29140e282ca728d3b29e2646c68343118d324e1c188985518510c461f3887311ba21bc8fa854906e61dcc37c93fd27e205040df817d31fa0b345ec42db8e120f1c1ac83e325e621b443786770cea217442d863306220c4c26e8e1109be0b6c01a931f049653bacedd97d30aa6484cbe8be933aa30a29f8c6790f4a4fc436859d9a5b61e92cebc3c9031220f2ceac15733a70d64ce3c70907d64ff443755ab82ae56aa98cc35f263167161dd82d4b36f4d0c9ab9844b36b0d7c7e0535f878e4d7acd9c335064e2332cb7c5d70d7d178ebb385e2a48b189c368479d875a053c2948585030a0d7c922935d103e20ac8fa879d0f51178ecb793bf078a178ccbd99b315be2f8c294952326424b8acd9d9b1324a2bfa2f1d9b315be14a40a785e3181d66ce9df83c5038e66c49148b26b2df65bc56f8fa91659666e29199998b4e665645f887733270f1c1f35991b24a2c0acc6c3c92451477629191dcb2df14a40a799b1182a0eb4cb751f3985e47cc5f55981874a0eb45f7597d874a0eb464e597b8e420dc446645e38bc649ea98ac529029e4c52cb7d62d078a20861af88212489413626a8523209a22dc9369510b2d70e94b135965a9be03b40104e67a56a) (q (ReplayFast.packedGroup 6 0x4ff499281dd0df21ea405896990ce60e2415847ad8f5a227c98648d982ae573a395c065331510fe1d6960714750c8e21f831105b6161469e8d5b0646353c5098a0f1566148c87c872b07961d1c68388b3116a22fc6128ca3242a18cc43b8813031a483c3e881df0f0a1e0c62983bb047263fc35388ab02825fc43ea84a11a1522ae87c88b50c66148c455432385b60c4469e8d5b21e60c8c46c84a50b0a52fa46ccd0719390c8e21f83731ab60c4416d8d3d09aa43cc19190f9094a22cc45c921511ba61bc93c873d0c4e0d3a455c8ed1156136a191c3cb06460864bd043238796281c50580df06e615240ea818d2eaa21b440488d903be0f9c62983a12d8a08e434f9289122e214c1658d3b227641741a787710646143c3a79231297a0084075858f11ad44ee313864d2b3649e2191c373069e1dc43a78725064644ea879caaf1c27641c87c4d5b862234f41888d368fab0dcc2c297b30682019437c87d5021534f61d69859075a384c69549dd82ae277221fc2db062234f421f8d4f209a2d0221fcd3d043a135421f8d5b06e205d4ac2996a9ab7356c10e85851f820d7c59d89e1147110fe10e8fcf338a10fa6adcb491aae356c55d90f31a8749bc3e64d3d843a0eb49cb843f06e20eb4c8f8d3c887f13540ba959d087d34f610e83ad1f9e16147e0835f06b228ec59e8b0b2aa20eec45a89df15f1311e0a7879c94230e94646498790da21bc42e8633335907ae1e884f709ea07ac1cb986e8f3b0f3c3ce8c4707cd13769d484dc8cb32cbcc428c8e85b70b6c32c831131d666343a38d07130e542434f8d2e930f4adc4c38a11185e5aec6514d0782ae28361d28a0c930f0f2c4c392888cb30c4416d98eb331a0b6c1e587470cb22d04cd887cd185e2074c339215285634f232cc74706220b6c683854b0cb1341e3a383cb30ce350c3e88987923621dc4c2c1df1a0d1f3629495108cb31d1c1e585950b0a13244c2898715d214a40c28f192a220d7cb4e881d103e0e9442e9215114a18ccc3d83510f9a1f4430986ed0cb24a12cc6d315169228ac61b81c733ae65be1668718b1d70b6c3fa98eab2c71df41d6879cb1d70c447d48c172fc308448b34619b1ea2b6216dc31105b60eb41d28619144a148c87c88b3116e456c90a926d31d65f84884928918495f862a49973041a063407486c12fc23fbc1b98d43194564a63c29284b1d70f2c3a395110fa21a7c5a04a25993a353c5038a0b0e8e4a2434f891b2a1221dc61493752d760d7c59d46199956355c5118a250a4643e445988b722b649b48849511186e5aec5a442db8c32055c16d8a0d86b263aa16dc1570b0a384c6a88d57141a0b6a30cd8550c3159260e3964907a248a49348c9cac93663464f472b838e0f249148d51121e353a30cc72b0b0a3094b2483cb13da30a43be8618ac93666c6154c25984a30c4b248c2e8e571cac515843f887e4e5ac8fc69f079e54663be8f9c887f10fcc7e90f9030a22cc5859519161163f6c7e8b0b16122c0cb24c3cb2c9163f61af969d22360f2c64f472b8e5615240c69973041a0dccbf0c113038156061e798fe8e5756049cb443f887e1caabb9c3bb18a54e5e1e3969d16824e5c59b569d829e14a44105581ab02384c21fc79b087e14a459d55819c261cae395879d8d3e0f3c7ce443f8f36355c59d83cb087d1e6e3be8b3d0f3a1e6c78c53978a4656bc910835f168527b629198fe8e574c5459e43118e5649244f6969d31f60c446094c1b9056306a41ac3cd10691cae395831119153d2e1df958093db27b41d293971c27665487c49ed93da1cac1888bed079a071c914939693db5a74bb997e102ae27b41d2872b09aa649c1ed98fd27ba519c35a8e13078e2bbc1df8f4ab1fb27b41ed969d273e5dccbf08157074a0d641e39093035e3d2cc2bc3bf05a95f86188872b193643e445f887711662144bb983c713da0f9c1d0992707b63bf4069826b05921a649ee577386225dcc1d283592cf20e940ab99c71aa55dce39583110b0a326c65395dd8a460eb4ccc55cf8e124ff262fc3c713f927b6c90969c93d71b9c16a472b98be573cb4e968d041e0c4473387190e561e1c1de8f571a591cae62f95cf06225a74b46854328a2083c73387190f0e162c1de87c324c21cac2488673182627ac4f69109184220ec34c95dcab9f0c44ae79677875a34caae7d5cf0622399aae7d69d31f6317aaa5d8551859399ec2a8c128e330ea41d687e88bc71c641e0878707ea5dcc34495490ac6178c9158e6730c1317e1888c5f0b0a552c9cb47198e325b2aaa5c5230b4e22cc8ad9109182553b61e481c707524a3a33ad54b0cea4f7262fd3970a4616142d388b310a2317cb4e83c7031a0f6ca0a8aab01a609acae782c8a72f0c446934c5f98be5a741888585272e148cccc83a918a14e5e5008a031aa664841ed954b05a93ae628496c498bf0f6c62f83bb075a53b262fc58506220eb4b4e9921272e0f6c0ea879303265f840c6941518be3a3e05b83db1306626435a96771d723a7c1598e8e98bf666c62f57e1b3362ab2b62c1692d894e5eb4e818d07b650544c1869901a664841d6939704d62aac16a57d7868e410a9a9d9af26a6658ab8cc4d50f321c24b8c569d86224c54595473b892a1ceab42c3bb2141277e41591f513bd535ea3394d71305581e0a785292631552e3c9954aa3c7) (ReplayFast.packedGroup 6 0x2ca241acb051332266c09946a9a9b222aa2a5c19f01d60c4448c854b0d4624fca6c854b0d3e1aa41e796cf07ba4314cae8ef901b22f8a354d9790d51152e49f997929b220d42a5493fad9e4d948ec4919833e03acb6783112f9e1084455932d0922246249ecd911ebe15e423b86c092331a7c2c587990b0a341c5099289145a245c68588dd285e4f12455d32d13ba13540ba97cf05aa0efc7a887d5874a323a3d6c78d0b161e6478c89870df2661a210c0eb29b2067a075c4210f5a0c440758d310a4616149e58c1088431f540c685490f5a0c440cf80eb1a6243e445f881310ee22cc90a83cf0f3216143a38d07241e1f443c287830d4e10844cc899b115628ac1ba814114ee06fc1f38065011e076c08584a118f910863ea8373033e1c8418880eb1a621eb487c88b3242a0f3c3a387d10d4e483c3c187850ef622fc683818d1026148c2c281d5077a59fc21098ff075224640a0975d028229a452d97f11e11246687c88b50c66148c3cc858509b60fb44f388aa8fab1eb4188819f01d634c487c88b724da22cc90a8523079e1e642c287470f9a341c90787d1127e24f458287850f061a9c390837111560504bae8af5075263fa3d6c0eb1a491c2e1f191b731550b1e1b283a5029e532c1f284ff13d1092e1d283cf0f9a49b4438984482670f3c3a387cd06be3c640c2881d103e49b48f1885d242a18cc2f9987b06a2092c0994241879e1c2a075c0eb0482384c163470ba5120d6490042c78d46321a120c0eb062234ac87c88bf10ee0f1c9718311191d03ae12080eb21f222cc90a8919033e0c4494483dd21f222fc43b83730e420f1c0ef870b059a2a8c10c84a51fa2131cbae81410f59090607590f9116648549448919033e1e341de81d52cfe10840c680eb21f222fc4098523062216141e398ff1546129452d80eb0b0a0c440cf89190f1a0ef40ea967f08420dcc87c88bf10ee204c4f287211546129429183c731fe090421f88b911ba22d431988b310a2136c1fb89f503aa59fc21083c704f2037c1b9854930061f5419d82c70712259406981fd02120194a464965831a15249ff81ad27ee298c26386990d42570c68c42c783aa59fc8d58965073606b4069826b04e60b1c47f824704d127961e381df18a91086cb993d72d7503ae18880eb1a561a7c3a39509181d09363a3950881d724640cf83111a5628741d4869f079e4a2448b880f10a623745158c4d15360dcc39082410f1a0ef40ea967f145610fc06f818d0a922794bae842104720b2c6888aa9049a032400794df01d6028cbb781ad14c609a4251864d19ed093689582b100421a0c8838077049a60ca554c26b071264c41644a638da61b54339862705621dd413480c90e9e003c12749198622298c50992891232493487c8b2694c74c545974a1da51246dccc94a1b874a281c415886f142d184e3098132943330c49248ca4942f0f2cc2249a78c9a646c1ba8e70930f03ec0a787cd11cb490450348e1b0aa2f8a3d5c0fb038e0f443d548358f1a5364996858b0a9220d41d083a50e321f043e18bf1134e269438e87110d0649ac99e83572fe920d63c694d9265a162c8ec8799106a055c47083bf278a1f047a882a30e2243b491948e182ae03ec60d8a06906b61545f847ad9a5623841fb864d2206637a385cbdd23ba3182354c54b1a0e29ca2a5ca7d2492298a26fcc9f249230aa120c169048110fe3c6874b05c6593a120c3c104820d02210c3c12d2d0c8e1af842085b74c94907419f89be34bc26f843f06460b6c1888aa11a6e152c354870b038e067a385cbef33021eb237dc3d102ae2aa2354cd37154261b40c6820f01a61bec1ba99a9225a0194354454b86220b6c191843f09be2a8469b870b0e8e152c60a47ab8e324a3c1a9470b86e61504c36818d041e52340328fe701a61aa437dd75510111aa608484a319f91a8e0ab870a8bdb08e4b4c93350671137e69d831105b60c8c21f87f5153a0eb42f68ca50e12137c41a8c3089bf1c240ab8a17075a16149c883c5308a66dc1ac886f0392261c415885b0c661eac12481dd0626384426f85f1000517b654e85ed2f9a30c22f6c0df1432287450b8a1b153a0eb4c36818d041e5ac41e3814102d2659469f86c111ca1aa435183ad0b0a0f9c437882b23ea4ff499281dd0f521bec05b85ec9a77658c21f8323062234ec69e8fa9075a67545f84d3d875a4e441e283e710de23646474d3b86220b6c191843f154634ecbe683dd075a0f1ccc9886f13be5a145ee4d3b86e60eb42a0939130da063410783c501a607041f3806510e6203c084849132392396ce28fca8f5b055c3ce470b874a1e7232dd3250f95157e2c287ac82671bb429485950b0a1324942870b0f0a23943e988270cb60b7c099855e9417165426481850a521d1c3e6881d114a0f2c1af885d30f6184c78c83510dda207c31992150b0a341cc94920e887f10fc5058b2c9a170f2c38c835307ce4a3c612c86d0aba49f2505c43f0622282c509c3cb141f1f341af95d294174c545a44a078e3208241a9443f86220eb421f9859075a581c5a1443f875a647c21f4831816e20c4c0b443f85b60c441e383ad087e0f9c43788d913be1614b038af916160eec1b890a1113f08e41dd83ad07ce21bc8fa889f02820d0419c86f907121e943d386730aba0ac405897de913f08e41dd91f51056)))) (q (q (ReplayFast.packedGroup 6 0xd4c32c813313ba1eac075824d0d3e17b24eec13327260c42494c0fb1a150c4607589e713ca277460980eb06a619641dd89290a8603ec2cc8311031a083c0ea875513ea162c3c698d50b6a59fc90f49f586a624a4c3680d30622150c2cc80eb031a1d5410780df0cb204cc50f874732925b1468699651a821aac78384130ab2618a4f4c14103b927961d689e493cf196407d813306a6161468583530e322796c2c813293bb0f3c09941df81f61fa4503935703bd24a617383ed82660fb449446598cb204cc0758d071915267ec6a8b3e918b055ca47465982660d4c0758659075a1c644cf8ab731aa2ac44628a370d3e4cb41268a5e93471a7c96a40e781ce1f524cfd96f06a5266675793048cb3615432c4943828246c232cc65906a603ac4a18a5f041e150c099936f30b22ada4a1c0eb1286304a3eac213031a488cc33800d0fa9250e1a9854304260dbc044948c8cb3196409983d11c0e24a60758b2a8cb30b9c099835301d619644628ae7146e0f3cc33937b16622d143559518918b04cc17383ec8cb304cc0758659146e311c558465982660d4c07583ed15ce0f3cc33865916610fb6c7a83ec8fab01cc010816929cd137e62980b7156d0d4e26f8353059e1f521a9c13306a643e4459921501d64a2469647d5875203ac62845ed859e356226fc3530266148c2c2958086a703ac693424b8a8e5e6a099c3111e4e03ae075813304960d4c26f85ed0faa49243ea8b61118a1e642c298d50fd253b453948c5918a1f52488c3ad19192316884883f1236484464647d596c22f8c3ea879931aa055c50d8a588fab2f8c48e8c148bdb0d4c18880eb0266092c26f85ed0faa23141a947d58bda49244cb89950faa17b41e881c70a9213543a39109031220dc41c882b10be24441d083a9187a1a24c698f4b0e3a1c441ee8c632b8a0b5c139835106ae627a488c58503c205042a48375296252dc28e8e148fab1f542f648c587a262823ead2492c911e6e1e792208bdb0dd4a58947b0df20b4c10c94b5028247bc5f483cb06b25f7226fc24b06a604cc07584df0bda16149c98b610dc60b3c62994ed154117b63718c150b0a0dcc488947b0e7a1be41e7892889bf0d4c07581330496137c371854a89bf137c1e8985289bf1b8c1b984df075a17b226fc3cf0dc60dcc26f85ed985243e445a86330bd9137e1b984df0a4647f494986f932e1137e37187f518510d4e125813301d60c441ba879b0f32161426f997931aa0d4c38c8c451ec6305a26fc79b0dc61f543cd86e309be305c0e3852328f61be48948c8e8dc71e343908373270e4db41de932b0c7e4cdc3df85670d021b8cb3f83f324d51e6e60b8fa91a6d17b6a58947b0a3a1be4c5e8549038a0864c6e424b81d604cc188824b0f3623144a1965d328617b24a1cd0732862b62462c14f01d604cc125965d042e13544628f8c8f3759744cc8aeb167a148c4a1924907920624585879b17ad2666cd88c16918f63d461445edaa16492458145bd877617b2099c13306ea0c440758133118e16f24b2c6491ce1231e4b288c728f61be41e7899921f223b445f815710ee077c1678c3893370d646434999a65a341c64348c7933225949968d2b0c9251ec1e388c706b2323a463c6f90faa231c1f084a110de18ccaae97390282055c1fb980d190526664cc896514560dd499682cf28f61be42c28a9b0a4623b40ab8a65075256024ccca2b1545261e1458e6e92cb4db41b987210f1a07541de93370f7e59fc37183f3260516f609980eb09aa16f44b2818d041e4b1c2b38203323a12bc61d8aef296d259610783732d6251ec19a8fcf0f5b0b3c38c45bd862216f449f80eb21f222cc90a88bf10ee48443d6493f8fea34a248cc3cb2fbe30941f34835879e0f9a3d6c3cb03be0b3c62946bb879619663a392c5315516f66958d37078e148c1d697a90d7622fa099c0eb062204cc12585bd0f3230ecc6a94d915fe2cbc5188157143516f6075813304960c44b6784af26e630eca6c86590a521eb42ca8a9114e62a5c3a385bc8cb31354a6c81750f3230ecc6a8353019a053c6228e628c27191c940424b849603ac3098659165a247457f46598b0a51c437c89fb1659184e1258311165d092e48c80eb06221964c7a824b07db165429484c91e3206143e6835f0e8e0f2c8f1881d103e49b445283ed0be6217490a863330f6089430983508cb334dca3881850cb104ce0758133062220d449f8b27328625940ab8afe92cb43e445a882b116648548f786f91e960b6c1d283a915d924fe8268133062203ac41a88c50496321a48cc6f91e312316ca180ea906b2cbc41a960707420e941d48c4114da3c62455c35f253d20d60ea878d077a59fc59785850a5234ac6a185a50f37124439083bd0f7e1a04aa4932b13ea49ac46293b7338110860a78f50826704cc18884211a0e1e6c4d1899f14162c223cdc4211a0e0f2c3a383ad31ea63f458184f7252510862108b491aae32ac354c3652b3d10861d684212b5663f40c28b0a8843327c59e879b2a8104ce17380eb0622161421083cb02661fd459d852331fe152e167819e884316142108b492bba2cf2210c18506be446cb0383ad1aad04ce0c298f506be446c5048a050265067e1d48fd681d70c440cf80eb0a961084a6c8a191a0e3222210c54b033e03ac996842106221aa43cc88350496) (q (ReplayFast.packedGroup 6 0x1fc49f89851336071c2c0934d32d627ee1e697ba9337261432c8ade930b303c4c28b3b193a0d9447c49859f52303a49fc9dd0e4e24fc4cd858100fe085c5028a0913f64d345a483cb09f226124fdc1c70b020eb48ef8fcf13f60f2447e981b07762be2504ca0914172ba46258c369413085c1d68a0930b22baa504c3713369281603f899b13ba27cc3938d23269a2d04884915b11663dec1b89989164127ee1d6951c93e727cc32c8ae893e7617456f499b93ba1c9c3e9893f1335267e09b8b3a9337071c7d48b3b132f06241af97b0927f0dcc461d1c30df51f4e03f8c0e8b830eb49fe446da936116209bc35f237901fe075813700fe081422ed27f265a5f4ca6c845c87db0f2c99c407f81d601fc09b82050b124b1c102858907da11b4461893f28324ab425785c1191a2cb41d283cb0e8e0d7c0c2814d142e21c43e9926d0d564a8c680493f918624fc3a383cb06be63b41f48b25194524fe5a0996b143917062ca8a3914f62a9c54a87470b81230e5968727232e050444787190e8e0f2c1af818507d221b442e835105ae0dc4b4c488f8e8e0f2c1af94ca8feb6294886446d8fea0fb61f6820f240a08121f6d767165e0814447846d07d9225e299931888db5d9c69b81d52ece167c647814d112e45240a6835f075a16242a0998f26324cbc436886f09e60194446882b062e19340ee96f501fa11b244bc3ad263214cc67f488f8e4e51c41f69767165e34dc1af8d31075a0fac437837113be31541dd9090826f04dc075888f0f1a08142c6871f26fa49fc0a082db87960b6c1f3488f826e01fc0758205127e225c0c687f5111e1bec1e58581191a2834971814110ea4934461925d19f9223e3fa83cb0b02223c53d8a0d25c6050443a924d0b4e14ac92e8a9492930f3c5354897826e24fc44b8c4b1659225e3fa8136911f063437dc72702da530c1b9997508961dc2275c6b5293d11c62258774826f03ac102813713fe64144f984e888bb4e2c2744137826e0eb4bb38d36826f03ac03f845d026d119625599c288bb08144cf83ed0b025d9c29d845d1a6e0f1ccc998ff10ea14ac324924d19fe624404795531a311176bb39207165d0fb6bb38aa2826f03ac03f8205026e2a8c695858118be34c218bc4cd0ab611749c18578826f14ec266859f0e9a649c92b80d30d3204dc18b818d0a3e1044242861d227a4ba41f68c5f1a5e344cc48849b2a7d0fb66888d291a4a1274238888f112e277c43b8c4d07d62aac4cd4317826e1d3492b99270a76087497495a1062e481c62f8b28862f1d3492b869907b62c9c1f68c8722923f8209bc74d24ae1a64c9380d30a7613342cf8137031a147c208848525d22a7454d8a97093254fc2d441379536481c518407f81d60c5c09b97cf00fe1fd45158b2c80ff5f3c61d84652f9e1d1c1e5835f31ea01fc5088a09029a323203fc2110b3e30ec2a097cf0b12075450286972f5a13343e492b730ce1c9c2759367232e5ad42e68405028201fca65920907421c6409182b088cb0d7cc7a89991a9504de18b80eb040a04dc23242db90da21bc90a882b05b5119623291cd14561bec4cb83cb0e8e16044a48b0925c621b443a9215249a62ac2d38b330a564ee459049498796160493189fb306256bc1ab86f90a56287457e8b051292465237dc9970df616041e7946130b228745a0894932022c824cbc997075a65f437d8b3a932f265c5158b3b1242498a4cbc6fb30b22cea2a5c35f133104de18b8c4b026d11964ff89f482cf27fc0b3413783aa065c0758317040a14ec266859f0a96282c1d083a5075265f44ca8997187a1e342c6871f24fe58d42bc87c52b8e50dc023868b0d0604dc92d926b2e361192505ca0b04091f4e436886f242a20ac99287d294134fbc5044a0b8e8e0f2c1af98f5299605040a6927f1939152e0758317040a282c1d689f902ce0eb4173854b1449282e102874707960d7cc7a94cb028249fc6944a09a4060f9427f84f526450c5e18b89dd140f08449384a05899a5f9c8ba49dd81d6081218bc0eb2ece0c5c4ee49f5a4fe58d4023858d099a059c274801d117a4e2a274d27f0e3e1634266859f03aa1e34a3287c10f7a0efc8b998c509d10c5e3cc96151a560814266858d24fe58d4023831713cf059445ec18d041a488c2cf81d50f1a6194c5b85792472119218bc9e702cf1e340ea83bd2cfe167c2c681d5099a1e342bc927f2c6a011c38f853b077a10fca54816724b645ccbf3926b0bc222f431c80210eea02b418b989693cf323c3548b2e93cb012422a49ddaece27746958d37191e459c1068b2f24f60d9445f8877331d27760759767040a1bec4cf8d3730ba2cba4cfd7671a55231615a905a901b0ad482046fb831a08340b698dc8d4709249ed4659a4f622fc2f6c87710190fb65938d291a4a0d7c1d69993078e21bc43991f511ba0dc484593f1077631321a9d21d25c50c461af9538858f0e941d68caa83bf142c10141339b9a16d2075c13303be1bec18880eb1915077e4ee879906221964099835301d60b1c1f68157118a0f3c0ef86a30bd92316996835287db4cb45f642c793ba1e64188865902660d4c07588c507da0f3c35181df058e267a4eec311026603ac68387f5194d1eae5f6836515cd17b6c6a8c2c862317b42c2831106a6196409989dd0f566354075824d0d3e34b22f6c3110b0a) (ReplayFast.packedGroup 6 0x18fc1a980eb040a5b34238876e86a7004c1a98b388c7f348421fc43f0c7e239c43d858100262d1c59f90b9160d239e009863f06ee43dc463c3db13c521ee32c843e8c7f03ac10296cd0c7d1dbe0098b47248e2d1231fc01308b610fc2388b47168a658c59f44718026312cc2e8d5c88b73e94048443f80262ce41a983c707b63e947e9435381d6004c1028d5531ea63b46a996cd193505be38f816e80ff1d3431f871308e1004e075807f00260d4c21f82050c321c7c37c88c30ede116c4738a1107a2071c8dd8c8c88b71dbc3e486190e3e230c22d8c148edf186438f876f038e230cc2782c7078e46ec647476fa79a305c3c986e1293d1866785994d0ee111c691598e4887f2da410243538026277403f83530c3210fc238997f1a5d11c621f83ad0792071c2c499692376322221fcfa908e265fc2c49969087d11c67d491091076224c0e3858932d21d3406287932282525c23887db2bfa62fc50883c923761a64389874d134229eca7294a5192a66bcc8d8c808c33304430c876f32fe1624cb48c37330228723b7c6190b1265a422d461988e21c4c9e6874d0b121e4c3ed98bf2bfa4504a4b897529ca646c2604471b29a233221fd109107e246cc92928919550d4e4ee801300fe01c20f5c14d263101c6a1d92708027004c03881eb13b905be29d930b0b1a4a0c0b7927e83d71c7ca57963507e214ec38f930b0b1a4a0c93f96cd271605bec62878d25c901c603f801301d601c4102816f018a49fc1a9843f0f1a11c493f814132323224b4581c703d511c6062858124fe58d402383f102821c7c2c6853b323246c44d283a107521f1462097e70d06496c93598de887f10fc93f8141141a2f8a21fc0c5182d0d4e0a08353087e665cc8c8afe887f0c4450b4353941228341888ad882df031493f814102de58d4023871f0a760d4c3c680c514320f2493f963507e2050438f858d0a760dd4cd183a1074a0ea43e28995187a5f9c341929524d646521a9c58d2b9261cc354878d0742596a0b7cbe9141a30aa062d63507e249fc38f858d0a761d349df94a10f0e61dc9a395fd0ede1f0432f91d506f2593c2f08375271501c60628071040a4a340b7927f028216041e6933b165e54dc8d8951f0752258c1668af482df49fc0a0928d06222b7a062c79913f201c4062835302de4a3421f9537166d10fe1b883c9251a085c1ee835f1f650d4e0b781c7251a265c59e416fa51a49fc0b781412c6a163429d872112fa30ac571888f07522f6421f94a9220e496c3a7863906e21dd2062c0711a8a307ca9b8d4880e31e1c102927f25420c9c8d4401386a601fc0758013018a244403841958e9a639443d93b480e301c40ca84712f4e649453e91df14f511c62c081c72c5a0f14bdd4071832a01c4cbe899b309e243c50d419580e23054c27845a818b03ac03f8353002601c406281950b0211c41d283ad1946513453d4471af4e160488499252362456c53b8141116649747bd8a70832b004c03f835301d601c450280c5818a660452c8581032a0d64c268c10832b317c5f540c584322fa41ac83751f8101c60ca820500e211c42c081c7141658b406283c5267623f4971893088e3186423840c58a7616743a698e53032031443d4619b2fa5e9a038c205032a0864463998100e2186429d859d0e9a6394c0c80c50c7e1ad438980f524563b8406e8978918f14ec463897d12fe1d34c72981910f718fc43d4195832a0e941d6998132fa589c6518a7b06be1f4e1e48ad6832b61540ca46a9826e6642238ca7514662abc1e481b2832b303c0388581032a2b9487f8ad8832b16041af8311309a05345f5407194521aa4529401380fe0d4c10c80eb0fa611c400983ad00e21f240ca893f18f506564cf88c680e3004c1d68071040a287c5a4934d1aad01c661b8a1f1845004e0098071032a477c49fd997165906563e4893e80e3004c3e488c7130a63d456f401393e608145128581002604dc59740138e4e14ec2668de30e9a031431f8071002600740ca90fd0d6a527c2b2894324a5289650f8d2a93e727cc60b8a1f8e9a51824f9cae1240e307a3e9c07f06a6086407587d308e308141b985490e4e05b4a6181b9296a11c23e9c3530fa661541d689f30b020f3499d8a39289a2d024f9d3d316751f4e03f89f30fa5286ec918c9e9433649464f463f8a761c8c31f876e9417282c50c91df332e64945844a19a69a285ec928b0a94170f244cd99910366285a30cca09130a60c430c4a0995d61aa45f848c386e61c9c461499f875a282a4c2c32315d10d4e1698352927f267c0e391bd06be49a459e48c795c6231c6154911874a2442236c6b531c90d4e03f89dd127e261450483530b0214ec50c992507924424651931f22b60eb429588b3237a46c463e85a906ae11b250cca1f074a0eb450d83cd2772286250fc1c70b0227ea236c14101161934248846c94371604c138c94943332040c4852b093e2f5a1a9c3533302286c22d8a1894372fac6189831185d286650e8c3688b7305cc188be286a766042c08a1906a658b41e298ff0a5630121a9c37501122f8c3a6859d0b0214ec326975314360f1450f845b08b212441a985a8943f022413482cd2ae64f1cc024a1b8f26578413482cd07863d948b892d694330dd429d9346942f4e4c64f4a0980fe24fc6078a059f52266ec928c9c930b))) (q (q (ReplayFast.packedGroup 6 0x6f63b7844d00260f1c0de83a512624a344bc8d2d00261d1c595835f270a61ba0dec76f089a03ac2c4853710f60b6c0a0895b0c7e083c0c694e7037a255cc6842db80260b6c69a463f8c7e1dbc4bc487b80266154aa58a1d18691dbe226878d01d61624b669423127d113622680eb0b124b1c0098d3300261dbc595801331ea34d23b7c44d01d611c62c485ac86370c6c18e9196889b004cb3b81192f4e1dba08cc0eb0b12004c08c844d10f625fc55c8471146e0634946820f2bee29e4506814112ae5d62238c01310f625fc55c844d01d60d7cc768a7912b60504447847113322ac24bfc44d023203ac2c48787284521ee226811901d6162429b84cd25520844006887b031a57dc4f390fa90f703ac08c9735002634b4009844d01d614dc08c8211238a162495483c70b3213343c681d50af24a9c43d83a1073a0b5c8b38b2b0e8e0d7c0c2932690f711340758537023208448e28a1d22cd113608c80eb0b124b1c08c80eb0b12004c2268ab7146e63d42d68ab8889b281c075439383aa0e4a08cc0eb0b1225fc08c928d317e21ea08cc97f01d6004c4c2811927a628da08cc01301d625fc4c28b6902324f4c59f4119802603ac4bf8985324a61541d08119221220fc48d844d038e5ec4944835f168d046629b8787238a4f3495084b1023257ac87b9784930b2da429b8a5f185a2b9c1af937510da48549448c35282247124bfc76f002659dcc2a495f842645a24a1c3270652465a488c14112b523f641591f503c205143d2479d8b0e20ac8fa89e923951d5625893cc8c7f004c31f8755106a21b490a986f09fe13d4595913719151d5659f814d194118fe009879d1a59137e075937b0026137c54f447188e203aa26fc0eb2f1a4dcc0098d1500261aac06e8b2b26a633ea238c3a10e321e347ab4353802634d41e7876f01b207b441d889319f634540e2c6ab328104de24d86ab1cf503ae0e2813713ba14f4009847101d60d4c1e5863f0b0224c41d292e3305e21b443a855d242a49342d3852b09be4a3c1678c5089bf1d1c54998ab2f362a92238c47101d624442c08013038a04dc4ee853d06a61dbc9e5824d324a14ac63f86ab011657c46494471838a1f2409b89dd0a7a03ac009859f031a0754106922311ce1d54c5b807d028205940108a0d1339071607584df128611c426f8219026e277429e80eb06a616743c981c50b1a634c0638e79002621ec05b8c3f324a2f6a0e2c4df01d623f40e2487b8026257a26fc47112f227741a984df0cb307543c983db326e27fcbd244df8c7e160400980eb026e0d4c47e8a9f1a660f1ccc998ff10ea14ac9268cfb0b52624432584911d7a3452238c13713ba004c238876f01d6004cc928c8a88e314f42cf818d03aa0834c90922311ce1d54c5b807d14424b9a075c0eb13ba11c409b928d033e07160098e66820b14acbd440eb826e041407589dd038a11c61678352838b07149468581033e004c48c985909bd07160b6853d031a0712075c013026e03ac6a3928d1aa60eb4c2c8105826e004c0758105075a11c46a6928d1ab911c61d681d506a6004c3c983db326e19d46994105878e25e41ed9685026e64841ed818d282a034c4ee801307ce21cc4078c51153e02dc082806510f104de009813708e221ec59c8ae7168e477c1e8865912fe6494583497f81d6258eb66820490f721ec625863e90f711c409b8013186a4d346aa447188e2004c59544738d5611ccc55447188e2167c09b835303aa18fc93d88b724da21ec4828013189632a243dc78d01d6004c102858d099a1cb41de94a90d021a24b6e839b078a558c1d48c4b18cd11c609b847100263554c7a8d5287eb6434373922e826f04dc1a98fd507ea0f1c4b180eb002608141d083a5075a1964b66887a92fb0ddc84949638026558cc2a8ae690f726740714659968a4cec619413780262ce47ea8c2701d6081409b80131402280c1a983a1075a038c6a9435386a6004c696435392fa19641a980eb040a24fc43d896292fb19641a980eb040a258c2c0801312f225fc4be8a1d074a278453c497f81d6004c10289790b024a344be8a1d075a278455b497db0ca08344d14979802634d24b1c0131aaa28741d283ad19364a346a9495f94be649453c4943802630d4c928ca891cf063410690fa8cb3239c32c893f9262004cc928c129263004c64548fd802623f2488c0131936649461348e7802634b41ed879303aa64dc1a9818d282a648432c859d01d6081429e84cd11ce16344ff85790902147c3a8890f2daa43b43fa92e12f1d243e3c9896b23e65342473c01306a6648431f83db031a50540ea86590f26260c0c995a111ce23f61d283ad194d239e2c088e7094a27f4beb984c91cf004c54f465981d6004c1028353251a18fc32c887b185a3ea46ac487b8b0203ac0098205251a21ec1d6819f186651341668ab690f716043b781c713f51dbe0098c128cb316040758013040a05b4946818d0cb235641d683c731fe5fc4684465981d6004c10289831302519c3a9992107b64a3432c83a1075a3bf455b83c7227a129423f90c28cb3004cc9080eb040a05b416a94670ea62604c908983031a2aac1dd913d08fe42c4bf884a5093e2a4a202c72f080a402a31fc0131a4d0d4e0098b2b0cb20d4c0098b3927a6309a21fc7290d850d4e009843f043a0d4c87b895e86a7) (ReplayFast.packedGroup 6 0x1bfc2e0c74506c21dfa230c0eb06ce04fc102874528950516102813f90d2170409f8145251a11842c498bf12ad1706230813f028a4a342e083a517c5170629b8589027e16cc24880fb01d611841b085c10f32227c602978b181603d43b780dd0fd20efc77a476f816e302c1e3999d01ba20422e0c0eb06c24cf409f85c126e6118460845c181d60d8499e8145027e1e3484286f90ede118494683c70b811dbe230813f0f1a051494687990a6e1624266859912be5e34c6a90850fd21c6462796f70e2e02dc4ab47178f1a3adc74587b71d9a09fcc8a8e9e8b8303ac5f58c0725c614c4bdb4461b37e05120ded86f0d3e4bea0a2c1452d9a04fa0a2c589028a540c3b780eb06c211842c485ad161603ac0de96f9160911860a285892a06118407585890b5a346c43d4461942e16242d698ed10f50516075893108c20dacb7c81450e2e118409f85370b1217043ef80eb06d623e45f845c1828a24c438b80eb08c20dac09f8537042a47145f885c11046320a0a2c9310e2e11840de80eb06d65be42c485ad01d60dacac38145250d24c60de8c890e2f11841d2814d01d614d498c446195fe1c5c23087c9181a24c2230c71708c204fc29b858910f61f7e83d91c488c303ac1b3813f0a6e08548e2846114211c5e57f81bd074a1c5c3ef824116511f7e09f85370422471443d47179e1a06f409f97d30a6e16242668a0b0f0e47142d980f709825ae438b94e50fb61f7c28c92b503ee07f446b4a0b942e03ac68d8a0a942f06f45944a0b81d60d9c1d281bd1646282c51d45c194a6170453e4931837a2b944988b42942328a44988a3a88c303ec10a8697092206f41d2846112622c8c505c89f168528262488106913f128c44f4a078a6e1624cdc41bd81d60d8409f8013037928161f2914d3105280e7359332837b14dc2c485b32f1a4dbc5b48799099a16640ea878d2d9a63542bc837702421fa462792a7037926562b6899494030fccae149fd8e4a47aa4fdc5e52cd9129e01584a693af02544eb49f98236506a4f9d99f01d525ae3c9896a93d300a4b5247958f2a59ba4f3c3212e2127762c2933e934b00ac83f49a3a61e03aa4d0c4ab2611267e46080ea80271d5c009499d8d621ab435a800d0bc1266ea5086ad0d62620400691c89333046c96449978a6a461203cc39500f107fe2cd81fe932b158cc9742af807e0aba46fc5351f2522061d98e928e5f125c44046298b0e2d8a09fc13f24e1137e1b3836b15b11186572889f15b904fe46f872f041e04fc4af862901d60d8426f98b508c126268c4845888c31cbc23088de92ff43c4be144df89be21ea46fc0eb11be25fc2c48537337221c4c2048df8e5e137c4bf88df186e162429b80eb337220e488448df8e5e137c1088abb01d625fc46f813e92530f2c07583610e821c64494854f240525fe3978b2c92e760d440e48df8d8e1c32397c4df01d60eb47d5887a8b8303ac29a81c72e020f4437c993d2225137e2e0813f279a12ec45797bf09be083c5508c1501d61d1488481891a2e2c0467e45c1827e170426f858925ee1cbcbdf800d0e3614dc457816d16f2002c915923d11be0eb426680052f7e166490498610a3a1d4c0df824f0652655246fd7bf001a22bc29b85892d422de400597d08b833ea409f895b041e2f8c09f88af01d6256cbdf87570e0225cc0a085c110de237a4b9c5890a6e16642669693232e46745bc916d1e7e1d4437880052cd210940db495b8f261624a118b6892630f4407583672342448c533814110e213dc8cb88ad29e904fe498820f027e256c617886990d203aa4adc0eb027e5b24498820f18212386bbf88fb0bbf21dcc7b413f926204fc2ef80ea827f04fc4ad489f81d6162429b9312827f24c4107813f01d621a460a477f878e453a314c0eb10d229822efc86908c3083c60a413f81d624c4107858912fe04fc97b86f92d920f1c1b08587075a0faca86886f0aba20ac0f1969107760dbc44f908a827f03ac1d6897f0eae24c43c9820f25e216242cc84cd11c21c0446f886f0b8205048cb919d0bbe3cfcb9d87510de218a49679753230604fc2bc802108c22622314c0eb075a161c47083670e0254343bf86288d470d840754629875a161c075875707d62654a86886d10de21c42ae878110ba20ac8fa88ad03c61e94a2a8761016602d433b86290c561d14b648225228a25cc1e381470d460d524cac3ad0b0e03ac3ab83eb10de21c441585c1115a078438081c72bd24a2c5f0497f9262083c10980eb2d9229624abca73324a29620a2c8ad2ad205143b0493181d624c426f895712fe26163868b4092ff255c075876f16920d844bcd6f901d518fe2c4863e92af03ac1d6895b12ae1c34075495b875a03acc8f977492af3eac5a1493f88e20852498c0eb09be50444988a39156663bc55d4931875a137ca0880eb126203ac26f9411146263bc43d4931946a2ad4447c36b25e921eebba80ea904b4f1cb8644df8b12137c2d6821489bf03ac1088361104a084426f48258ede4cf4574476f81d6162429b863fb37221c4c7844df81d65b2456f80eb075a162429b99b933991136075836b0e0220940a6855d0b825a6c478945481d703ac4ee4353831249cc88442db8e5e0ffcb5a41bd8dce37f208cc0d901ba3072075c44d023203ac29b80130ede06f49b793732f1a0d4c10784df1a69)) (q (ReplayFast.packedGroup 6 0x1f5427f43ad80260fbc0cb8377058e03ac1b58868862303ac3a283ef01d614d41b58003030a63dc1e3886d10e243d4502882110ba4854456926d193e052c1aa928912525094867870d0bce10acad242c793e60b1c0f58311075a03ac1f7836b032e000c167933d08c230a2188c2c703d60fbc0758239030a1d1429a836b31ee0f1c4368a051042217437c814106a20b5c1dd833e83d7000ccbe83ef01d614d40cb80130d5207ac0cb837706d6231c5f442c781d611341d082c70e8a08e435180eb07de267c45b88ad31061be4459885d06d60c440c28141078e4acc19f46a381d60eb400183ef06d6239c6ab444d87de065c001844d07763f3c166821c889b1a8c00183ef089a24c464e444d87de000c22698f5193d0b1e1f78003058e312ccbe480190023a22498c14d141a355a494c74506c21d9248cc6f90dfe4bdc10243ef93e60fba434c3bf21210fbe434800307de303a38cc02900da59cc4f4470b8006303a1f7c71907de642c07544ff877e1a2436143ef8e3213fc1f78003079e0ea407587c9031a075449480df12320834911986511f262dc3a080c3004227dc1b0870a925307541e783a901d61d043e4818d06c22464106922330ca23e4c5b870b01d6000c1b08c9113ee512c03e8d38923303ac0018361079e0ea41f1886d242a50b42a788e512310fbe1f7871891f30034074987525a501f6044807c87df03ac1b08003189a000c1e780eb0e820fa4436921507dd239eb7c82cf1a9d0fbe167986f1a4901f603e83ee91cb02dc54d489f84f20b5238cc9f30e3121ee251843490a314f403e92e711cd208e35a87f51e811c6607583610e3213fc43d83db10220dbc4f14811874a000c643471981d60d841f58871115a21b442e84ff10f60f1c00183db273e424c1b781af190e0f6c07587451ea6096c841902705ae0c3ca2a83508e071df4c0b46a3933e22fc43b98f701d5177e1b0838a89ff27cc0018b2688e7505408b821c88c302444c0946713062aaca78821c839f177c45f41458e064f6a09fc5850409039e2578936800721a40758361000625e40a24003827e039c0a280031821039e0a2800301ce1184c6a80f90e322f8c351969114b104fe09f8205028a000c073846117c613fc56f400381ce4cb409f82051426000c0758d051651000e073937b039e000c23980e68007039c9b9813f040a118457e8a711326635438c8002839f073c073937b08e704fc102847309ff651478c447381ce1e64c6a87e90e32679435141cf81ce4dec09f820501ce1e6423080eb14e62bfcc048067029e6354472819a828b039c2c58145317e03ac23981cf10f6039c2c581453182004c0af813f040a149c23084ff029e0dac78c86f930fa20447ad909b064e05d2408d261228913fe56c9261078e1f520e7c1450422039c0e797e1028911ce0a280e71a06084c25d94510a124dec43d91c727621ac4356847324c225d4bc84473af7e04fc10284c901ce4dcc23080eb15b22f845f285930826237c40e87cc86ff0f6c33a4145878e204438c847301ce1e342c58145077a4cb427f83dd2d1a0dfc4f587c289ff13fc16a414590221c641f38873101e039c3cc87e908e6051407585270f1a162c23088232d1a63ec1bf87ad0df227ac3de48238a862fc453e820f30da02dc2da80d3141120461e380e7077e03ac0a2852710f661f43eac6f90f5b1d141b0914e89ff0ef41ca87990fd219d462286a288e70f1c0a284ff08e51a8e1de85bd819a3ada27fc0eb06c20fa443888ad01ce0ef407585272efe1be4c3e977488e71184075801306c20ddc2398fc121260f6c10a4473941e2c2a073c86901cd05f629386ff09b9039e4088473042605f407380eb0b7a62fccb6958909fe12446049251185d16f640880f908e513fe2b398b708c2323406f89ef0fa911ce239881102fa039c07584ff1a0a30ba27fc0e708c2083c07586a32df23f041b78ca288e7039c408817d08e62984167892888e71eb4351939101d6039cc368543041e051429380d3079e1d0409f83e52996480c4368871028215644469215115a539c239995b0ec6015434c84d71a2e12bc2da85631c1258cca0f824f1f863e0c1bd82b71f2d0d4e3868b2c82fb03ac073813f075a13bc10240e781d6204407392ff01d605f427f881101ce05142c2852708c229ec1e6874506c244241a9883722b60b5c319886d06de66742de87e881cf204427f817d028a03ac293846101ce63ec5308bef01f20d8461798f10e8a084c43888ad0eca4a2c3138c0901120dbca4e40e7957630dc51180e71955204627f8b2d262a05123efc2110121039ecb980df01cd0b2e35082ca82fb21a40be477f8cf26764314476fa59a0faa0bec14510f613fc60a876f03aa1e4c1ed993731f603ac3bf83a11dfa53444c282d70e3209c413580eb0a4e1d141b087df05c205f4164c1852ef105f61b0874512820f1c9ba977910da21c40be8851115a50543b2928b01a6189c59082c92a621a8459947dfa62a65aa3bfc3db0ede63ec07d80eb08c20d841f5887124da1d6458483c72d0a0b523b7c79307b607540c9898101f60b3c7478c5289ff1dbc0a241838a8606341078ff11f9e4dc439a417faf561d8a001c0eb06d6053c2c28527262e0fac27f817f030621bc4389479105618cc93693590e0607744ee819b0862000a3b7c0eb0a4e) (ReplayFast.packedGroup 6 0x2a02395c003041e2f7c5ff8c012d8e2fe238bd271041e1c3e0018bf48e0f14dc3c680f7099a162c2cc93732f1a1c5cb5c40138026179e0018c42882b0f647034013802610542f380030e0e4e4c3548141029a053c63b870ba4fe31ba383c19700060ddc9c9870718ee31d41b188688e0f053435445e7882a065c009800319ca31e40a6870719de382c678858b0f1a0efc2f34707800631e41ad95968d53071c37e944110524c9220ac3110026105435446fd87ae443a20ac799082a1fa230cc4cd12fd09368ec96cf03ce000cb2e8215162e0934258869d1621105630c98d52a6e105230cc003163a150c00189d513a231e42c5859908fa4764cbf861919b91aa635480128ddb5104414419f8e8a067a361c21324091aa60c180030d474e4c66246118e124d0c215d2db08550c5e00193931635052e58d83d7029505660cb8316802705640098003188618446388bdf000631e40cb86a302ea31bc0a783bf1ea11a8e22e800318ea14dc2c5800331aa1a8a308c003188605640098197029a18445fd86a90d86000c4de8377077e27d4c8846c386b621a2354c01302b218440a68197043a3e3400981590c22000c5fd8c430b1a065c10e835b0f1a07541df8fb106ee14ec38f86c32b9259acab0461180061844621469b8d3e1aac66646118b1605340cb878d077e0d6c84883770bcf1f047a885578e3e05d2230c19706d243da21bc4371ef90c5e102817508410566009846102b20c420cdc495300105660018bf5000631ac0cd81cb03061df40ac82048337066c0e5c0031989066e0c185890006066c0e58415062e626c5404317800632b4001831730ce2a0218bc003197614cc3be869d08261fbc2ab954c839716540018c3b28324ab42578a7f030a1d1c54185330826548c4b9954c8337060c3be8589029a15042cc80030bce10544d689b10e8e0d6c0ea81cb195a0c5c65d84a908321a7c3e5891524da1cac0cd43178e8e1df418b41cb8e8e06143be8595029a14cc0e544158006330218bd1e10d3a12744898915062e49b4a3a84f32a45072ea91954d103a207c2ab81c90396485445293fd0f3a1f2c30884150dfa1c1c05a869a8bcf16243639419255a12bc3be814d000632b44d689b1197614cc3a385e72a45118600980030d5211846718c7119ca4e3c67046a980062f7c6008c03271e2ffa352c701029a4ff4478881f28ad11860cb800306ee118410281752fb61cd40a78f4706c643da230c00308c2310a2f3c587103a207c90a91f527fa1f2c3d486fd0d49118623085370b12065c1bb8003059e16dc2f38c750d4731cccdc89152511179e0a681850e8e0d6c1ea90912126179c1bd81fd10be413c77782b506a9196ecdc89148bcf20b448a99a088c3000c63c8cf119de0d6c0a687012ab1004e00983110f32000c2cc87e90b1611842a091d90bce4cb45ef897112de65fc5fc861982ae1e341df93c50f82376c7a8868b0d0606bc0d2926b269647222f3c00315b6000c4998b1d15f624d4b67858b0b3263543c681d509d22c5c0ba8b870d3e24f2230c0eb0f321fa4001932d17be000c6018bff0e8263545fe869f08c22fe40ab931d1136228c90a88330cb5118600198d517fa0efc6018bff0a86162c30c85b5092211845fb917b09622fcc2f38a5488c3300c5fe869f0a86119c3608dd50d462fccbd6846114a91a8e3a085950c56224420994c68c33000c6018bff042618645f98c0317fa1a7c52a846117ee0f741ea835d21160994c34461997fa084c52a8bff0bcf128c1ea916e88c3119c06e80f50d823bca226c7090857161c8d943efa3d247821d4d2710409004e0098311800632fa163c901242a3e420f5c5872575067e1ae944a8027004c001819f15b630046018bdf17fe1d1c2c383d52802244c8fa88d923662fe437c8618833f03ac0018c6b2722060c1e28003337e3314a4c891311b208120c1c003198d03ae0018b0e80271d5c00180eb0026083c93896e30305004e0018c011806004c5ef414b8b0e1c048fc40eb80062c6c57d8b1d0027161c38083d523f1000e1f793d301d6667c38580130296000a0bdcefd29f21eca0a5c1d5133e378c0bd83bd116e49b4459885d01d61d140a5417b858e0fbc0cf92068007004c1e38003058e0fbc075836b31320f6c4b58efd062a424a001c1d507de03ac1b5817b07520fac0bd82e70005052e3c682c701d60fbc1b581850f9a0f1c10283510f660b5ca7c839c800703ac001874507de21c445698832dca179c936886d10ba21bc1d4853506d6061498c87cd078e052c1a88f890dda21643bc870f31ea35444ef87f682971b1c1f780eb0a6a0ea498c814b10e249b4a128185115a620cb7285e710da21741b583c70e1a0d54ad2842b219e5dd20bdc0eb00061d146f182c707de0dac63083cf31ea06145098c53040a1e343d983bd29f2625c16b835110ba21b4c20401393e60c4440883ef000603ac00981eb17d263dc1e390f48027004c1f7819706ee03ac1b5820502ea05ea0f5c79303aa07ac2ce881107de03ac1b587b3121e0fac16b886d10ba0eb63a2818519790c464088310874b167ca1442c7858e0e941f796cd262a08121d2c44d075a27cc1d283a107de03ac1b580030e8a06141e3933d07d22fa467a886c889b0eb416389f301d60e941f7853506d6000c64f83cf2df2284c64c82050b1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41048548f510bd6183c10f938109ae212c85f886b2e561d5c3184099a0b619cc6ed8ddf013638ec04c90a924b65e4c0029271279a12440b0858905723bd20b0c0fd02c2292a15cc09f2c1e0e6c3c6974482c303f415e8a410da60ae43e54099805a025c04c821e813700b482d809704ce42dc2f596410133212440380be8127026c0b0893d0d5215942b3858b0b120e74049825b04be08e4a498af721224e9485f907516fa24ec5e84093927a38ec82d90bb04f2409415888f71082213474480930132032477a800500865e0cade46a9af1617642d686c110b242f45da86ab179d058604d8427217609e41478293204a3adc9d788491096220c3fe886b2d5a42a40b08e3b312a3bd4498853f084e5e2c2d985d92d5211142d6805d04d221644084161884e099c12b8447216e410485886cf2195026e85d86a9121e026c0b0882d175105862c4890f204a09e41498eb7005a4ebc424884b100e220c46a81611c7624c61c790b10b5e3f3a0b0c267283e42dc85496ad085a02fc4fd90b1012a42f4b578ef4813742ec48790250d5209e40b0905b127a38ec41688f714962e2c4988841258e21345ac8e8901365a7a487d16d121e2e4a416c93d1c76416c85d8279204a0ac447b882d1082212485e884d11063a24049809901923bd4021847f21522694858493da0b6097412b82b1208241e41c6c2b51de9058613c828f04e20a4c8128eb7005a4ebc424880702c24b1c2a192cb0b660e3471d89211dea2664be2809f217a4104406c2c121410e36bb48ef5012a02fa0b0d3af109621ac4248883100e00b42f886a9071a38ec40690a912423bd40b0893194962e6c0338ace82c34ebc423881b005a0e3c858816108fe42dc36490bc9243025407e80b882c309949e890232122011c26a8f51060606640b0480dad5a29140338ac6871f040c522438d84c6099c12b9091216e4104307880d0d9e1b241c790b1217a0e34b5790a1057e3bd2406cb8b159e0dac316438f9bb6377c36786c9216242f44ca838f068e42823d5c80d1de9137e26f87aa88eb11d428f490f84ba097c44448e786be248246cd6451de9231e23f913c91370b3c06647d78d6a1f5a448c2c321792226c5690b690d3162cb8e485f8a7e636242cc6c1217a1e8e34f87a2905b0aa485d86c9216e0964ca9481fa9823442408c26504c6096c12a90b71c76409482085eb2c8e56e486547ef8fde03640708a828fdf295406e8bf68fab2eb4cd28baa8bb31f542ec47eb857a416a3eac0f51dea03640708a468bb32d4c51e80f50bb11f365c38f508f975c1c1f347a3979e1a845dc471784fa3ada383ca4101b62e12376cb8d0dfe0812361c6930a4a42ea354d159098242c234ec69f15a914965d48bad0cf22d92198c33306625b9a21bc0030b0e33120acc0670a6622249368436827f150c090c18d2729004e009813f018e04840ac83ef000631c2009c13f018e1494009413f8026031c0908197029a3d440ba8317027e0fbc188413f832e05347a88175286e09e4a27813f1d6e163413c93cd0a6e2094812828b04fa42ec82d86e72fce58f2308c0231f9116f67e489871ed51086752900f0516423218bc317018e04840cb8013000631c429283ef02ea1084637452584f2000cac78a6e862f004c0908197018e05347a8831704f2000c671852519be19e434990ba8a4b05340cb82d3027d0c5ea1b817504f24f34412902507de513c75b828b04fa42ec82d86e72ed504fe13c8003150e087405b8f130a4a39ba063c1210026000c18b85bd18f231c40cb82790006031c0ba8c6f029e04fc3548bdf2f9e1f34537413f832e31d41bb83631e91031e3c6858b0006031c22e927f027e2f7a063d2710a6e000c2cc819704f231d41bb836333724abc5ef821114de031ca7045bd802609e41e14525a86e513a18bc01302420c4413c83c3029a000c18b85252f9e060c3548bf48a4b0c5c0a6819708c20ddc7a4817507df5044938431784f20f0c0a68197062e476410a845d02ea03343958e62862f065c1bb846104f203343958ea8849b1724ce4414b8a7a4f1c7b287ea82430484188413f82821aa2090c18300260fbc0e3814b02420c5c09f824d32f21cac37681e2862f65fc12641218296000c090844d01d5048644f81e70242000c1028c6b038e000c96f8cc2824309e44128b6924e24f344af81210e561c1a0a5c1c703ce09e400183c302961fbc2de87f7062e14940018cc5027e1e8a18bc27907861fbc36183168b7b000c5b08b6915f62c6c3088b128a4b4e4c63b414b8006052c408844da5fe330a215c42b0c51052e0018b1902962bea1f7c1830026000c38b85bd07de47641078bf487df1f5413c800307860fbc5ef8c0117f21df4454844d09ea14944808bf3242a1f2c40f8bfd0d3a61ac5fb481f96c21fba1f7c81116c2619c0018cc518d608146608cbb0efa0fbc226481184f20f0c3f747f7998219e466247ef84f203343958eb68fab65fc13c83c30faa481400182790426563c52a47d58b12083c8a045bd84f2000c56d8afb0b7a05d45c387d523b20f0c7a847d5800609e41088a2f0f9b02dc0668e628b7b162422e91410422000c51780b704f20f0c2de471780261c5c075472b80061de238bc72b0e2e3194001820f04262f7c5ff8a55306e2fe2395c71704f2000c1e197db0e6a1cac7e64779816e) (q (ReplayFast.packedGroup 6 0x42a45c9849f085a17645d4409580661b9c81280950d2600c404385a1121e111c85480931d6e02ec13e905b2c7a180498390bf040a3f3c26b8f51007206b413196f281772d9404ac031010e1684019829520b61eac4af90bc81270aa40974031806638ec018860505460c9485e809321620fcc06089412152524c29c825f04a21164820841b056e0254332905a812700cc018860505461b9cb9986910cc202e40b080928173524c95093c6812700cc37380310c0a0a8c19280870b42113cb99825f290e14249d88033006218141518325217a2ea434f8bae806338ec0198087204a00c485880931d6e21341c790b7048a109c05c90a90bee02ea1c7ce3b006242c40498eb7020600cc4269025086623641c790a90c0617ba122c6e50bf20964b1e862f2082416c15b90bd059a492a049c03100660aa4066810f1dea024c12284550086180c0678325014219f2122cef5216200cc92590bd223211a45d14093806242c471d8245172500c671d9025005200cc373821f1d6e113c21380b9215217dc049827904fa17bcabf905b0c0217e4b2290bf216e3bd4c4a87f91086632c01882e724ea43b47a8444f80661b9c04385a102c2131a1c7c0292cc627a210fc12305520332060d16d043d02563028227310e1a52019c0c10d5200cc75b80952162291407f8ef51f9e027c85083c71705030685d80331d6e02548588e3b071e030485b86cf05a62ea2060ce3b089e097c06047eb822e3f3a227d0bb00663adc04a90b1010e21645c9849f175102563f5809504ba409204ac0870b421fac22790b700663adc85d828b0ff6109c223809521511fee2d0890f0d8e1b8485e86518ca2590a3f5c16100663adc71d87eb1dea03f452247eb810e16844fc90bd0fd609447e79041013e20323f5c0331d6e38ec85d80870182232c0b0882c818300cc75b90bb084e030449d90a8806742ec04387eb0246043c08e90b11dea00cc14c905b056a094482040339c764094019827904fe416c050915f019e42f402184a721511fae85d8087019a0a4c49e804d819a0a84812829320b609e42d08e3b006600a485888f710921ff40268ef5009e0af485e86e10f97131c213806d032e08747e7404d819a09e4150902511ee212c43585f10526416caf689f9215242f402682b7098e410421382590c1a42da36dc6db290519f63f590bc889f1ba4227890e8c5f02a43e5460d8d925952026c6c70dd21b8485b90bd08625952019d0250c1a42a402184910be238ec01488f71092212c3fe88d510d618bc02685fd0c0e42dc85f84330d9e00cc4089090809b010c71d9477081e109c29c806b009a013c0288ef5208209648fb95bc8c5f03ec252913f126219f2306d0251c7610bc4ed40b9a04a3adc71d80250c06109c2f780b9020642c404984450bd642da2f7d0251c7609e413e832520b642f433296452c7a219c77a86c7216e17ac30698952b4618ba05cceb7109a409401280b9100a45843fd89e9216e0964b519040818340941458e3b004a109c04385a1018242c422290b713d2212440389211dea27e485e86c92b750306812828b0be238ec0128103018220148b090ea812b5ab444188d30bde021c2d0802f13f6025485e89f91de925d6147943492e703fc46c495f856e095c82047ab93f2095c3d5402f805e458c1fc495793f642f24a0c3f70137097c22a4093810e168404990b713d2212440389211dea27e4b228fcf217a416c04f809a81271b9c42680870b4217e4b1e905b012602e440291612c8d024e07d80fd09863bd423f8259012502ee08180ba9277409414589da9263195c82d48d9885a2362487c129098d23662f480ba91971b1c71d885921621ba437090bd0ca242dc71d88cb215245b4b219024919718342f2843130be220c465862e90b3040c42c82d31521216608186c7004a10cc21790b721521b7c8b690bd204a194414585f122c9213604b809511b2416a416c5a1098e42c408187cb953a127c5484087810e2e9a361c60328ed0916219842f216e091485446a9824a3f3a32ed16d3159176637290b6843f42a42178b92810f087c1698086843f021c10f81250252044c2dd93e70a164ffc5a896ed1755087e043821f318e562408b8ef5223a09be5d180e116a1087e043821f0d861e642c5878d0f821fa4c5f87c30c0258f482d826f204a09f475b811f024616e2137ce3b04b645b4ab9825f21223d4485b8199315a2b1210fc2cd010d05860958fce81332d4406d8ba2810f021c04c8ba7019a3adc0b0826f043d0ae63a0817e84df4ab42c49373084e1b1c325826304ba095c85b90911e764094820802d2196232442198cb05ce0c14a9a421f82c2021c04c80cd1d6e2e9c10f84af0dc242f437390bb04ba1764812886105162d9c3558b70843f4f34858941f21522e4c2168267216d058671d8099019a3adc5d38087071e42c425786e1217a17640ea8861043e03f47e78ef5013e42840b082bb20b50586a7c8160843f291c3558a5082c3376c6ef80fd1f9e3bd42d791930f2e15e204dc2bb214102661678087974e021c16a4093b2a642f2043c27901260a5415482a320b63adc812809701321aa42b285670b1616241ce9743010e026cb438603000a538c85e82b7049e410204dd0a92f06087c8018841217a213432e826e810f109c047826704ae021c87394dd216e) (ReplayFast.packedGroup 6 0x3adc4268025017a1d9c2ec41358062197cb22905b005e000c6ed85f904be185436c90250d7e121424180d1124e2a244928a8705aa4ad492c849f04f21f744ed8449215103460178003059a043c38b8c4280d700c4027964520b627e415b90bc809f38ec01780031dea04d48208259216e013c85e806b21621b342198469196a4464666406b809e04d48208259216e094481285eb1dea00c432b905b052a0584068404f826a410412c90b704a240942f58e3b005209548488ef5009e00c433f905b0cae42c4219806b0ff2210cc6585f506060bac85f8f511db2420233fc2951161195e018802f043e3adc71d80030cae09f4bf241359dea19fc85b88911dea38ec0188135056a416c14a8093118a0b540968981042e065ca0390a90c0658f209acef500620ad482d8295026919fe77a88911dea00c415a905b052a492a32ec10101fa42c410f8eb681a3034401846578062087c75b827d2c8221243fe89788cab1854801465384f2520a068c0d10d250ace40682b28c5b441c066438d9dd209f477142218442257216ccce700062f2a086c10d31750afe8038d24856742ac719843121450a4e679881e8443000c4dd4191832262e20e4c6650391079623c92a683931e34b6e41878a2206fa068d70f030e158c2b980d0830f1a44331970e828f1804c6740c18bfe39ba026c68b184100c60188251204a42ec026818701263adc145803104ae38ec0178003028e310c16680c0830f00c412c90b7217642f436482571c7601340178003028e337c0c38eb7051656ec6218427059a20b20c3d0bd0d9200bc0018293019a53e408781231dea42c424584691999051e017800305a60b3c0668c4302230a2c75b404d809a094401840c1914e051a026d0250062095c71d905b217609fc12c90b713d221243fe80c10d9242f436790b100521b1c017800318860ac41668111009a3bd454380d70f95030601882512176416c32b8031204a09fc060414783ca3bd2060c257071a38ea05dc95f1c1d0256c2894bc806f09e413b4031a176025485b9041005e000c01b8eb701760974131902521220a2c62182cf0562030436486cf217a42c4b578ef5057e00c2060d3af1096235414585e50c5a232c3ae96430cfe194c8e940bb806e3adc8208095216e42ec71d80bb01821b1c36486cf217a42c40a3905b056a3bd44cc8efd32b9051e85b90bb0d9e42c4363828f026b058416a40c19c7600942f2802f0006030482d828f188602dcad284270cb903060178003050a310c15a82cf059a3bd402c82b3020642844c390b0817700dc75b8095216e00bc00190412176409414593af1886212c16782cd0562235443588a731263bd485880bf12ad00de04a802f000642ec05d811d04ba00dc89f902520b609fc49e8c428177410406082a10082507405d40c1a16e41048128269026a1b2436790bd2162024c4fc80c0826b04d40a3905b01260a4c85e82c31dea043c16a4147805e000c13f82b51886204477a82cd2bda62b209ac2d31135025632a864d0c7619243ab9041044200bc00190bb04be099c1328095204a38ec8488eb705164ebc0168051188621044238849059a0ac443287fd114e3bd409a887f2162231c4c941358006270c4658059196a02ccc1d80670fca22fc1b681c9028e0b640c381348cab4104110802f000642ec6ec8ddd04be099c8128e3b00a2025475b828b275e310c42482cf059a0ac43fe8655114e3bd443f90b112e6264e85e82c12142261e95e8fce90ff040c43f849f150d229e9d788490ffa275c4bc90b08cab4ebc420828b0052000c4e188cb19ce01642c0852d020602cc2d2838d0fca22cc32a86530392229a04ad041130e1b1c05d810f012a416c14982d4812b410404a80bb81763bd24c3c2672176261c77a810f132601344654993821e226a4c3d041017702ec448498580ce383a4bfd0532c263ab24bcc941312925ce30a88c692bf39bc07e8eda9283109c26340599496000c544405780ae016249dc0510bb124c67078e6f02063f12462d4f90d82468ca1a88c492432e1c57d48d980062b3a469cc89175233044d18d2491a3063410544bf897e1baa465ccdf00062f0a103c21d040d231630e848890b3128c59a480d901a2162441c7151339216685284331c612036216842f1c691fee3fd90b2900f201480282ed1e49201617583031e691eae3d590ac8c5b183c2f5862d2b7259023fdd01d04fe41523ecc4cd0fb11eae829827f20351bb656a806717411aa638991a68cfb1bb45c7466199c631c4a948cd48be30604c4245ef8a1e15bc3ed45d9804a01aa227d493088a4f321f9cdd71ba2135c6c6438f884e13021c6c5f111a223da122c427081504be07d80ee8183231477a40bf8dc22664463995d0c36519a05dc09320b60e34049905b012b3f3c04f82b32141024e3358032810f021cabb9640810f00b48c3403385265482018d0a107120d14840402f80620974019803101263adc4269025012a42c404380bb005e42dc05f827d20b6591477a80ff12e642a43018325217a446423486a9148d02fe05d8b64805f02548588087084e4094019803101263adc42686e50bf2112cb1e90a920b609f401740bb812a42c40438427204a00cc01880931d6e00b44268279017e20148b0802f2152112c85b85eb2c8100be2fb802e810f00cc018808724be))) (q (ReplayFast.packedGroup 6 0x8d2090c121006216841d080c709de2e3a090c03100d62e0c07d83bb18861cac06683a11cf2083c1028cc503422fd2018d77500d600c409a8121251a49c4107878d210a1be40018b5116ee0d9cbcc4121a4e2083c9e684b50952048209ac06b006225e409a42b980062d3c5a585310bb105f60018b9316a22ddc298956c826b49c410783a1026a267a018d77500d600c499683a1077a05f409a891082fb000c5a889e316ed04860018b51175211bc5d14031874201ac0018543175a08144b986ff02fa00c4b6b814106ae04845a8406b8572330c15c8b0f057216841d086550572331c1dd82b908721df407d8c4307422e0c035872b040a1e749e6880b12261244a1e82c5280510e615c85a1074210e40638b8288730ae41a9c3bd19890ae61a9800305721b1c33d42b986a60e8434883530572000c1d0867f0b162b1c5d1978b08722e4a33fc00315a663bc5ea4657877a2eb21a9c35309f7000c5d5435387420d4c7d5977486a70ae400183a106a6602427d8ad517722f3c1f5978d0cae21c227dd80900060e841f58871115a2ea45bb8ba32f1a64b41024353877a0d4a15cc00307420ae436384fb0cfe0ef415c83a130120fac43698e32ee919fe15c800307421aec5d5800330120fac43692150cfe514c5d746bb85721b1c07d99c48cff000c569934917a90ae600183a1141a19fc1de8bab301214c43c6858b092e109c23380fb2eea0ae437c83770f7a426437384c08d1703dcb5c467f8742282c0018a0d07421a2c33f86bb17a519fe001842706a61aec56a86ed0cfe2dfa345c00317560eec38b8003141a109c233859907420d4c50484cd16d20cc44a181d50d1628443be8ad50dda22845b84a1181f6033400183613276405c754904f04fa2dc2507c70d15a5283600183a1141a283c35d8ba0941f162c00192ad0d762f3a506c3a10e2e27ec9568a0b8b1228260018bad17562b1c5d79399040927ee0018b9293ef46e4c22481f8ab2207a4fac0db13dd27ce0d7909a93df104c298859703121d147c291ae93d74f94aef948893c70d9c1e897b53259277e102806b0b061bfc2af818118b22dfc9cc8b728abf2d342af8b5e911f0d7cc7340d1a79a0e841dd82050dfe277c78b80d10bea2e42068c88f01a1277e0358b4d111e2d7a4e8cbd1000633b24decbb7000633424d1cce900062f324cfcc0100062d724cac74d0a822db419487768873019c299836b08711cbe6768cd10e5e30024c9c9432351261e1d085a1018d20c63be883122ad1d6e1b187ea8e5f104c24b85930a6a060406d8f770e5e46bc3ad8f848cf70e8427dc67b17a510e625183eb087218ac27d887092f31df41d0993a92e7160c102490b87a26542447c77d0006242c4478abc92170f44c6b846888931124569490780062b2c5608367006122861b589732fe504fe0b0890b120e22844569749028204fc1ab945a92e74c84a1249678a52053c0ce495f877e1fa247ec58711f9255e2c49968927b26cc0018952927326bc001895092232fe40018b54920729540018a3c91ab2fcc0018b4e918f29fc0018a429163128c65648a798ee0d6c58d489186c62c5a43fd80b21ed1f963f281e290df2b6c0308b188fcb07742c287e490cb2ffc1b48bde909b0d746354849ab6618a2421c543291921062e393ac907b1a6c62e470595162a643828a6e905b060449c481f893a5d844779455103e1d82352c6a517bd207e36493c890235f6c39a81751e8d20365be8bd115a2054cb8c4803a5fe2d323fed4352b691fae0c081c70b0a053c921929c8fcb244410247cb86b25bea3c0c3c903121cfa3b3c00316a25c0c5bb47438dfe1be40018b51040a66f4a36473f8cf2606c41e855124c91c5e0018ba88db304d45a846918006647c5d7468b870e55ba33fc701286519ee50e82d88cbb236c36b4657a4da22b40018b7f17821c140a993f4864f083c193465580262e0a277c01316e608141ae84ee8beb17d43be84dd02c2053c4809777169917d65c78415180117a60308bf48bb31df43a091f1252d157e0018abd27322d5226ec5270dfe160c26e44ef8efa64b4481816082a30dacbf9887124da22b443791f50c6614d437f8583257254f40b094550f4a13640a887430e7e1e04951867b29dd0346001896706d64ae40a885830dfe14d41f580d102fe21bc43887430e7e18cc8fa88ad09b205843b085e908621e04a77444986d6000c5ea844916b911a60018ad315aa2af4ca78abe88930604401442b942a2a0a193c54329ce0c9ca4641a18dfe10aa0b0c5832ef504d691b886d106902760018a51149e027451340d18a6a0dac0c081a0813b4e6454c406b8dfe157a027c00317422e745cf84ef172d00c62c186ff0a4e4b72017c02f1cb2040c77f402f820203f476140259c7600bc001802501f6013c77a806b006242c4c2d810308aa57b475b4031806238ec012804f1dea591482d80fb1f9e027c85095a1057642f2035ce3b004a013c77a80fb005e000c018826500d642c4c2d81031f9e3adc10e821903f20aa404e944f225d01ae71d804f1dea096482080312c8a416c15b90bd08fe1952027c65d0061009671d8031009e591482d802504b2094485b90250052034416a8279055227a475b8849109a452a012c031009e5914820995500d642c471d8051009e00c409a90b708661fac16a82790552) (q (ReplayFast.packedGroup 6 0x162cc6080a3317e0e845d48bab158e2e4c3a285350c565bfa051c0312f7e09bc16f858b317e4a449b08509254a04543c985030b324ec490486b109765b3c8e38329077e0df41bc83770a0a19a4003801901461bdc3de957117060ae46fe426f85be045401883a10fbe0c54193962d078a0cc45d68b7717060d645d483e310da456c446826f158e3db409f8ba30e762e4a137d529301e08143aa826e866300c416f87df16a10c9e3ef8b83175a1d9c5d543158fbe12ec07c93cd062a1504b169819078a1be45bb83271706081444e8ac6864f2d74488952915790c560ba8377062a43dc4068bbc85bf0b7c1948a4500620454193833116ee2e0c3e58b50866363ecbb385ad21ee2b445be8bd10b1206148f28204864f0b7c19383298f32257a193c11500620c563ab8b7717062eb41b38767078e024410783db12f90b7e13c8a4505be0c545d58b83022a00c4b1683c516ee0e841e1990516a20c6e4fb94fc862b2ea45c18a45022a2ddc01883a106ce0f0c2c585ad16a224dc1e48c5b09220f8c5c9886d2f1627ac5d142df92a6254413c811500620b7c5d5922d07850b7e5c180312f7e2e8c08a8b7704f20e841b383c30b1616b4c738b50858b2a343978b1a82a314dc396868a822b045401883a112a2254c0a88541228226549f3958d0aca189c0ee8491078a527c5d4869917065c241f34151877a2eac08a8bad006202445a8805317050456018815117560454cbd8bac822b0454018895112a605445d58541132a07745d48b8304222d441098ac703020e84b1683bb078a06d639f8b6482a30454109821117060e8432b8ac70a6a0dac5a887450792208450281410df21bfc8cb8204822b05440f3803112a2254c10a81152262671208ac3bd022a2eac298815103ce2e0c5d687430369054608a803116a2083c56383bd02a208d6bb38baa83bb4e8c8e88329062a486a0a8c533006205440ee8bac822b00c411a811503ce1d345c9991b042908d608a8bab148a5e1c5c141dd8dfe06d65c183a111c104560188115132a19345c94115806204545a8815188e2081208acb5100620e841078bab17262e0c56385270a7e0dac08a8bad0b161e1ca2893732f1612445d48ba307d6238443986f911ba1ef43399234822b2eac522894f074205441dd8b6480d74f34102403180d600c408a94d9130d04560358003022a331a09fc4b732d9045603585a10742031c0358115063600c419396b1066a099c9b5411580d6000c587803100d604fc0da81150006077416f82350e4e0b1218dc0030d462fd216fc0033182162411ac9112726336a0eec06b027e0e840ee41b585a606d20eec003082a2fd20dacb69000608140da8b0e827f01ac0018031027e0454c3398c704224f9c2488b0f000633046568cc5304232ea08ac06b00062c3c0358031022a08d40ee8205058b15042c4894326ce56b43b841158df21c9c08a8204846b00c40ee8205279a250cb5a84450ee10776035814f00060e845408cc11062331209fc06b000600c4587813f187608140dad4710df2045698688a31066053c00183a103ba1cac8ab406b975e2e0c018811500d65f3ccbc83a1036a0ae41e7823523fd0ae61af8359158108d6a208b50836b00c4a6c8115975e2e0c03581b5042649c408a83bb00d606d410980f90d2614947f641b587422eb4c798ac68343050493f8b8682fb12bcb5985411e76191c0da91f6827f250c3938f7e80d704fc0358baf158e2e0c522932d07421b6209fc19700d6162c0188541170629145d7813f1726019ca6c8b7702fa58d438f8a032b9245b47278e2d05f238820bec365032e08140ba81531c06098c7a4413f948a2e0cb67937309522ea49a48ba280d70e845d68b8330b22eba018c03100d603460018cc2813b1354001814f124100c603585a10742004c1de847d00620e84035809d01a204fc10983a8827f08149e69271096208443be8003161e32ec4168bf481a31df400184dd029e03ac109813f0bd102760e5806a806301ac0018031150101ae5d5809d00620344522806b0b1662fc23e8b8316ee2d44b758ac680d70e84018809d01a229140d0806b279a12dc23e85a1074205f432a406b8e6a25cc15c8235192e2d7c97f806a8573200c16f4235846a562403082b8846b084c4ef890683430b140d040d1813a00c4522847d042249c40688115975a08145bb891d17050346108936f0a16488c2c585b924e207543c685052e7a55ec33187bc813b2eac11a8115006202749388589148a2e0cc5f80d0813b08d408a80310742027418d92ff16a10c6e51e8a511482242c54c409d846a1e6408a83a10abe027403080d105bf2b0c5c885f5040903461dd879908d204ac0684235822a00c411a83bd058b293c97f899e846b04541d083bd034311245c7409d80620e841de809c822b00c408a92710422291208ac65700620e840d0991d272261b419383c5022a3e7c52841a18742195c3cc81a0813b027452041a194122e0a09acf1d29563fc2035c17515aa5fb47b040318062330c27d80318062331c018806b026905761028c6b2da22fd209ac5a102430e8432a406b877a00c41d0806b0b421952035c06b02424f342c484d50062150c198831b02da5a4cb50975705ce065c07d83bb188603345c1872b1d16398c6fd8ea3005204c40ae88171036209c42382df0b7e) (ReplayFast.packedGroup 6 0x495c34c968e858b14bc1dd8c43019a0e8416286f90e2a1c9439382df2ece5ea445988b522b647d43d28679064e2674c7242df936e31244a542c58776310c06694710e9a0dc48ca852f0afe0e84bd488b3116a22e48ad882b23ea237416f83270cf20b143d486270aba1dd429d820525f24a645a6432797164e745fe42c58afe19e416287a90d321f841e292772d82235216fc52f2f5222e446e88b5105622cc44694710e9a0dc48ca96cb0f2600c41d083db03aa495cc9b869905be0c543138643058a2e2c65a8cd7138a4be4a72855b2e090c561b887750a1611cc88242df8a761dd43138cc1058b19e436842138e9a0dc48ca9471161a127c58b41f180620b1209fc1f10062084c0018757027e0b161dd8b6a84271d5c09f82132ee508ce1dd8abe84275ebc45f8877320607c63ab813f22ad078e0018bc6819b03344e8813f819a078c09f8233042664840f84233819a078c09f845b000600c40518b5c827f078c066813f042614b400183a106c223841e392210df263fc5df857b25ed084e06681e3000600c45e341f180060e84bcf8b5c827f04fc0f180cd00062b4c527978116b9078e66280cd83c603345d541ed894232b20f1c1e32f5e22fc43b80cd074263dc5c141e3819a00c45d341e18926265c0698553284105469ec83ea827f00c469040cd8006330c09f8031074205440f09921324e0334bd788b523ea20ac06999210b0e000c3958a8103c615748e981610df2081497b85632c12126c2508cbb046632b20f0c0cd00065f8c5fa41dd806232fa0a8c279027e05440aed92105a9054606693310e1d04fe0018031027e05447ea8bfe82a3000c09f8031163254b4670413f827e05440188fd482a300c4051870e827f0334018821d2662024438740cd80620c42051c1e70a0101ae2c3806a813b008c7f6406ba71222d441591f51a3900c605180310742054404e80cd00d65f3ccbc80c500062c3c5fa8315040901ae03598570139036ebb38214819b028c04e80cd03e2162cc5f854328a212440018a8117ea071c194872b01b20f4c44540cd814600c40a883a1019a0fbc10287df03ba000c1938bf4819b02742c581510146000c0188329077e16b443f83770e56033410a8e6c813b028c01881510f26000c1d080db0fbe0574b16949f078a1a6404e8f6d027e65b42488bf5038e32ecabe8cac813b58b41e2843707de084c0f6809d00062c4c7058c6e813b071c04e81e129f620a20f6c00318ee2c6ca078cda82bb1f7c001815d089a2fd20aec7df000621fc1bb81ed040a4f3425b815d038e0b1463a89d116325e5c65b42c5800631ac5878c57198905760018bff15b61a944cf40db8062028c0a8879300d616641d0815d0eae15043a6962d293e5d9c1be82c50e1e036c26693cd24e216242bc866708ee130435f8639083606dc3bb40dbac5a0f140018c6b1502081406c80da858b000c10a927104260b145898c6f1c16336a109c00315b6267c5ef952912210576051815100d600c41d0821303e2084c2a18437000631ac6608cc3198a2a044268bf50e0205740c493cd0b120b7c65d84a9195a21ec41c94fc85bf4f3424881c729d227ac41b890111fa207c3d34213800621fc1bb81ed040a24fc93841ed8006135404e881082a30544051803105be07b410980d106e6233419a96d885bf00c416f833113260812198c0a302a2034216fc0a305be054400180310742034458783158fd6583478b42df862a0b7c051431582a2028c01883a1062a079c10a9271040a0b160f3821500062c3c6618e07078a56320a8c031062a079c16282050b120cc43c3928d2a060542198c2c5040a49c49e6812b00d6028c162820524e20c540f382150b124bdc37c8003074233041988cc4858b028c18a81c700060e84162854306a61e642c583c128a262fc3f484910e561f94417880f2b222a021a9c2c501460c5403580030742330466286ff25fe0cc6540877f22ad0c9e001875b161d0b16051831507420ef41624315814607b416fc70f0fbe00c20f6c0a30006455c035889e81b7071c9a191ad03d901ae06d806b0062028c001984f1985036e16f806b03e200c407c80a307425efc0018cbb15022fd40ae80db279a22bc24889ef19590576001815c83e363ec01841dd80062ffc58c90f70fd501ae16f80312f7e0034051800318d624e4587806b19861d34b16922d078a33140d9946717e901ae0518003161e00c4bdf8cbb00d608144578b692e6a07c4656406b85be028c0018c6b0eae01ac19481dc85bf01ac051800322ad0b160e38003198a4b4458741f1abaa2a020eec19709aa1cd40ba83772ba101ae051803103ba09e41e1858b0b5a4dccbdf800d000631ac49c8cbb195a2fd4916818901c20f4c0e38cc303e21d1429888372bae18cc540931d097601aa0eec2c50146000c018893903ba330c16f8b0f2872256c10242df800603e4c7d8a8110922fd20eec0312f7e00342a081dd13290b16051800306a509be1318776822b0b1465c40a397060b7c137858b317e2b1c16f826f0b1662fc18a97cf022a00c43c9949f2d9e12c405180c516ee2d4415c962d078a1d342a0889907420efca4183e10f7a21b437c915b113a4bb40708bb0862b00c405182df04de162cc60815f317e04541bb8315171a2dccc058b8b17020fbc3158175170e3d0a18ac2df04de)))) (q (q (ReplayFast.packedGroup 6 0x652232ac49919751836001819f18d916fe2528a80887f055ca0542d99fea3eba037c4a5223d01ae30685a11faa000c0358afb1316263c63c806f00d6000c2d082d9043a2bec93d88b318f25d54639898d132263e42df816f1f1910564ff858d220e10fc2f04209875e08221dbc7f50de90d4e2c089e085b30b642d08fd485b303ac297927b116e49b4a91806b01d614bc93d88b724da0edc20a82d90006263c4c5874706a601be0378c7486a70614001898d132249ec45b926d116a18cc459852f0b2205bc63789dd06a60fdcaba8c68882b1054306d93f01d5105603585a1000663e216cc0eb0a5e01ac93d88b724da0edc16c84148b7f000c0a0814f0e151056001952318e50ede001952318f10b66c8480ea8463127c3158ea0824f1d1c1ea998280d7049c3cc80eb24f622d4319806b04f2033417385a100060b6410e96cd1f9e081411c8f79076e277401a884504610c566428cdc85b30b3403541278b423f5409342c78c4e60aa112d38d1391084e11c833e833b000c4d9417b86e20d02035c5bf00d504fe47c892680d701ac075813f12c649ec45b926d032504fe0018cc70a5e04fc758927b116621743a3818506c6089400189cb00dd04fe9c689d080d701acca18127800603ac66380031d623312035c1270f1a075403580cd0b3e000c09f89bf0426270c16c8891030a01bc88d8ceb02f6081209fc1270f1a075403580cd0b3e04fc77e94f90f66081487c88b724da03ac0c9c0030eb2330a09fc0032d9a0814075927b116622dc90a926d0eb24a246774127819a21840358003188604fc2978126827f000c58b8b1916360b1c58e406b80d664140b3872106e2164400180eb0a5e49ec45988b5116e18cc936813f19d6335c0c28747029e27740ce835307ee01949fb8cb4827f000cc848cc680d75d9c035852f0006049e0938ceb271a33a2093c0031886033409383b50629049e00185a1004a3f3c10e808d024e5b84858406b83aa0dc40018c43019a160458b8933126a2c6c1da806b0cf228bc09f8b1d07b61e4ca688efd0e9a503492b819305c65054335850b11fe580420a82690e4e2bda18ac31519e117d67648ea90eba3b422f4d0752121176611e83408b7f0334430455f8b961ff477e455b8d8e20f20dec3cf037914ce01890b68a0303348c644f9aeae466a15fc03121210abe06682ae8573000c15c429385260afa277c0fb10b113a617e8804818f033406344dd8bca1832227c44f22d91206107884288ef4a3492744738e961aa2238c0311ead0cfe066833e868303341a0433b819a0cea19cc0cd06710f0e06683c285eb033417a403f819a00fa237c03130f911a6aa388bc867b033419e41c38f2e070a226c5152d850e4e2cf8392889300c4850444186ea259221cc9ff09d110de289848080d3014403444158f2a23fc3ba43bd8eb20812066c3bd01990f8e540959919590d4e264814f13ba2294214819c86670f4419941dd879e42d2066c0cd058a07720f8c32315a5077666280cd83ba00c406681f106a607740f880cd006233920eec1f1074261640ee41f187c607c406683e3198d0f9e5af800318050f8e1d0894907c6347c5c143e3874225245fa80cd07c60f9c1fdc003175d0f9e0668cc707c70f8c1d0894887c70f041f1818d02da4e3429597f119590f8e7588b0e87c33ac456143c183c608121ddc49b19750df674f828b20010d4e0018bc8866b2fec0018b56858f0b1c381433390da13e48ad92150aa2153cb55433199e2000c5ea43158006642458d42d580062d62109c8d9162d07c600180cd175d078e291938c82bb085c7e9413f9a1e607a066c13f019a00c40f18212819b033409f821302ba000c01883a112ba2584898976731ca2b345ab86b5111e2eca0aec15d0426000c09f81f100620e84465878116ad057616a8213000604fc0f882790062057456642d5832e084c001813f03e203343a680310742232c33c83db24ae1a641af83c725e60f8c37c887311ba491418a41b586e21c94a83413f819a04fcc2782d50426000c1dd8bad00060e8411983cd175215fc00198ff09ee06d2119c00316a104fe16a80cd0426000c1d0813f31ca58b435a8a1f078a08cc5ae8ad3111e26f2119c003074215fc11989ed159508ce29797a9117e21dc91f413f8426000c16a83a1027e2d74a8e8ad2827f084c16a8003074204fc567951d16b104fe119852f2f5222fc43b813e8467000c1d08abd0f0208ca16ad76701990b160018bac827f0e8445540cd8426000c066813f07762dba109c2d50426613c162431d8a46599a16ac1dd04260dbc16282d50452089c4e489c10afe0eec621894b0cf201ac492808904d2189c32696c113510b561628213063a0b541f8894d12e2530c0e383d3245226e216ac3bb05aa084c162874d06de0d3c10982c50e9a0dbc198833330fd0cc6162864d0776084c3a6854913fa310c1b798e507f661fc38a833529ca5124b6c812b023e177218ec213058a15240c696c50e9a59941b983310eea0cd418e94bd27c20f6c193896a8663084c16283db065215243a689fd2cca3832194c22d045625aa193c22b2a6623d216fc57f08810b1606691568427077466283bb188603341628ac304261c9c58997672b6e2b6a109cac30e9a0dc48ca8213161a58ac45988b922b6237416f939d15b50b7ea388b170e9a) (q (ReplayFast.packedGroup 6 0x4ad434c806f0d160ffc32240f180e6519c3a9898301ba01acc9083db03aa44f41db978881bb01e403985a100d66484c938329019a037ca688efd05c6260ca6b819d29ca1014af740798006330400180d7094a081429185810b4a22d4319807901ee4c746354079800601cc2d0806b3242649c06980d7094a081429185810b4a22fc409892f18860ca406680df155603c406e841901da151c139879307b60634a33898308fe611c03c8327256a100c22940f180e60f6c00185a100d66484c9380d3031a035c25282050a4616042d288bf102624bc6218aab01be22e446e80f101da03dc34591a513661a641938eb924ad03de04580d081e3000c03985a100d66484c9380d301ae129429185810b4a22fc409892f18860376a6b8aaa81af01ac03980d5b24219ea059c1690bb1022e00080032ece331a03ec003062901ce0c1800180d601f403980010b02000c06e824b1975007600189af01650006000806b00fa000c00e808b150101ce2c0800307e20004266806b00fa07540c6859f0b021684001801d0f1a16343d992cf00e6022c5448a8b0b7e1a7c296874108820f14a0a83a521b211e4261408b8b1a4b3c266820d01164ef423440738b1a133493f816508d22a242df94be803b1f2400189af00e5000603e801d00d6000c000824b198100061a98000803b0f04000c07d03aa1f24035818d0006000411685d50016007411585db124a26dc106986526ee4b0c4da86c502f20cbc35580cd06e6625c4e397eb139101f606a80d70b1a01ac94689ff00fa000c0f6868b0a5616042d488b7115a22d441588b3242a26bc63589e1198205bc66183d5273650b437c855d09fe058206bc7c900061a2c295822481ab01f40358003063a07b42a6818d282a0f1434583f9058e16042d388bf102622d44158205135a26c43a39543242e15743c287830d4e03c40ab8cc3059e310c07b80b732ce035406b88f32f8e05240a24157840a000c0f68581063a169c45a882b1166217403586e3087e31ac0ab82c326820f8c180834c8a9b000c03e81ed07f2034c232c2cf01ed10fe03586e301ee3d2c37c8157040910ae1ba981087f301f42c0800307e32784660415780064f8c0ab8c6a858f000c18e87c9044b089405941618c82310a07bc58100063814621407d80d6000c163806b0b02000c03e89b513522494249962f32e622cc0698ed280fb058400680f70f9201ac2c08003000205bc03e8a8b14fe669c54141618f9201ac0018073136a26a449289c90926104ccbb99730efa0f14069940881ef01ac00180f730ca058207bc7c900d61604001944901ee26d44d48925138258bccb9855b28ba22ca07bc3f107f2163403584cd000651242d080f72c6a49fc023816508d2058207bc78d0a7a1334006818d0b3e01f407b8a7f15121314545976d2e9d058653f816115110fe600194490f9201ac0c6858100e626d44d4892513822724b17820d290a22ca1f8c7c900d6000c00089b5136e24944e0961d0fe502d61fb980c800301ac1f880b507f2619400043f980062a64537870524150006035842b084e065c2c0800332ee4ddc04583c5040a050429182d30d361b0472680010ff221f43a387d1122618cc26d955d0be600ac1fc442b800610ac5458a9914de19a421f442b80d61604001997332ee034c1e28205085618342a6819f18d111062df869f242d0fc61f8806b30ca19ea1f8c06b01660fc400184410cae2a2c54187410f322a141ea86ab0fda1f42220c581000610ac3a08cad288e32ea215cccf20ee32da1f8c0b30f3201ac001867f124e2a143f38e13151105862c099070b4502ce0b080b308f905860018cc501665f54068413f8b02169c45f8813116a47d49d5892d02c101ce035800300e604fc4ea807d151d04fe03980b300d6000c09f844100fb07540c6820d244662dc03e4073816601ac0c68003027e0fc46778a8f19ba07541069223316e067c63c80df00e600840b4836f03710fc6035800308560fc4c32844195165f5454643f180d6000c10283f113a22a3432b819f18ed0fc603580030fda0fc2215c06b00060c742159865271a2a32215c581000610ac4e88cb9334e3342215c00300d60fc43f6820487e30fc42158a8a87e365dc1e2949883c71d145784137b2361104a5740b38006331c0598003026e078c1028cc5000601ac2a4818d07e2184c32384648c27184c345c0031959184e295938c87e30fc49c6852b0c2626aa0f1c00303c6331209bc1370783160406e836d800632ea18acc6d2b56334209bc06b000604dc5158a8e858f61945404137800604fc09b806b058e083454042c7858e01ac001820515020754c5b818d24462142163c003198a148c00188a918d504de0c1806b031a1bec00183c11989037606e81368167000c66380b30b420b1c1ea88d2858f0d4c05ac003150228ac03540b38d1601ac4618581000602cc2918e3e816701ac1b9868b0006168446180cd05ce1d5c0c685810b4e22cc45f88b9242a204c46e83150d2233ac4e789d319e212940598a5b11da1be43d082c726d502ce0cb8003004a42447e78065035a042c0848f51016a02cc06b814910c60db2348d38d2512268a345c00300d619fc4618a99151a078c547467f86e6152447c930087c703ec1028003268620ac45a83e28cf7000c5404669affa32ba32bc18d041a) (ReplayFast.packedGroup 6 0x1f9613c94348f9709e48af40cb84f2032a3e3c2792ae51ea613c94308c4709e431147a784f245c2341c68308c91e7613c90ee85470a8c23242a7854e119214fc29f08c90efe1df846485430a8423242a5854a1192154c2a908c90a5e14b8464851f0a3c2324295852a1192139c27308c90a461488464847308e423242d185a21192167c2cf08c91a4e13c86928d2b09e434a40cf84f2033a343c68708c9090e12184648d1f09e434743c384f20f0a166c2cd08c902d631380b48413082423247298062585c39496b48e2f1c5c66044ff86b2510497e431b878e0c6a21fc8cb134632245c5843f171615fc3a6818906b2553c27f852b0df2637c5cd46478f061dd2322c64505da191a3cbc66b0bc108c649e8230841324f41044795927a57ba03ec93d00f901e649e8078885724f42154327927a0c9a316c93d0c591e3e49e95f2832b24f40ca407f927a01fa026c93d00991e1649e964a8c6f24f431b4783927a49aa226c93d08991e0649e94588eff24f49bc4075927a01d2071c93d01c51d9e49e94f28eb724f4a024755927a4ca23a8c93d0f1d1d0e49e922c8e7f24f43e341cd927a073239dc93d2e291cbe49e95308c7b24f431e4715927a23fa385c93d23051c1649e94e48dfb24f489846fb927a4dfa37bc93d24611bd649e91c88ddb24f497546e3927a473a36cc93d25691b4649e93008d8b24f489c46bb927a23d22f0c93d0bc1008649e802086fb5d1cbff827f06f915662ac8bc483d70ed40f541c18a0614440e046a98d5240bc13d90688d530a241418ffc8d4f42ac1468ebe84ef08bc16882768ab30b9c2ac46a587620e8c5c746a385120a3473f469ba2be08ba348c23317e9016e49e85170a22016c8c1915100411a2ea248cb31996125466f4689815258da33fc089044a06fa334c6691b9d19c6876907c8cdb5fecc2d8a868cd336a41828df0874b3f041d28f788cb715243ba4659a06e09f476845bd9d9240c413e906a822304448128e8b051a40ca088c5bd022242ea2dec289050e3b321e0c3c10b79195e17d8fbe8cab3d7417690868c8f3c7c79482851cbd191632282f70606402413f90488c8b28fc13f8f3105d63cba320cd9f1b4215e231dc031247518be827909d050a3aa230bc0231fb9184e13e90168c1b1a2423245ff8a5e0d94b1145f39f423de413e8e7885f33de47d782f91fe1179e373822e8193032411745db939a25a2163c2c7100d176617e82e9201917562e295e28b7f24f411595328b47000c5bb455d927a1efc0a3858b0a82185a2acc3af002515361e794028a47162cbc5434f8a92467c1a742b187566162117c2b1045e119227fc3c92ac913be0c2952486670ccc1e883e489d362c47bc41b5a8e263940da888288d31e8478144658bce2d921cbd815072e60f2220c65b242110fe00189a3074e2dea20ac415086f32fc0018ba6882b126432a840580062e8a201c669197d05fe296817e87f3000400943f19b6236a21f1cda91bd635fa1e0c3c105120a1c73b43c19cca0a347b943b78502413a1d2c3051fe10dfe05394f90cda15e21a9c6c10ce10cbe9e39198818317fcb0280c0863b3de47f6828b1cf10c5e297852b158900763be801c862b0d745d5427183b209c4c4b40a9815218bc54d42c79e6613a417f82e91e4108ee3a795da84631634a3f422583163d02104d37f2b9906765268001155905be2a786fc82d35fbca7e40a9815205a200ad839002a25ea0b4c4ef1a49058611d94fc82af18ecc164149aea23d220a2d8290eed04fe6f78de509ae364203dc07b2e51035e0e380d681ef0d0409d833a818f0e8406340f18a0e146c0e040dd8e8a08c206bd3a12cea4d0a06ac4890916107c8d1401f8a4e007a045ce4f1c86135c701407da56a517a037c6f32e95006e1d98316801f006c0078007002e01ba039c3b52ddd01be1ca972080d714bc0c08fb4803b14bc16f400d819a45fa000c00100de000c0398659198a000c00680f72bce31aa006c06b000201bc946801d001a1ad44c1400d800201ac946801d0b426484c9380cd1dfa029c0c680df0652003403cc53d10f25b14748400180de01ac03c807d00021e1c0ea8f8707b664844c18f4b077e208c1cc400180fa022c000800319de337431a8c7880fb01e4037807306520dfa03cc06f0116000c00e80d72fb6037429688c1116e22b403c86b524ae1cf4426876280f301ac00e80dd0006022c06b97db01aa1684c90992701a61e4c1ed807918de579c66d4079918222dc45688b50c6622cc446852d003a01ac00188ed263a5ce403e814118ee0fdc24d93fb2a7a1d7c1ab8627301a01e463440dd81ae022c0018cd919da56ac63a40d780d6063400e85a13242649c06b806f0d6a495c284832901be1e4c0ea858f2a2a5b14af740d78b4201ac00e9921324e035c06a80d308ca01ba06bc06b003a03dc06a992100de000c24d8669040a3344a0993ab07ee0504c0340d580d6035400e4079b30a156409f406f81ba01ac03c853d01ae01cc2d09921324e034c0c680030652022c2c0806f01e2310c05b814519ce31cc29688c1116a22dc41588ad04120504bdc84ec828b1294b0440f18f2607542cf87b30b1a13341df84371dfa147c33787530ea21052037c0dd000603dc0378ce92bce31ca037c07300d603c403c80f7118222e446e946701ae067419489830d6e))) (q (ReplayFast.packedGroup 6 0x53c8f34133895e1b7c2468555014e158c18c40ef969a2ffc10292bf17bd017e257820b014e04cc3c280ef00be50fc01b82ce8aab16cc2aa85b88f0b0b4410584af100620cc28381170b750b7e00182df07cd082e1058003175a04cc16784af1006122c3c297bf06fe1a643be83ab1f391e16bdf83fa85bf0b7c5ad437f879a0f3c1f3420b895e51442468507107a5702099c4af0266514496c85030a0e082c2448573100611c2105c58b0b3207d41bf95c0826704ccb5982c5041607f41e3803121421dbe1d582ce8a9b000c522420b858a12bc09994190ac6159c2a097bf0456122c24486990cd6146c28c820b078a000c5d7877d0f9e246c43b8003106a3c8c1d383570f0a2dda099c4af2f7e1dbc2a68543041e16d434b8567278204cc1e2820f0a860814001818d175e16fecd291fb23cd04ce10784af0a86063409980ed0d2e000cbdf8bd3177a24745be80df2d8a16fa2a6c76f0a9a000cbdf8bd30efa0fb4568454d8ede5efcc3380030f2e289c528836b079e1534cd28915140e2a623cbc76f2f7e1b1c1b096fd00061c3456a476fb0ce000c36389d1149e283c257991c8ed71f5423e471b8e3666f2246c48d0916141ca93470b8e160e72383cb8d000233822afcea305da398a0c3c503030d155e30a879688830f6c2af435186a21e94367876e86a34c6c48642df8f920b7c3a0836b00062d741e799a532260814938833485bf0dac0cb800316ba0f9c10b82df040a14dc2c4844085bf0f3ccd242258e4205ea0e1c00306ce0d9456841b3806221fa0aec385038505367e28e73050e3dba062c85f2bce330a00ec0cd112200741ba82251e823b64cb0401d8df2217c01883a1003a000c03f889d066a2af438f852f16ba22ecbd4401d8df2217c01883a1003a031419a8b151e2e335438f8ce303660f14b1680c6818b053456d82cf165200740ae8891054e217c1d08fe91fda53343648b131fde1c4c38f80c506a1053600e88910df2217c066814d0ed6155c78e401d969a0b3c5c5803117122b0c0ae88910df20a9c49c885f1fd23fb490686cf0d9208147f08fef0e261c7c39182cd1332007438287071dc1031601886f91272217c1d082df066a2c546718f17029a33549fe8723106e1c14a8980c485bf1be449c885f074216043b58b2915b62c6ca668b130e461c14588849901c216a49e788b309ee522c16f476b90be0e84495814d24f6449c4cf4351963a347c58d401d80620e845618b89172200745c74225853e224416c885e82bb224442f876b04be057411282d882bb193432482cd06a200c412f88910ed6217c0ae84c71f4d0576018889104b20a441bc8fa12bf20572112c0cd1db21dac112922685b30b647e048a18b3a199ca4f489d90be00c4001807f16ae2af49068204912300c416682188bff18240a241f183e215fc44883c70bfd226642f8031178e60c45e4489190be60c456a487f835a08720bbc54902ed202e5c88ac3171e3ac45c4474990be1edc21f4351806219b403f8351066913be9e1926f09dd11ee2cd847a82d73fbc7d082b71f1d012e0b5804a8d1706bc17c45db835e085a21fc5db201a10fc844460f90be13d6c668f7889d340b486d830f1eb110fe1878f3c87cb15bcc0e839e86a30d4425284a1180d0d4652b849f14b90cce345800310fd03160188c1900fe332a011c2a5019a008c01983810b8e202c274885e80ff0ccc062800310be00c403f8351178a5c0c1df8bc686a30e84bcf84fb00ff000c0188ba70792217c1ac80c503120efc1d083e510ea4934436885d24ce1544001951d0b52183c56380cd12720e8442f954f0a420f240c4835909ea0d4416b807f0a56000c018843f2aa22e4c0018031082a4ee4522460f8792217c1ac83a124420812062c85f06b20f2400180cd0742183c3a4889106661d341e180c52a9e4884295991b172d0cce1d0885f06b2183c19983fa91230e84307951d0c1e217c1ac83c907422264910889091330e8442f83590c1e0ccc44ac00315a9224644a874900060f0c4488aca912b183c1d0951c9123033406247498742183cbcf84fa8c1f00c421b43558e92183c1aa407f80fe1d5242fc0cd18d603342d1464fa7ce217c327475b8eb664ac010488f900a3bf2441c2b915860d6c5b946618cc22c520e1c1c3105921fe43f8bb3092a2e6243fc49f09322e5243dc55b00061e8a3ecc7830fb10f865c483e1172107c60f88bd48d37000c0008ce285f73a8c73182fb1da11196288882c84f309e434d424d84f20932138c27108c90dfe13c837e846308c4232432f84f20cba007c00f08c9084e10984648abf09e42af487984f223120e4c2790391219e13c924a817309e405c486384f260920a5c279029511de13c84768db709e436d452584f21492412c2791049178e2f1846490c33d2c2324859b22e1192026c04d08c9068e13c81a290a309e48c8484984f257ea423c2791e71211613c9618908709e4c59483d84f2622a419c279311d20c613c9670905f09e4b86482d84f25b72414c89508c9209e13c984a903f09e4bde481b84f23e1a40bc27910cd140613c8500902309e4a0e432584f20c9216ec27905b9203613c93c6901709e4a7b4807a78a1192402c2793131200e13c94f88ffb09e4c1147f384f255c2238c47108c91fb613c97248fd709e4baf47e984f255fa3f3c2792eb5) (q (ReplayFast.packedGroup 6 0x494cb680fb026624e400c80310eee08ec12c825f059a08bc3e584210cd6584437b88830572229c1da87f7207e3d3471b901f214e17dc034413f80321d342a08031024604ac25891410aca527c2e885d5027e1ddc13b825f045d04fe0998019096204ac8a08565293e174493885d506e21ce2099c8cd04ca2db2064cdb31b3a0bdc6c640198032031e16980638a9a2a0200cc0fb00c6031c06483a70032168a064c06300062eb449c8742818f018c00180fb2ece00641f6831b16a1018ebb380fb00c60066c7286b10d5a1b7436f854100622db400c94a680c703ecbdf87ef01ea0fb40318799006204cc77a40638a8224e41198cc480330cb437b8019001608ac064403f807e217c1d0854d148a000403180c712062a34a6683d715324d3c26540c7807e153452280011206557c5454063807e2914000939314b100fe01887c9018e2922011c8d900c6008c01f82f5099a233c8b5813e815f04ac44f40639b2e008c1518605064a008c15180af000e01040d1803f00460a8c302825b099a233c8b585710ade134428785031b5e0e74031832111961cda031c3f3050235c40318d64815f008c12e82a3044e15c42b7850d0a1e097c1288625099e0e6c04f80af0537047ccdd403f807e008a057c5710ada02ba01fc50f05461fac18f825104be1f1c15585710ade14342b0839d099e189436e87c10535008e26684d3004600fc18040af815e1e12180c023099a233c8b58301064204fa180c4cd119e45ac12d835b0ac20c042b780230f862bda180c3f306020fb21adc02309a2134c06682e480c7135c6bd403f808a0c7c0bc40239bd2094426684d300c6011401180cd02f1008e2b8856f11c2096c011803e80c7097401185710ade018c147829f0739018e12d8187099a233c8b5803f10be097c0318dc31ac2362c6e3843102a62c7a031c35b00c60bb46c34063899a233c8b58db51abe36e42188b1e807f00fc03183451ade0a346e040639b660a346b6403f9b560a346b54023844e15c42b78041054200fc12e806300460e7412880a110221e12031c25b1b9236ec1288dac807f0a8402082270ae215bc269850d0a2200fc1ce82510142008412e881100c5008e12d803104ba008c0c3904691db0334406829e919f454c46748e5842a562c10b48e1851e0e7246cc4cd04090c061808d8f05fe372a180c301061a362a469c5710ade134426982e50739233e286850304be097422b48cb84be1dda462c5a315f5230e1fc8882917b129452248bb91ca2e9a45acbd300023552455cda71b5215e2454d017206e22963ae903086570cac73946238c46122a2e7ce1f04f638a219fc33f1d020fb21bfc5cf0b8a0dfa451c16d28e500ae2188e6900565f62450cec70eba3b2a1bfc53b06fd04667f581191dbd22767cc8fc504f63dba448cf711cea0a1c7e348819ede3f741448fc48f0b144428684d30f0921fe283850b00c51eae3d58835906a0a0c1448ffa906b419413d902a8fab3b041409064871b0e343ea46a38d463a6414690688d470a0c1408ec688431a8c21047fb9ba635dc1438da28fab3954729827b1cad1f3e349866330f218047a747a38062162cb5346a98d521fea3c8c007006d0936126971e8d471a8c753828720251dae01887558ed64f32352c2831d99191e2d18b7286330c6425780f48aaf152476b44bb8f1a652caca43ed8b4631aa1e8cff72f5d0646a50934704761adc37a4075a446064403a43978f222282043c27d010d0dfe49c864685bf125c4fa42d1875e1a9211bc501054d00d601a823684ef08ac2ab4271877e09c2059c36f016508b611686f10bc108ce3c391b513361d54a4f874d2689080e3d1871682fb0f3c467404f80062b1c0be804f000653fc5c9417d840605f411982d104ed080e02780fb290205f4101821485a31df400183ed159105f61199373000608145d1817d07a108ce13b948105a2083c3be87c900060dfc1198b5085a3000c563874706be59f213bd3730589080e9568563222e017c2b38565290200c40fe839a809f000c52280f9009e150461d93610406017c3e4803107ba5712101c7c918760dfc25d96cf01f2080c162877d000608cc9d38ac8846703843558396840730ec119404f8f92000c01887cf0a9a12ec07c93cd0faa0b7c94882110ace16ec28598c72446080c13b8835175a044c02783ab05a1013e02790b1085e38ea13bd793292652e420385c704ed20d61088fda85bf000c16f8abc8fab4dec34847cf8a9a13ecb74800301f22b1a3b5c6e70221046608c8aa501c2297a1c8d2a70721118e36284630bc116fe2a1820f031a4e441e285be87a3000c5d68bab0f92150c3e7820f16a20f441b0876a8f9f014c348818d079616fa3d2cb85092e2e023cbc003076a0ebc63b401b85ce006a3c2c06300410f660188f44841710b42198e2504f63872099cb8307663312073d7bf00be039c0998bf51706331466396bf150104ce099805f095e330c8f682048267082c02f8785026605f466141338f0a1e5c105813300be12bcbdf8cc317ea2e0c6638cad2832071c3be83d90ac62204635905d0e8e0624be0479781ce017c662478581ce017c662805f2f7e331c5408bf52c16071c5c1420b80be0854b598cc300be12bc07397bf042a1a5c102820b198a1bfc5fa8b8324262c3a105ca8f151a29545208a2f07b2) (ReplayFast.packedGroup 6 0x192449c82cf078607543dc86f50f6e1ec42bc866708be12fa017c133015200bc1e182ce805f04cc054815706ea152406689390742012c98887771db2147428785150e9a0f0c166829f054a00741fc81d5027209a4127950f002202541ad88eb09ca1b8cc7488d7005d04e642f81ad05b1012e09980a9019a24e40ab86430d8a1be40a083a107860b3400e829103aa149438b803f07f23b64120839f094a4f8c1e2804b177e47f45e0404b84ce0dd42a4813301520f0c00e948d0522033449c81570c861b140ea8ed9073e027c1d0852500620fe42cf82a5059a1934808825f0096059427286e3098e2804017413386ea217c066987f0ee21d2c12f867081530334018871f0f721edc3d8985108f607042b8856b02720e0c0bc80450072269c1a994b1015204cc0ec84c681531ee43db81c10e3e1ec423d80cd027261440bc804500720d4ca5889a70ad615c401880a903b3076416641338ad615c41cb82cd02ba04ca1cbc37503aa132a1a9c15706ea1da4b4041c18f720dd438f87b108f60334c28871d0f6e055c49c86f50df2050442f8031134e113412f864904ce1da40e08425097a0a4c1a985690c8246d41cb83791b6e0bac6e241c18b36117c2bc81c10c8a04ac26346458a1a122408b8437040a02a49f14353934e055c0188425097a0a4c2b485dd05220d4a2b4c549019a15b42b4866f0a3e19140c6801c889b269c3dc83750e3e15243d8847b0e3a1edc0ab80cd12721bd401887770a1e145422685790cde117c25f84bd05260efc322c863026512fe01882d3097d160e3dd917285df0f0c00e42ed8b060bbc78d82ed1f590bbe17783071e1d18d671282851bed07c644c83a1019a0fe442f803103e2202a312c031324d187642f836707420fac43888ad28aa1d14bbc82d7052225aa1ebc00307ad176606685d88483217c01883a1171209045e4436986d22e322ecc79d0aa10fce5c3800307e5174646a807f1701160e7d186571e21154601b943708ee57fa1f9c07f07e62af20b7d51f0aa205ba2b7c6c70d8243622b0cac300022c52292c0cd077e4bbca3344fb9bfa217c066867f0c8a39f226bc11f013907660ae837c815b07648788579015a0df2268c4cd2ff11316066813b06f25b543ee41a586b22a02037c06f297500fe01f800303490fce0a9820486d3217c018820507e62e42199c31506b20f5a101c6d90fc500be01f871700620ccc2628203005e391a0e1c1c3171a0da456143f396ea2e221ebc3f307ad133e5de800319b103765c680dd1701132e42f803104323e9a23dc0cd10920a92239c357128e0c1c1778f36884713ec66144218f2e0b4432343c18af222ac1878d90826723a41e0828b02650fce42f8031074208140e394cd25be33821ebc85f00622fec5ff8b4d0c6a08121e0ce851d8209fc74b43b79036227a1cec43121a900fe01f8a5082bb0dec1c0815c82af15241ba815686b724e438987230fb2108c2f040298052556cb23432d8cb241ca190c58327d90c7e3fb80030a490c6e32f86d8807700ec4f243018e562e0a17ac041019503fe77080ff1cf10bce81682871d89041e1f68f41020d0b1e35182c704ee0bcc146828120d90bce45082831d390b1e3ae867d076a2742155c3b70be90a6e84e828d1d5109de4e883b5171908ee10c83c084130cec1f641ed83da32fa0d2c03f151d04f681a907104fa3b3a099cffb050a3a1206dc8c910fa39a206bc29b0b75032605080ce80d30a047d04059824666ea00cc1330df224e400c8793293e1adc35c86f701ae0d5c1ba806900b208ea034c13312721d342c495fd0e261c1202cc939003215043c9949f0d6e04cc35c86f70e9a036c02c981d0de204f423d405981b601a406b8375127200642a08793293e1adc09986b90dee05d43a680590062032423d82f51ecd036e03480d706ea036c9f340d78a821d340348059127200643c9949f0d6e04cc35c86f7236a0f1415582b9006254ec382822d08e606949f383ed020e05d410780d7000615345d68691074e0c6a06bcb8303960ecc5fa80d7040906963a68541127201a43c9949f003254ec382847302661adc35c86f705560ae4c38822d00b209bc018847b08fe06941f68031020e57fc87482090176018a104c5d92555069617a81a507da041e1638f3280b3096c465401980d224e400c85410062227c3c9949f0baa174402c858b23b25b3c15c868304121d9c26087150c3a0dd4bb388e4819303240838d890612366a083c2f305e2361202cc31f0e9a006409980690a821e4ca4f85d50ba20c048da83c500625d9c10a837532361ddc0ab862704be09dc67c822f016245640838059118e240ca698a46820f02640838809111a0c845a78b5932b22d4a190c1071012456cc61431f8e9a006409980690f26527c2ea85d1060246d404f80032ece1fbc10a991b0982456478043018a8249c42dd873909820dc4a75426f84ce09ba17ad62d03f6085215cc03110d10aae2a0874d2c6204cc49c80192d2a1c443c0423b8c8e23142d1935b18dd04fe9ae820480d3150400c80692d2a476409596ce80d300c4434813300321d342a08031027e4f349f385b3022e047c2b185650ace527c03494270ba2175439c83710eee09dc1178af7073901a609f806904b600c49f3811f02220b32034c74d027e4f342a0946f0b661594a4f93e7023e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0443d813c81bb04ac04e40c588e64262017c135027200cc06680310742087410c802f01ba0fe406283c302a2054c1b4847706fa1edc27681af06023aa20a9c1350062086410e802f019a0e8406e83f9062a217a0a8c15101ba03341d08135006208641fc821d005e2eaa0a8c0dd2eea05441d081dc82a303141e181350062086406683a101ba0fe410e802f027200cc42f855917122f241b396f10e8221c44568857177611dc1be87b709da06bc45d8ea8818b0efc06683a1026a00c410c80dd07f20874017885f062a054c06683a1026a00c410c80dd07f208740178165019a0e8409a8031043203741fc821d005e031419881dd171d03161d08151018905965c688b5129227420a9c03111322e2206ec1350062086410e80dd076e0f0a06ec135006208640668793043a06340179661005a00cc1d082a702a60efc0ea862507b625aca33898307ca131428496d5037e1fd41ab82cf08fe120c13281070af215ec0b280dd07d621d492681710b4e61346844171805e217c0188bc5178e1c0430e4165826a00c410e802f0432000c00087070cda3494ba78cb282a704d40188219043a00bc42f83a1150206740d280030e8a29248e095e702fe2a6452786f930ed051e4768033053e0a14830825f20d6617c44287ff0862094449d9038828b00b40198e2b050a392a09ac139006639e47d081350be63de41538fed1e56213c8b093ae826b0a7c01980cd07860274406825f0f6e1fac12d877109e204d4ce784ce827366ec1524097805a217c7108e03061e393a016c02d054a00b408e99bb005b097401682631d52217c0668e8b06060bac7318ea3027605c473c402d84c600b412e885f012e59a40d982d8812f025c0168031027208740d9825d10be0b3c047890f0d1104e609c809704ba03340a28039027623ac0bc84d51fb60ff47bc4145ac72217a09cc263005a097442f983f03660e9205ec0330659025e12e803301620df4016885f04c608dc04b983f04fa06cc7bc402d817a0974016827d024a3de2016c0bd005a0a9c0898f0304ae0ad482240bd805a0974058803320de0a9c09285f2812f00cc800885f20e60c14131904e805b09740198113025200b48008eeb13ae419a016c09704ba00cc058867306fa200412e8033016219cc1be812501f602f40168f78819f217c87083071eb502b642f90d1060e3d52050cd2500022e2a019c0330521012e42f8df111560c3c6c940338066140409c403382720e1c1c2837b019a200c019881f0c12001c3e58037222a175c00e87330e6e1ee4282832e8067200c1c3838506f603341e187b90242141402580a1006655ec89a80ce80970dec1e181210f72200c1c38385070203341f187b32af600dcaff885f1b7e012c056413986f6048409c838110be051c1768145052e17641e1414784b6051209cc0cd028a0a5c09c879d0aa20f0a09cc145052e0334406838506f60e8412d8147022e0f0c278820502725b6c46888051185051e0a28297019a051c40683c30e56217c01883a109e20c045d288bb062a59e20a3c1450702217c14c82fa828b0e0442f843f20fa0334345837680fb19ac03e4121ac5a0072025c85f007f36f46d382f71b210076025801d007e0484001802f03e1048649c8438809700740258001127200fc21c8b8f006200bc1f0404b819a048201fc01d005e033401883a107f2012c0a2814706ae054c0b2803f1781059606683a107f200c4294816517920f2c4104165874259e20a9cacd15961e6c56a4147805e03340ba804b074200741fc88831e91051606683a1003a0fe4017885f006215841028fdf1711012e42f802f170e03341d0801d07f200c40258acd15962b5444183a10f35012e06683a107f2217c01881532fda00fe1918bba803b00bc42f80cd0062085c00e817507e63c7200ec04b003a49fc01f404b806200bc10b885f009649fc17784f4809700c401782171ef214ec26a885f019a012c7ed963507860ff200ec0cd008a02a43f9801c820f1424a6440d78f1a18ea04ad6cf23b202bc04a96cf0dce1e8a04ac541012a016406b4095828a00c43aa83ed012a05941688019038202540a28031295e0dd44bb8107028e005c01b822e83830fb401881c10006013c5d741c186022e1c7304165812a0fb400c8c3b07de2d8416881650382000c0278bc115aa17c41f341c187da00c43e64165933e0cc40278cdb171e412c58d4095812a0fbc0e04095812a05143b5409582ea19240a28375012a155c0b2824f2c0507065b08174828b20942a0825b0c920514304947a82cb05942a085d3113d05960e0816507b107068ec8541104a097c2ff8770828f051c34a41878c0205720b2d1d90a8200c444f914127ce51ec374858912ee051401b8609002e57fc083415d8cca1a3a0abc6e72799055625b840a8273217c1eb83152db503765c480dd171504de4bf87d5051a0a0c74b413387ea1efa054c25f33bd012e27384e32b920be201fc3c3053d00be2a4885f06ea00bc01f8771238606fc130983e807f00bc1ba8549006202a401f9495069e061c28b818d04be007410c83c3023e1ee43db87b102ba13ea01fc02f0152012c1ba854910be033401883a10112023c137825d04321d3438b803f07f2090425284c72c6d02a61ba993304d9012e01794b10a3a055428a850f026e52dc0ab80310432) (q (ReplayFast.packedGroup 6 0x5c721cfc01d10510e6e00e95e487330074a6840e3803a038a1cbc01d32a90e5600e90ae870f0074c574385803a45521c1c01d07290e0600e976486fb0074b8b437b803a1cea1bcc01d2c2d0dde00e8e9a86d30074ae2435b803a0f7a1a9c01d1d190cde00e8ff2866700743e04331803a3aaa197c01d1de10cb600e90a8864700748284319803a3f0a183c01d21490c1600e903c860700743e242fb803a1f0a17bc01d1c710bbe00e8eb285db007485e42eb803a3bca16cc01d1f950b4600e9020858f00747fc42af803a4062117c01d045d0a9e00e8e1a854b00747a8429f803a0e6a14bc01d07310a4600e90aa850b00748474283803a39ba13bc01d1dcd09d600e8f8084df0074711426d803a383a130c01d1f61093e00e8ee2849b007472b4241803a416211dc01d1dd108de00e8f94841b007482d4209803a37fa0f8c01d1db507ae00e8eb683bb007485841d9803a42da0e6c01d2121070e00e90be8383007484041b3803a3bd20d2c01d2141067600e8fce8067007401998da8303419c1408ec482ff1d748394179842e17ca0b8c0030002332a0b2c36f0901055e0c5802082a700747e24151803a2272012c01d0049052e00e9056828f007477e414580c2137c432886e827f191c2d1800118e104f62f5918a827341ac1408ec8826b007471d4055803a0152086c01d1c7219446fa4055821a0154b54822e824300748204119803a409208ac6d924ad034600e827301a25342088c89b003a044416740cb8086032a083c803298903c6217963f312903462fd822c819f142c8b69493020e44ca04bc01d2175015ecdd80c101a203340018057012e0ed46624097803a000c44f97bf012e0c043f78e5680af0074cdd80910182015c067822f02ae227a067c589029605b438d80f080af0074cdd80cf045e096c12f862f019a000c06080190122150c0118057058e0c0475b40f1847e096c12e82270a861e4c0df851d039a227a02bc01d044e1e4c2ce97370e6a18244f387c7047a1b6402b870a819f030400c80cd049a0074cdd80c10032033400180cf0f2e5f6c3bc8eb4819f02441b799bb01820064001889f0dca0c042fa8cc2818366ec44f801d01a2086404880030f26030408a80a7019e08ecc27825f04ba096c0dc80f129221f1c3ee87d7003a1fbc08c8edb051a3942067c09101a20864060811504ea1e4cbca801d014e086406780030a12146436c86050c0617e436e86e7029a1144890840281830074ba680c10dba0974c30825b2921045606880cd01221e4c08a87cb0fb5045600e82190006142428e874d326a00dc0d185c71f9e08ec431827704b60cdcce840d1803a02440c683db1dfa50543f29114819b227c06680910006206c18082193395033e00e822704560302066c01d0122150c2c594512e3a02de373889e812300743c98091016e079c10a80cd0b1618ec49b89452e3a180436d40cd803a02dc0f382150122006400183013376033473797bf29020ed408a40cd863e66ec3498e76816f02dc00e888f042902de00e80cd0882240c4cf80b7076a66ec73740cd803a024400c80030f2618ec44786f9042a2b6c5ff927106c6061409f4091803a000c10e844117ea000c587831100d619ec518821d1482024448183cd0302000cb3d8a48818b007481690b104f6419a05ec01d1f8d015e0c78057037d02b6cdd804a813b07ac5c140979006029c3f28318811700743df4085803a1fec144828d1ad101fe00e80850411012e00e8110806700cc837828d1d3d00ce14086a48063124c277402f835e0872016c12b0985007600e82cd005d0076019885f019a0f0c09c802d003a00c4025808b0f6e1fac1f880bd20fa0c141c183791b4e160c0908817114a03445ad807f1719022e1e1878d005a04e4019837d0f8e1ef42c680a90062012c00e833310bd00c609c8033012e00c4016801d0bb604e401980cd0fd617ca00ec02d02720f0c01780cd1272217c1d0801d041a05d42c684390b5a0fe40e18377009500760168139005e00cc42f80cd0742024400e83f9062a012c1bb98650116025e12d837c811700b409c802f019a1fac1698134809700cc066862f1d52413c3f58612805b022c04e808b027200bc0168033012e04b4373804b0cc63d3c30285f28097022c06283c307061edc3dd878d0096008c8854097878603141c187b70f761e34066809700961fb401196830af1025e0178663012e18141698f4e812f022c09c80330be5022e01782d30786022c3db802d005e031405680970256217c274803302721e343dd83830096198c40b85bd0866045c1bc8121019a3d3c3f486032e5a449422a83d70ba102b608b83c30f760de41c1878d019a00c4302802305a6096c7a787e90cc645cc89285050a2e5932045c0c506f2048409c83c3005e03ec0168033019a0df440687a709e20814045803306fa033412f880d10be096c31780ad019e1184a0340c582720f0c01780fb0066217c09e80c506fa096c317855f028a051c32a40c590be033401887b70e921fb430282d304b6097c08b812b064a3d3c01d866309160a4c062413d8786217c04e87b70e92096c176409d8066027209cc139005e00cc26b41398786217c0668031055a1edc09c82af0b3e19a42ed8d98827300bc08f83c3019a0ab43db860e8097217c0258579078237ba09ac0330e2e) (ReplayFast.packedGroup 6 0x89e030869082ff0b4c25782ab04be05fc17a82270dd508fe00e81370d4610b421986351c81089e4ba803282ff0b3c257825f255a45b4274825d003a094415582df05f6089c210823f047a12bc2d9848d0a0e090c43f86af107a05fc2f042df8ae6505c24442ab895e1b7424696450556045c04f83690b66155428381f5090e15cc14f42ab8b7616e42838e4884871accc54423587ba0a7a0bfc2e307e100de3328037104e001c00b8a0082230b4c088406980d239e209cc5f507ae0a04155817f027108b6c54918e82670e8c09941a1834208740ba8e5c840f12ec1bb41e99722000467241998b1a1c7c199413f8756025a022cfc1033a01147bc82fd07d901160ce804505fe23140cc8fe2808b067449c8f1d02ea518ca1b804524e2008409d8faf05d204fc2d18647118a31c45ef83432675078622a84e8839f158c2b982fa8287023c27440e3838e1604afa81e909ee13f4a9f85a4810314e4040944281a362347f081231cf103363c682fa81830e8c2d140a797060034387800d01822da407c80a681835efc00684e901822fd465d806300320b7c66140c1970600341028bf501f200646618939161e4d8c1f6873f0e623312053d7bf1976006466184e905be018a050c8d1040d01e649c80e2801b0284006807907c6570421b4079801a45740508079046a13a4692874506c24a2c6ca88fa801b028403c8235000600342748bc70fbe293c00198fb15a60e6416b83bb103a217406640a1814201e411a84e90006003406080a7149d03062d080c0819b0dac1d640a18b420284060d9211fa9028603c82350b4213a4298800301420304525862b093e58a405fc0bf116d02861ed838301423482060c4e900f208d4053cff7307501e603c8a810fbe137a03cc00d09d201e4c7d84de81430e641ed867510364f74411886080f303ec03c8d2101f60284bdf85ad1302162c0698b1b028626f2050d76713a22e3438380cd2b8101e61ed80a100f2029c38393bf0761029e00c915d13a1028658d915d0ac101e68bc80a122ba33a2006c45b039e003403c854d1306116c0e7800d00f213a411a85310d32029c315972311b602fe4568928814f116c0e7800d00f263ec11a80a707c60b3a053c70d165101e6a33801919862a04274898307c60f6c28e94150ea6051c05f82cf279a081437f8cc1094601e406890da80f3128cba7400d87b60034a33911507b614743a68ce10a1e649c2ce85092a1e2e24060814700f20b3ca6b407989d21ad423f8d250cda18ac82190c321aa0d1c1329098801b13a411a853128ce000c0a39927014e0f6c1c187930a3a441410e83c70f5a1c0437f86471776003403c41cf839e07841ed8383222a260403e80e90ba907862d081cf09d214ac000859d07b6051c1cc9115324e1a64335917701a60784bfd8a810142576445988bf1172223440988dd27d65af48d286d5170a15845c686270d7215240c683750e9a147c32d981d0e4a08b20f0c3d10469073e0e785a1324e0f6c1c18399028e260c35a87e50fea519c03e96d50d0e090c08841cf8afe000427497673242073cb178ac7116622dc45f88ad24da21dc0f082350ede0dac1f541e1911a104c0008591171a078434c846b0aa6237a0f0c88d0b2207844b641cf87b612cc0008b85324200041ed84b3159208d43b781cf062d08d6001823489d73b64a3443df92720f7a274c9fb1959124e390809488db1ca4b5c43c3879e4b02018c6fd00610eee0c297a287631a6c5c743818dee1dc2187c30f05490c361868232861f0c3c0e1430d86160c247b04233a06e04641868f2c826708740ce4031927200c43a687510eee0dd4099421b877610da099c0310e9a24e43a88777046600641f682cf05a6096c12a813307460ec454697670f2661846718c01327213ac34c917d19a104ce0ce811104361b744028396806324e40998031092600641f68d29074e00c424985490a7600641f688e7039a1db40e18709040900c623697670f2614ec10291b5078a124c2a285490a76148400c83ed127200c44cd838109d205d410b83a3078500c627683a719fa15f459680311a2d13b61ac9220892715142a4853b0a421d3400c83ed2ece1e4c27584ed092619842778cb1197254a458644ef89de1e4c2788cc912462fe2278c3b32a522b0a277cb1b19c6336c668857d006113b649c8133933604ca274c60d1336022a0bdc23902f513961e7869f07d23c8c43a854f13e1137e5c184d7800210da0c3c12b0be505760c3962102b9058e0c58163037d133eb70849f13f500ae028802a80fb260c1ed807d028d132e89e822e862f5ea493d8316898f35941438d84898b1dc43bb874f0ded12fe04b81d90d920bb214dc29b03990ace196828d2199007600e82b28267007409944bb803a179a249c01d2a890e3600e838c89070074b5b447b803a3ffa09bc01d026d11ce00e88d288c30074bce433f803a0cfa226c01d1121110600e8880829b00740a64439803a12ea212c01d15e5100e00e86a887f300743d543f3803a1f3a1f8c01d0e150fbe00e87fc87cb007444443e3803a223a13cc01d04f10f8600e86a687bf00742ae43d9803a2612118c01d0461003e00e800e87af00742f443cd803a24c205dc01d017502e600e80b88797007430843c3803a37ca1e0c01d1d0d0efe00e9896876f00743c443a1803a))) (q (ReplayFast.packedGroup 6 0xe8c04b407b80f6032c340860d0e420fb449c871f05a610ac09980978602068203dc0cb0e4224e434086370e3a1e0c388877f0c1a0fb438f81792e620a7416983250dce018c21580c500f6486427487a903da128447380c680f70b4c031825504c601ec04b83a303d9032e045860d05a666ec169806301161a1430683252a3602a437386e53286098ca57825502963c54065893907da657c01b82f302660ebc3d24179b2860ab20aec54709d10556aaa8e1882a72bec323814f0409046629b8118828f12745d141198b32162430c410d86e64442081c62b0845040672290c681e335cc143864081b7267c1da8b4c81af63a427440c7a12a38ba04bc6390459007606380d7003a097c06d401d81ae025c049801d0dbe03c41e5811f012e1b7c44f40f18bf2194a00ec0d7012e031c00e81230dc2227a04bc0d7018e025c06dc0590039025e04b825902ba227a04bc0d7021e09640bc80db01ae0a7412c810f018e03c404b832f05860c1204bc097023e043c0918153094e07c2078c10301ad036e06b80f101b6040444f8103823e0b62080c0f101b6227c06b810f023e051a078c119012e09fc10640d7817a0554078824f01ae0b1c08082b5066d0406063810104b20072080c0f1017a035c086813502aa093c07e81a500c503c607880d78206040406b40f1821a04d40aa80bd071a03f4031827d018e0c8c2fb8e8301e20ddc0d2c12b1fb105560819645021a040405e889f022e3f62086c10d049a040444f811705050436080810d01f6227a086c063034a031c081801d04b20d4c43382c305dd040e0808135018e02f47418097021a055400e85dd134a10bc44287ff0206096444f835301f65a8a081c097134a22143ff842f0516040c12c893b066d055605e810102aa227a0d2c12b05050436198828b055d040605e804b01b7031c08040bd818e02f406d81018dce1b9400e40db83d6094405e80db04be031c00e8605113e046c13b963d0db608ec15b82ea81b704d405e860504a2031c07e806301b6097c00e812b0db609d416182b50481036eb0f80bd81b6009406d80c704be007405e84e9096e227a05ec0db04be227c063801d025602f206dc0c704be00743708097026a082419681d905da036c26e40d7804a1a4cbb180d6818f069406381010096094412d810c8203040444f41a5820266ea086c1a50399040616980c70e2e04040218123023e009434b83b112b2025c1ca809307f21b3c2014101818e040404580c7063e025a080c0c7012e1c5c33c826d0c0e040440680490e5a586c08694b28203031c08082b900490556095831c8203031c11786070e2e0094249842302021b042588878820308bc04b81f902aa1774365810082ab12dc0aa88410f2107e61e083950c5612dc274410185de0a2c16840c785ee180c0638f4f05c60b8416281010e2e07e4023840124fe13a442084230c5616f20fcc0c7057a0b8c0fc810d24b5061e0c3837683a7074c8c4875a85ef0b8c30180c70fce20c437d80b885c7031c34942e18c06031cb1e42c58c06101c063869303f2043444f42bd913e031e08086e703d6077409a8103018d04063618101057a1b9c37289d8857b1a4c41887e90fce07e4086862c82035a2426686c30086180c289841d0836106421d81010d261f9c0fc86fb10a10406ade81b303ba04d4169810100c50a9e22b84e88527332c0018bb284df158456d426d858a1fda083c7e5020d08de24983de83f3162c012410db182009205ec26d017a10c418c40cb85a601ee00e86c7059e01ec274916d0196001c021810d034611ea086c0970bba09e41e084330219032e8b6925b015901ee00e82cf00c6069411b80cb079a027c13797270a72100407a98a500f607e419382930dba0e5a149c22f04b618ba137c26f000a001c079805f04960872137d4932d0e02b211bc063026a077408081b2834b0b4c11b8063026a04840ee8101033a06cc04f8347034908de370812105da0adc1068347068a06941c481c08413109c8b683e482f309bc17b82c30411043608682a682bb048436f82ed058606cc0ce809f058206920a3c1f1057a08da00ec455003a13a2048c4b909d1003e10a800d043a02443c9839907b6051c19482e105c6003c139863d29ad053638b84e9023a044c0948125059a098c133844d02f20c740a6862b10060a4c211848901aa1d34283819102b90ec634b9492875b10c42744369a5624fe21a1c41909d10c6e00c8422862f0d8421142ff8c4e18acc3484e8827f19e409f42f5b1de108a174c53f09d10b7e15c867308de1be48a783e90e7a21c443993b1115a237434c87610da618ac24882d5a7aa13a2155ccbf1502129466042a197ee000c5a9428f86e2108a11fc2b908de1804952831b27b908d65038d2483970b545fe40eb81d62b1a088cbb90006334a02fc2ab00be04420bfc4870916141c08b85b4813b0b4ccdd405f855612bc0bf8589292608d415084e904ba017c04e82ce81cf072c5d6409d84be08fa02fc2d304ba0a84274823502fe1624a49858b0ac60aacbdf84af00be0a3c07383011066097c12d85070a36146400e86eb0eee121421194150bea0f1437c8cc508460ed404e8b90854305fc2c494930ac612bc20c853f1c121b7c228423585420a640bf98670ace1594bdf8234854366ec1504243841e475a0bfc17f059d) (q (ReplayFast.packedGroup 6 0x24c05487ed04be00dc01d80af0126097401587e71062181437d801d0046010403a8068806f024c054825b00561f9c41886050df60fbc406825d003a030412f802300823d3c03a8059005e13a401b84bd098204ac2cc882f012a1c5ca519173084618ac0ea8061028a03ba054c093047a024c3028f4f004600ac6f191730fce20c437d804104ba02a405580b90a7e024c302825b04be00ac3f388310df6097422a95b12e7e12dc05b8333018a1f1cc028214818b07d40fb86ba816f00acaab40ab84b608dc211825f00ea016401784e9081600dc2608717025618ac21240a98126181412f802b00461f9c41886fb0082097403a8059005e02a427484bd081600da054c02b0126008c3f388310c0a1bec020807500b200bc05484c301365a1c23b821d065502a604986051e9e008c0158de322e6075c049860504be09447a78023005645cc3f388310df6010412e801d00ea074c05480a501921154096968708ee085a054c7e70126097412f91890152115406789888153024c01580230fce20c430286fb0082097400e8075019101060208de310a1024e03a802f0296087c062408d80c6026c0bb84e901fa380203fc3e121a501d603a802b0f1a0a7417d40758152587c015878d015201d400e8803034602ac28280070cca591444f871700fe016401780850256378c41687b30a224ffc04694db2c220894211806105421a846bc82871b49023600e970b01825b7c2638b8702a502160d180ab0f1a200c015864101e20a1c6ba81c880eb200c0d180ab0a0a1994b22889f045604a4092825d011a02242da814d0b3e119403a407f805e00ac049866b2cae1e34416889f004601fc2ee80850252007203fc0590baa58f202cc02b0b36227c02c878d00fe02dc094801d01aa19ac4168023010a5d8c19940d5913e02dc08d80590f1a200c2cd802b091e14340e482fa816f227c02c807f0f1a00bc01580b7022e044cb228107003a17748b6825f02ee0a347ee40b79006166c06a848909161adc286882c80ff200c08781230c45016644f80590246210c087859b0056211c422807f004601040108a0110a203943c58787083e1af203fc059113e048c08f802f02a1016644f802f00b2097c0c340598296227c02c8129095a13a4095916d02a90166017837704ba060400e4037803a00dc0bb82811c4d00de1488ebf0502418a017c02f09d200dc031807f005e13a401b8063092e128c38b805f015900de05482d300b25d8c3f38831005e13a42488717092a012c056846f234600da02cc0b701520b4c01784e9092200ac38b8059092a012c2fc8603015a5b3c07498670846049411340e9803a03a407f842f205209ec82f40ff8b9e0072074c20b003902de054802f09d200ac302805985a63d3c331832509221c5c02c849502fe02b62028cba815300ac066402f805e02a4056802f00c600ac05b807b084603a45c184371272126c5d1824b06f603ac23e836b078503a605b99bb00c600ac001872b0436166c12589a1043a359cab5878d105902b601799bb00c600ac05680b701d2000c395821b1afa07ac6bf824b0392087403440e9970600bc05680b700c601ec21184371272126c1fa8ba308fa092c1e1836b01d502de1558003086e22f438b40ad805e02a69b9889e814312741b68146805f00acc6082d30e2e00ac20a802f022e509c1f981ce805f0b4c0178717082a509c2ba85730ada10642cd8491011a4ee4096842305ba089c0ef8452805f0b4c38b841501d2089c9dc84228057158c2c5802b092200bc1698717082a012ca1392550832045c08982273316108a017c58d005e524c01584910b16018c03f84e90137097404d407f894210da02cc49105a60c9438b8415298a012a017c02b0b16159c2b180a900b21ed4017811f029659141698717082a509c025402fb37608640a5964501420e2419f802f00fd02a601584910b16158c02c80a905a61c5c20a804b298a509c192886702260de422a40a980c666ec0a5964501fd0166015858b0ac602b424882d30e2e105402594c5284e5c4c08782788097133c21b402b80b202c4054804b015202dc02c858b0b1a524c12e801d051a0474095821d04be09440cb90dd208a0acc0158e4a823b016412e801d051a3fb4054c0b701521b9c094889e8153016400e8287016e02c4054814b1c42591477280fd00c604ac74a40a984be181402c87b5016e02c4373963d0151032609580688153096c05440b780b202c405b81dd05e6060430282512c8a0c94c0940b780b202c42ee825d00b2007414690d680b302dc2c680c909d252e402c90c9023a031412f825d073a391a08ec29d03ba435c1be8289053240b2068c11f0c2d032605b99bb0b1a0b4c091811d01925a2422a825f0bf258f406240c9b3760474091811f0192115412f8440819366ec08e801d0246524c02180c9106902de2c580d1016e086473c40b7816e162c26f40b781a266ec0bc80b71d8902a60548139084505e606899bb0096034412d825d000600741d186473376120c18b829a82ef3aec6fc8ebf08aa0eb209dc62711c904360e284e880730634ca3810d31ba00e43ca4133895213a2065d7870845031e936977d0425025e09d8097321e1dd205ec233061a0c3a04bc53b02ed01ee167807b01961c841f6871f05a61924cdd804b04ba096c3e380bd069e) (ReplayFast.packedGroup 6 0x50e4075403980c600542118013040a003c019803b09d201541ee86910a8616143a2939d106e20e431988ad00ae039c23782b928a2148c37c84910071015e293805680ab108c10285270b0a1d14348939d106e20e431988ad00aa039c02bc6ff2e9254f426c875f02820d5c05a40558006015449c823e80ab162c045403b8066018c00a8013001e015c01d805480af0054211862b002608142938745001e00cc1ee8691273a20e445681e30ebe039c37c846e80ab108c31582050a4e1d1434884a30b0a13242cb81c7031203649ce81ef0892222c41b883903b64fca00ac00f0066000c00c8691002a01540314015802a00cccbc80e701120214166405582d2331a00ac0330032004c0078003002a081456d83e7099214a40c285950e8e4a2448989150c6649b440a89dd00aa13a4214896680ab161404a4015801e00cc00c965100060054ac1883f1236024a00ac019000654dc58e4013802600cc00780708027005427480330a6e162426a800f0d8e000c00984230e8a18ac29880552d6a5a4c45186f9028231ac3af835d115a015c04691c502be27ca02bc42309d214c43a2862b0df21d7c47891f510b60d7436380e729aa0ecc039830707fa0c4a009c5a100060064cbf89570026039c1d98c6a80ab00cc2c48055317e018a02ac01522da0fdc274800f0066000c458805501ce4a34635872908da4a5420597f7070d015631580a9277620e4055401580661624c60809d001e00543c983c500660064211874500aa039c29b85890006018c02b869103124e7449c8839107622b4cdc880f10a6237407592cf011e02a40508357109a058c11c816d2fe20b2c02d911d1975028606c81c700061d843b182ff09e60284a958cba8153162400189192fd10056007801500770f4c34840158066003c04e80a9002a1624c6040158006162401d82db042a1c6c057983901ea005425494c50ae6117c10140af8b125e2c00187ef1df102a602a80a901cd00eeb69914701ea00ea054c0a9006502ae9ce86908153000c63583b3089102760198589001e000c045409b8d8e5b4c04d405580661624007800300aa022a04dd1470ab61b0407a87ef1ded023641c8915273a4a241f3408b8d8e6304bc580f50fde156c3608f0480ab14dc2c48003003211bc3c391c53182540cbc584230e5a046407a87ef18d606cc72d835d03b63bbc0d78ed48073149c01186830d8e000c348893903120f4c8ed8161009a31ac03286bf0c3e185411c9180801f00cc00780e70072117402a80eb251a00cc00780e70d8e00e422e842300aa4574075818d0b32133429b986d2a1e162c121995d0922083c011800318d60d7404584e90952156c7de8f8b04c6096c13282491c2e3dd438c8fe48117000c21a808c80ab108c29b858b33722454944915d030500e6019800f01ce162c011805501164a2434f8915122e49b446e809b2d9e124401c409b877a108a045c183030a11bc00c86f90846170c10240558066003c073932d01d500e63698673100d003e0458063007206140078055013613a403381832512245493689670409026e02a800f0072060c2c39289122a49b41028193012b053c294818512262454319926d261a136c4b3929d0df20fdc80a4055801e00e4045803303aa025429b8589099a1e642d0801b00c61664001805505b6060c94483d51226245448b91f53372203c42988dd0e06108c11c872706e2193449c82cb01ee46541bf8cbb0e5e1d2c23140958f32168400d8063000613a48bc84a3084601543938f9b2d6a05041fb8159011b24540494055800631aa007c08b0072065c3cc80330d8e00642119439040a1624266801907320e4c00795ca807300e401980eb041e0ea201cc03909d200cc046842301d606341078fe68073023421180eb0f3200cc2d08019003615040458003031a083cc3681830d3e015449c803918d5015606980630946000c3a392890efa245c484959311ba31b4a6d86d3047219cc02a408d8066000c0468cc70b7e03aa046c03331f603aa045c033318e00ccc33821109d20034045842323b202340564093a512331a046c0e70006331c515877d03362c3a045c03309d20034001808b0c5614c43a288ef0eca0d741ab9369110e24e4046849526aa01942408b0e811b619c6368b110a861b42045c757242a4a2423e4081800614d49d987592a46050466a885518e101d637c808a8067135c019406999f2132a019c00300ea167434883d306221604a2695a700d24cecc50806309d24e748ad88b3118216a4c2480eb1976081449c8423092200cc2908419099a02043a6851f2ea6055a042c3b5003901fe011800301b6007203ac691000654dc663406989321a8407080e280c3008c11840598092182cb0d802305460332025c87b0e2d01062ce87530a3d00ee3f78edc806f07cc062403380965c4c20a402f80f6108a015d0d508624322011c02305a666ec01b825d003a00bc01581810056008c37380328057008c015878d00761b9c17d403b8f1a00dc017802b00760c0c3048041101a0124396840e8083097c03f825d003a026c0bb84e9051a040201dc02f00460b4c01b825d1c8e1e3412f96450172023201bc02305a600bc01580370f1a00ec17d86e7010a077201dc09d004500decdd82068047227c0118075005e00dc0688136806f008c03a80dc8047)))) (q (q (ReplayFast.packedGroup 6 0x18e2c4814307da5b9c0df851d03163d043bb800102920afa013c60b009209140a180270846003c1ba87710fe20d3a028c7f10ee1009e07c82390c16012412281432926135402c80e707da022c0cb87570e0203ec1d38367004a01c403180dd04a606bc0e182a5026a04844f3802700a2070403681310ff2206407940dd850a1fc40df4063831a0374053806281f708e402c80e707da579c65f40f984720fb402c80d101ce0e9c0ce40f78846039c10280f7064101d63ba80750a3d0006000831481ef000433e40998002026207ac0010d3903ce000815a81e300045dd40ef80022b32074c001178103960008bc881c702bc026800f054e1fc43ba401b80360782070c0a71fc101560a180548117057429e808a8127005c7a0809281bb146c0d4808480bf017c38b40db88220a9a06cc1af0145015602a80848037128c00d40d58e2e0a9c25180af003500be3708029833a00bc0608fe100521294050402980524f9c21b40298052033e38b80cf059d026e1e1809a819f0674017c02301ce0eac1da8b8280533f84014802327d2028425284368053108c7f080e7005e036c0678fed0cf219dc05080d504be099c1328259094a3de470c8fc11f1e0144000802906d62e22067c0e70846036c06786c72c76655c33180d881b73f847f486cf0d9a18ac7f68fef0d8e58ec04a97330c063de44ed8fda81b3108c073802f1fc2105424380d50685033e0ce85f90bf6033a06ac423005e3f8424f8436805f3f8434b85b90b76158c28382e90c5612547f480ad040a121c37f86151fe217ec01740878002021a068c0011705033e7f687a11fe1032e1b283a7057d032600a82d4818b00f402394e681830b3c38b40b98de60b9205bc019019502d607d838e815f03ec4a040ab81f6130a054c0fb01e5029e07d8218814703ec10e409181f60852031c09100c502861668062813b08ac08a406f80de524204dd775198d025601186928127008c138408f80461a0a046c427080d022e213840c8113109c204408588b213a2040c40109d101fe25584e880f711142744079888e13a203ac43d09d101ce21d84e880e3192c274406b87fe13a202dc44309d1015e20e84e880ab106c274404d8a8a13a2001cb1100062b2201dc3fb198d00ce44a8b1c806326d40018954805f017c327401d87560072015c023009a0e8200dc02b1c8d003e32684e8801b13a425b80628003000c00d800d0b26003c00080f900c600bc0538019115e12d4211991d0d2208140c494fd0e8a13242938839102a023ca67402f80360004017986d041e06340068467001e03e40318003198e00cc09389171126071427484b5011e652434b8772805f1a44006800f0002000c66386ab0066247a00ac4b509d1000600a831100021a4200ac02f002a018a017c00d01c2079c23380fb04325f2a007c00f0e2d00360078717001a13a401d803100aa0a4c0b8811105425a2c68f852d005e039a02ac24b003500c600d800d09d2092c01d801b00060a4c0b889b5054200c49ce83b9084500360078055001a015c38b805f0221015e0068427001e000c0538716801b015400d800f0006015c00685310a56108c4dd80311a49003602a8057084e003400d800f000601c45fd89bb1a4a00c4211939d106e20e441588ad00b60fb403580e7059e18a41da801d0112018a02dc003033e5f2402d8cd480e3160402a8427001a006c00780030b4e22cc45f915b10264e745fe82cf00fe019404480630942659a035c0230bc5016e03c80e680af109c006800319ca0f9c295929a801b000c00681e880ab015426b86912cbe0c4202ac00f0e2e00ee001805480671dec3be80e7004611c200dc00f0e2e00cc02b801b001a00649b988af01ce00ec102401b830600cc26b80030036003c38b805580be32ea00dc01b01d5007e01195c080371aac007871700661d1c1ea87d1122a245c45688930036039c011860d003e01ec21180752201007e9bd9373021a018a00dc3d50d561d1c3e88915122e224c00787c90e2e00cc000879900360fb400f805700aa162429b99b90845015e26b8032803f1e643e4800100360fb41ea86ab0e8e1f4448b88930006007c02a84de803f108c1028363003d015661d837100c63cec0864033801e00cc02a80190a821c5c9b0858b01ce1a440019393198d0156019800f000600e40738055165209bc58a893307a64e4c9ce98a1163a456c10288b3032a0414274405581ce003c00180571a4a26ec5fd93931c160154672405781ce003c02b80138026018a02bd27b116e49b4297800f000601ac5fe896f271a24141f38055836a0fb201cc07b0e2d00ce019803900aa108c051806301b2000c0c4939d313a20e458a926d010251f42744055807200cc0118423001e000c5fe833515b6183403a91be807300cc011800f2b821c5a019c423001e000c073801500c600cc59481cb03124e74a1c80d9313a20e411a8cd680670054031869101ce4e7441b882b0c520b3a00ac00f00270b4c38b400f8006003c0098015084608143a284c90a4e00e402a80e728721bfc0198adb10de165c0c4939d107222b440a81e30ebe104409d84e8806700542118033001e00e497f869080ab008c166403980260054102800f0066000c0318039042a00ec073858b00aa13a429f91c507ba594404d4055884645e4075403b8846) (q (ReplayFast.packedGroup 6 0x1e7c07580d1015a05f4c77884b082e088a003c3850d81000e0028009007a00040068133002a01cc02d800319f2027c36080410c36471495281fb0121000e14a82a90c06001401e8001002a003400481330b3201ec2488049000e16bc04887170022000c0188017009600ac3c781f722e9005e65d86730e2e1b4c2f688e280231a8481a8ecf20e2437c2f58086800f19cc01e8001002a003409980791fde008402585cb2cb10016000803d002a1334006813300f2001c2f785d5081e5cbc002400780961b046f64005800a001c05480628013000401e800d026600542cc807b00e601e402d8049002200941b783ed0012011c0d787f1011a069c03782f8801324e40068133002a1664039807900b6539cb2c809900a206ec004860709a206dc37787370e660184020861b005900262d783ed0b32465c21f981d036e1bcc17280170012594cb438391045d01461f6818b00a21724303807080a306ac099800d00f2539cb2c83ed00b649c49b7972f0e6a0c3405d40258846120413496590132009428e818f27be6184016c04b1e09009638b81bf008e1fc445483d7004a0fb4cde9687081e11842ea80e708d24392012c2fd06163bb2008c01906ea012c36084812cb20264b2883dd1ded000601e807b00f2012405082cf0002034400880a7031a00940164033808e05b427383ed012e0e6a012c02501a212447fb9888804b034400880a7031a01ec03c8025005b108c1ba8051292900961e380a7031a1c5c03d807900b663c43a2836110da21c4b7c885d115a03940128269037e091c1a682d70fe20cec1cd83ec804b0884053818d0b3e01cc02d836f07da215c07884cd00d600b428f89830d6e1b62008c71700f2016c0128033066a0634a4699a906ae0044211403380f2016c03d81692f0e0394211874d06ea1dd43f881b8804b01e41e3871700e6177c2118375037252440714011adf25e1c072939f066900060688033007a01e403d8049004a09a412380a1014600041678717092201741308f6907d2004443683ed10ba0bc41a6405d86be03aa008c0a31c5e3ee47b48fbb07d200442f289e910da21c4077884b10ba061419e886b06aa18c2019c0a1059e0f1c1e280a30e2e124403f8cbe804b028405182cf0e2e1244012803300ba019c03fcb0f27f214bc459921500fe48945fa407fa51256d466389f90b95019e0508025078e00ca02ec3c7197d00ce0518fd2804b0d5c05082cf0e2e009465f80ef2ee20cd41ed854b01c900961e2835701420004167871709220344008c3e906d221d492684e5308616a401980e70af60e82000c03d0ce6028403c80012d0e00140038011025e0172008c0012ace5a1cb44803d016601fc03c859b0c0619cc050807300b60124008818d0146008414a847f04023e847f782bb1fa5004601280670a3e004432f861b295a0e7a033cd911b4e0c246cb83ed2d8a028a008c009000a0044b6283ed01720e1a008c50f01463fbc14a8fa1056e18847c740018c0600f4059807f00e6004404e868d00ce13342cd80a100b60204051818d251a147c49c83ed0db250541e28000813b197cc5340018e2e180c3ec84230002027465f96f901c902761c584de8103004401e80a100f219cc0104067802219cc050803d00f20176053802190b2386407e8ee0802300f403c807b016601fc050804900b6020423c802104d227e414a84cd0b36180c039805d01da00447db893900ce138427180bd07da0dbc051816a80cf13348ba8579076e1ebc92980d92e96019a008c5670aee00443ca81ff07050176053816a8023029400880c48043166c30180490452095402e809d016a029401080c583a204ba04ec4e109c6027205ac4cd2a0102ce05086e70155027e3019142811b1444269808c813b60fc1a083ec807b00f405082cf015d023628184cd2e16536c0b940678dda0be41f640639afa358c07e8d82807b00f438b800b09220fdc03186730c060914046804724fe465c21186f9013d018e3d1800a807b5704005c0c1014200f402380430016039c248804907ee019c37c8607011a02741178673013e108c7cd8062813f18acb12865c813b181c04686f9008e039c1fb80631f36108c3159625122a236c36b97230f3e1a640689517007609cc04e8c5b0d21018e03183ec80cf00f402380090092465c04685c900ce0fb4038c2e5087d019e023804907ee02cc1a0817b06ae108c31580f726be03aa01ec2450c0e180c9e8800b01a217342e385c501ce0e9c1f6803d2e820e04081403d81ce0e9c1f697410c560a3a005c0d101421b1c05a803d00da04d40338071048a0014003800b0086011c0f580fd036611fc04f957905da1e3ca7380f480e31b1c2e285c70c0617f425f85330d7a18ac18d406d8b6216bc22584f904c6181c1eb8070807b0124036803d233609142c485370c0e494c0a080c5112e03aa062d2f703620e941f6406d81ce1b1c05a83d9127203ac036869100a66164211808b803200ea036c18d018a537c0449653277a1e5405d4059841e0264b2c81b28093012411c805907da009c07380d101d6096c06540498472009c02480a080c70e9c06840498146096c022402784b6009c22780270472182c02482452926022c03187f100da01c63b8842280db08e402c80e707da1c043ab860b0092022ca498245004e018c3f88001213d) (ReplayFast.packedGroup 5 0x547f4826304ae09740228f8f1ef20b9c09e95b90069008e0168058800f008c00380e680670dd4023802728d600cc044401d86ea15240078143292a0074028808503c2146428687f100e9014601080010686035a015c79900ce00ac1e3804b80c6108a015c0e700ce00ac0048051320a00ec030804b06b2628c0b383ec80a324e4004869101c205bc0288021004a00ec1ab804d0321019e21b802b8056019c00c893901ce1a44211823f0b164cb41b083c501d614d40344067807600ac0738691265a019c075402b879202dc073803b2b5213fc21194d907d900160158004804b009400240218042001200fc01f0009006e00d8004802b0054002406985be0012033c54b0009018e2ef800480c31394002405f8ade001202ec16900090036006800480b706f4002405987160012028c7d30009013e8b78004809752fc00240499ef60012020d351000900f694480048007000c00240398d3e0012018c4a5000900be3698004805318ac00240178daa0012009d8ef000900260058008800f0014003813e80170014003802301a204fc0734009800a1294251849101a210dc174800b01d6004c00c94510846039c1b5853500120fb43a2818531e20f1c3d682c910e21be416b80c68027001400580eb01a200ec17a8005094a10dc248803b001603ac06896cf00234e9c073400b800a129421b8029041e1a4400581690075002e00284a5086e02dc0684009800a0e9c3808350800b03440178437002200ec00280e7001249c42c493cd002e004c01880e7001600741d5806c80630f3cb5a803130620fb2018c6f90e4e108c016874117cd004e2c4805f002601641d583a70002228c1f64009879e017c0098011001200c404c965907ba3be2018c20f019d00be00885a1005e108c01c80e701820ac401d402f86c2026c008c01107c60302008c691005e034400980a70f265e1c2118011293d00be00c842301a21a44bc3801280531244014401d80460074073402d86c20d8c587402b8d8e01a2012c6c7015d008636380aa803f1b1c025401781921c5a00ac6c701a900460178716801b1b1cc644009809e1c5a003c6c70129001600f871680071b1cb0f4001801200f40008015026601ec03c805b009200140018007001a632436085d50032471421180e701a2014c03e8690801b00f402d8001009201e403d8009000a000c00383f726de16dc93880e70aca003400c87db08461cf40688361212e0812006c03d00b6012403c807b000200240028003000e4dbc00a800d026612440084007802a003409984910b5e02440038385019a00460258717097e039c8718e4d206a437c33b803b11ee))) (q (q (ReplayFast.packedGroup 4 0x44940f28438801f03ac211874508460dacb7298e111f5003615f82650a65001600780a3086e00c400285210a9205742d58423005202fa002c015001e028c053818d0b3e001c0028423003a0dd400681bf0066006c006800f0146029c0c6800508460dd4003859f003a06fc0198437009222e446e88bf10ee00540188627002e007c0108049116e22cc0188259208614ac0188591004607f429580310b220d2c1a48e4705863bec6c0952e804738f46f090c1085266aa010c3c506b5007e1f48259058240ea006c437001e028c053818d0b3e0014211801d009222fc4098375002a00c40328077035a020c084810b1272099c06980b1006e234400683ed04ba58da006c9390b3e001c11c822502f60ce4393858f071208bc6f39173098900161b084370062005400780a3014e06340038059078a0084313802900aa050c04281e10a320d0c02b8027003e001400695bd00861aea00fc7e1003e017a010d8891172237445b88ad0a5a005c3b286990e7a1d043f0803a802b003c05180a7031a167c21b8031000e00840128001068605740a1801d054e108c313852d017e6222007c43700623f84012801502ba00841a180070002050c15383c7001e012a00ac43700623f8401280210686001c0008015084610dc1e38022802b3f6c3ab804d001e) (ReplayFast.packedGroup 3 0x4001808b0009000e0158010800300ac07380050006108c01482e90c7e1d14002800300520ba41b586270012001c00680911fc2014c0008133040a0a8426495052a7a164c03288ef01b6237a006c74500260dac00686ff01d20e6416b82c8801b14d42e04003801203ac00180e7001e108c1b58535001a1d14020400d884600341b587a10ec217b447d400d86d60034002400f800a000c075801901ce4e9c01d4003800a16642c5878d001e1504a6c96cf23b224e41f68091019a18ec0cc81d50c02023c38881750f06024c00a800303f6005c2bc4003b03a11cc001803e802f15b423a95be802b07543c6829f052e)) (q (ReplayFast.packedGroup 2 0x14001801908460004bc3869080070004348805d0075000649c80050002083cc7d939130da00ec1e280d3007a1d1c02d8917123609ac44988dd10ee000c073944507da037c0b280c30f2a050c0e280ac800700e49c883c50a86083c0ea818d0b1647641df80090846013c01781430ce613ac0dd400181d6) (ReplayFast.packedGroup 0 0x2002c050400181a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40139 : (runProg 6 (evenMask 217) (s40139,get4 s40139 0) p40139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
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
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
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
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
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
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h38 h64 h78 h84 h87 h88 h93 h96 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,(R (R Z7422 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z767,Z4698,Z767,Z767⟩,⟨Z1772,(R Z5275 u96 96),Z1772,Z1772⟩,⟨(R u113 Z2553 113),Z6742,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z180,Z3637,(R (R Z7704 u64 64) u128 128),Z180⟩,⟨Z1103,(R (R (R Z4860 u38 38) u96 96) u102 102),Z1103,Z1103⟩,⟨Z2035,Z5623,Z2035,Z2035⟩,⟨Z2762,Z6937,Z2762,Z2762⟩⟩,⟨⟨Z360,Z3873,Z360,Z360⟩,⟨Z1320,Z4985,Z1320,Z1320⟩,⟨(R u43 Z2225 43),Z5800,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2959,(R (R Z7162 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R u43 Z519 43),Z4238,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1497 93),(R (R Z5148 u78 78) u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2333 45),Z6145,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 Z3113 45),(R Z7311 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3434,Z7458,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4726,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1828 107),Z5300,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2616 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3713,(R (R Z7775 u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R u88 Z1133 88),(R (R Z4881 u38 38) u102 102),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2067,Z5647,Z2067,Z2067⟩,⟨(R u23 Z2797 23),Z6988,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z394,Z3982,Z394,Z394⟩,⟨Z1342,Z5027,Z1342,Z1342⟩,⟨Z2242,(R (R Z5826 u38 38) u102 102),Z2242,Z2242⟩,⟨Z2985,Z7191,Z2985,Z2985⟩⟩,⟨⟨(R Z590 u16 16),Z4462,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1519,(R Z5164 u78 78),Z1519,Z1519⟩,⟨Z2435,Z6328,Z2435,Z2435⟩,⟨Z3176,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,(R (R Z7538 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z926,(R (R Z4758 u78 78) u96 96),Z926,Z926⟩,⟨Z1870,Z5442,Z1870,Z1870⟩,⟨Z2666,Z6865,Z2666,Z2666⟩⟩,⟨⟨(R Z273 u38 38),Z3765,Z7797,(R Z273 u38 38)⟩,⟨(R u23 Z1166 23),(R Z4908 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R Z2098 u102 102),(R (R (R Z5764 u38 38) u96 96) u102 102),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R Z2837 u87 87),Z7023,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z459,Z4116,Z459,Z459⟩,⟨Z1359,Z5052,Z1359,Z1359⟩,⟨(R u107 Z2274 107),Z5850,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3005 43),Z7251,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z616,(R Z4574 u96 96),Z616,Z616⟩,⟨Z1563,(R Z5182 u78 78),Z1563,Z1563⟩,⟨(R u49 Z2496 49),Z6534,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3207 u128 128),(R (R (R Z7361 u16 16) u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3578,(R (R Z7617 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R u84 Z1031 84),Z4782,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z1931 109),Z5502,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2712 113),Z6908,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3831,(R (R Z7848 u64 64) u128 128),(R u23 Z320 23)⟩,⟨(R u93 Z1286 93),Z4931,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,(R Z5780 u96 96),Z2198,Z2198⟩,⟨(R u88 Z2876 88),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z485,(R Z4172 u78 78),Z485,Z485⟩,⟨(R u27 Z1420 27),(R Z5089 u78 78),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u109 Z2314 109),Z5990,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3074 u64 64),(R (R Z7292 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4626 u38 38) u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1646 u16 16) u24 24),Z5238,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2521 113),Z6605,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3262 u128 128),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3392,Z7440,(R u65 Z21 65)⟩,⟨Z775,Z4703,Z775,Z775⟩,⟨(R Z1779 u102 102),Z5283,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2557 113),(R Z6766 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3654,(R (R Z7732 u64 64) u128 128),(R u84 Z184 84)⟩,⟨Z1113,(R Z4864 u96 96),Z1113,Z1113⟩,⟨Z2044,(R (R Z5628 u38 38) u102 102),Z2044,Z2044⟩,⟨Z2775,Z6942,Z2775,Z2775⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3877,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1324,Z4989,Z1324,Z1324⟩,⟨(R u107 Z2229 107),Z5811,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2965,(R Z7173 u16 16),Z2965,Z2965⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4252,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u93 Z1503 93),(R (R Z5152 u78 78) u96 96),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2356 109),Z6190,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3137 109),(R Z7316 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3451,Z7469,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4734,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1841,Z5305,Z1841,Z1841⟩,⟨Z2633,Z6813,Z2633,Z2633⟩⟩,⟨⟨(R u65 Z233 65),Z3722,(R (R Z7781 u64 64) u128 128),(R u65 Z233 65)⟩,⟨(R u88 Z1137 88),Z4891,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2080,Z5651,Z2080,Z2080⟩,⟨(R u23 Z2806 23),(R (R Z7000 u64 64) u128 128),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4020 u38 38) u102 102),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1346,(R (R Z5032 u38 38) u102 102),Z1346,Z1346⟩,⟨(R u43 Z2246 43),(R (R Z5830 u38 38) u102 102),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2989,Z7198,Z2989,Z2989⟩⟩,⟨⟨Z596,(R Z4554 u96 96),Z596,Z596⟩,⟨Z1533,(R (R (R Z5168 u38 38) u78 78) u102 102),Z1533,Z1533⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6348 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3182 u64 64),(R Z7348 u16 16),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,Z7578,(R u65 Z71 65)⟩,⟨(R u27 (R u23 Z953 23) 27),(R Z4763 u78 78),(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨Z1877,(R (R Z5481 u38 38) u102 102),Z1877,Z1877⟩,⟨(R u84 Z2672 84),(R (R Z6877 u64 64) u128 128),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3794,(R (R Z7822 u64 64) u128 128),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R u23 Z1172 23) u24 24),(R Z4914 u78 78),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5768 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2841,(R (R Z7030 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z466,(R (R Z4149 u78 78) u96 96),Z466,Z466⟩,⟨(R u27 Z1368 27),Z5056,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u107 Z2278 107),Z5856,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u43 (R u27 Z3019 27) 43),(R (R Z7256 u64 64) u128 128),(R u43 (R u27 Z3019 27) 43),(R u43 (R u27 Z3019 27) 43)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4582 u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u27 Z1578 27),(R Z5186 u78 78),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2508 113),Z6554,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3211,(R Z7366 u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3602,Z7623,(R Z162 u20 20)⟩,⟨(R u84 Z1039 84),Z4809,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z2006,(R Z5608 u96 96),Z2006,Z2006⟩,⟨(R u113 Z2719 113),(R Z6919 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z335,Z3847,Z335,Z335⟩,⟨Z1308,Z4935,Z1308,Z1308⟩,⟨Z2202,(R Z5784 u96 96),Z2202,Z2202⟩,⟨(R u88 Z2885 88),Z7098,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z499,(R Z4188 u78 78),Z499,Z499⟩,⟨Z1429,(R Z5096 u78 78),Z1429,Z1429⟩,⟨(R u109 Z2319 109),Z6042,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3080,(R Z7297 u16 16),Z3080,Z3080⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4636 u38 38) u102 102),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5242,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z6698 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3323,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3397,Z7447,(R u65 Z25 65)⟩,⟨Z812,Z4714,Z812,Z812⟩,⟨Z1784,(R (R Z5288 u38 38) u102 102),Z1784,Z1784⟩,⟨(R u49 Z2587 49),(R Z6773 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z189,Z3683,(R (R Z7740 u64 64) u128 128),Z189⟩,⟨(R u88 Z1123 88),(R (R Z4868 u38 38) u102 102),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2049,Z5633,Z2049,Z2049⟩,⟨(R Z2783 u102 102),Z6960,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z383,Z3881,Z383,Z383⟩,⟨Z1330,(R Z5014 u96 96),Z1330,Z1330⟩,⟨(R u107 Z2234 107),(R (R Z5818 u38 38) u102 102),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2973,(R Z7178 u16 16),Z2973,Z2973⟩⟩,⟨⟨(R u107 Z551 107),(R Z4432 u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1509 93),(R (R Z5156 u78 78) u96 96),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6230 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3145 109),(R Z7321 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,(R (R Z7482 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R Z904 u20 20),(R (R Z4743 u38 38) u102 102),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1853,Z5309,Z1853,Z1853⟩,⟨(R Z2652 u20 20),Z6849,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z247,Z3756,(R (R Z7786 u64 64) u128 128),Z247⟩,⟨Z1146,Z4898,Z1146,Z1146⟩,⟨Z2084,(R Z5755 u96 96),Z2084,Z2084⟩,⟨Z2818,Z7005,Z2818,Z2818⟩⟩,⟨⟨(R u1 Z414 1),Z4070,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1350,Z5039,Z1350,Z1350⟩,⟨(R u43 Z2250 43),(R (R Z5834 u38 38) u102 102),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2993,Z7217,Z2993,Z2993⟩⟩,⟨⟨Z605,(R (R (R Z4559 u38 38) u96 96) u102 102),Z605,Z605⟩,⟨Z1537,(R Z5172 u78 78),Z1537,Z1537⟩,⟨Z2479,(R (R Z6448 u64 64) u128 128),Z2479,Z2479⟩,⟨Z3191,(R Z7353 u16 16),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3536,Z7598,(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1016 84) 88),(R Z4767 u78 78),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1884,(R (R Z5485 u38 38) u102 102),Z1884,Z1884⟩,⟨(R u49 Z2682 49),(R Z6885 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3813,(R (R Z7832 u64 64) u128 128),(R (R Z299 u78 78) u102 102)⟩,⟨(R u88 Z1243 88),(R Z4918 u78 78),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5772 u96 96),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7036 u64 64) u128 128),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z474,(R (R (R Z4158 u38 38) u78 78) u102 102),Z474,Z474⟩,⟨(R u27 Z1383 27),(R (R (R Z5065 u38 38) u78 78) u102 102),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2301 45),Z5865,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3037 107),(R (R Z7264 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4586 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1582,(R Z5190 u78 78),Z1582,Z1582⟩,⟨(R u113 Z2512 113),Z6574,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3236 u64 64),(R Z7371 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3616,(R (R Z7631 u64 64) u128 128),(R Z167 u20 20)⟩,⟨(R u93 Z1076 93),Z4829,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2021,(R Z5612 u96 96),Z2021,Z2021⟩,⟨Z2731,(R Z6925 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z348,Z3859,Z348,Z348⟩,⟨Z1312,Z4959,Z1312,Z1312⟩,⟨Z2206,(R Z5788 u96 96),Z2206,Z2206⟩,⟨(R u113 Z2928 113),Z7138,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4216 u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u84 Z1454 84),(R Z5101 u78 78),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2324 109),Z6074,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3100 u128 128),(R Z7302 u16 16),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z750,(R (R Z4644 u38 38) u102 102),Z750,Z750⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5246,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z6712 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3328,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3413,Z7454,(R u65 Z29 65)⟩,⟨(R (R Z827 u78 78) u96 96),Z4718,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u107 Z1815 107),Z5293,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3691,(R (R Z7758 u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1127,(R (R Z4877 u38 38) u102 102),Z1127,Z1127⟩,⟨Z2057,Z5643,Z2057,Z2057⟩,⟨Z2787,Z6966,Z2787,Z2787⟩⟩,⟨⟨Z388,Z3885,Z388,Z388⟩,⟨Z1338,(R Z5018 u96 96),Z1338,Z1338⟩,⟨(R u107 Z2238 107),(R (R Z5822 u38 38) u102 102),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2979,(R Z7184 u16 16),Z2979,Z2979⟩⟩,⟨⟨Z579,Z4453,Z579,Z579⟩,⟨(R u93 Z1515 93),(R Z5160 u78 78),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3158,(R Z7326 u16 16),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,(R (R Z7500 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u84 Z920 84),Z4749,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1862,(R (R Z5435 u38 38) u102 102),Z1862,Z1862⟩,⟨Z2662,Z6853,Z2662,Z2662⟩⟩,⟨⟨Z268,Z3761,Z7791,Z268⟩,⟨(R u23 Z1162 23),Z4902,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2094,(R Z5759 u96 96),Z2094,Z2094⟩,⟨Z2830,(R (R Z7015 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4092 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1354,Z5048,Z1354,Z1354⟩,⟨(R u107 Z2270 107),Z5838,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2997,Z7244,Z2997,Z2997⟩⟩,⟨⟨Z612,(R Z4568 u96 96),Z612,Z612⟩,⟨(R Z1544 u29 29),(R Z5177 u78 78),(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨(R Z2485 u128 128),Z6514,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3203,(R Z7357 u16 16),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3561,Z7602,(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),(R (R Z4776 u38 38) u102 102),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1888,Z5491,Z1888,Z1888⟩,⟨(R u49 Z2692 49),Z6898,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u23 Z308 23),Z3826,(R (R Z7841 u64 64) u128 128),(R u23 Z308 23)⟩,⟨(R u27 Z1257 27),Z4924,(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨Z2176,(R Z5776 u96 96),Z2176,Z2176⟩,⟨Z2867,(R Z7054 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z480,(R Z4168 u78 78),Z480,Z480⟩,⟨(R u27 Z1414 27),(R Z5069 u78 78),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2309 45),Z5869,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3056,(R (R Z7282 u64 64) u128 128),Z3056,Z3056⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4600,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u23 Z1592 23),Z5217,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2516 113),(R (R Z6597 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3255,(R Z7381 u16 16),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z176,Z3620,Z7693,Z176⟩,⟨Z1095,Z4835,Z1095,Z1095⟩,⟨Z2026,(R Z5616 u96 96),Z2026,Z2026⟩,⟨Z2749,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R Z352 u87 87),Z3863,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1316,Z4965,Z1316,Z1316⟩,⟨(R u43 Z2221 43),(R (R Z5792 u38 38) u102 102),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2946,(R (R Z7151 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R Z510 u78 78),Z4226,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1493 93),(R Z5122 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),Z6090,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3104 u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z755,Z4676,Z755,Z755⟩,⟨(R Z1754 u38 38),(R Z5271 u96 96),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2549 113),Z6725,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3352,Z7414,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3373,Z7434,(R u1 Z18 1)⟩,⟨Z772,Z4700,Z772,Z772⟩,⟨Z1773,(R Z5276 u96 96),Z1773,Z1773⟩,⟨(R u113 Z2554 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3639,(R (R Z7711 u64 64) u128 128),(R u84 Z181 84)⟩,⟨Z1104,(R Z4861 u96 96),Z1104,Z1104⟩,⟨Z2038,Z5624,Z2038,Z2038⟩,⟨Z2769,Z6939,Z2769,Z2769⟩⟩,⟨⟨Z366,Z3874,Z366,Z366⟩,⟨Z1321,Z4986,Z1321,Z1321⟩,⟨(R u107 Z2226 107),Z5803,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2960,(R (R Z7169 u64 64) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u43 Z521 43),Z4240,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u93 Z1498 93),(R (R (R (R Z5149 u38 38) u78 78) u96 96) u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),(R (R Z6166 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3117 45),(R Z7313 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨Z35,Z3436,Z7459,Z35⟩,⟨(R u49 (R u1 Z849 1) 49),Z4730,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1830 107),Z5301,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2617 113),Z6797,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3715,Z7776,(R u65 Z227 65)⟩,⟨(R u88 Z1134 88),(R (R Z4882 u38 38) u102 102),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2068,Z5648,Z2068,Z2068⟩,⟨(R u23 Z2803 23),(R (R Z6991 u64 64) u128 128),(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨(R u88 Z395 88),Z3984,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1343,Z5028,Z1343,Z1343⟩,⟨(R u43 Z2243 43),(R (R Z5827 u38 38) u102 102),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2986,Z7192,Z2986,Z2986⟩⟩,⟨⟨(R Z591 u16 16),Z4463,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1530,(R (R (R Z5165 u38 38) u78 78) u102 102),Z1530,Z1530⟩,⟨(R Z2456 u64 64),Z6334,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3179 u64 64),(R Z7343 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,(R (R Z7556 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z927,(R Z4759 u78 78),Z927,Z927⟩,⟨Z1874,(R (R (R Z5465 u38 38) u96 96) u102 102),Z1874,Z1874⟩,⟨(R u84 Z2669 84),(R (R Z6868 u64 64) u128 128),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z276,Z3771,(R (R Z7807 u64 64) u128 128),Z276⟩,⟨(R u23 Z1167 23),(R (R Z4911 u78 78) u96 96),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R Z2099 u102 102),(R (R (R Z5765 u38 38) u96 96) u102 102),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R Z2838 u87 87),Z7024,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z460,Z4118,Z460,Z460⟩,⟨(R u27 Z1361 27),Z5053,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2275 107),Z5852,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u43 Z3007 43),Z7252,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z617,(R Z4575 u96 96),Z617,Z617⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z5183 u78 78),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u49 Z2505 49),Z6542,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3208 u128 128),(R Z7363 u16 16),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3581,Z7618,Z139⟩,⟨(R u88 (R u84 Z1032 84) 88),Z4783,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u109 Z1936 109),Z5503,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2713 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z328,Z3832,(R (R Z7850 u64 64) u128 128),Z328⟩,⟨(R u93 Z1287 93),Z4932,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2199,(R Z5781 u96 96),Z2199,Z2199⟩,⟨Z2878,Z7073,Z2878,Z2878⟩⟩,⟨⟨Z488,(R Z4176 u78 78),Z488,Z488⟩,⟨(R u27 Z1423 27),(R Z5093 u78 78),(R u27 Z1423 27),(R u27 Z1423 27)⟩,⟨(R u109 Z2315 109),(R (R Z6026 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3075 u64 64),(R Z7293 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4628 u38 38) u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1647 u24 24) u64 64),(R (R Z5239 u38 38) u102 102),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨Z2522,(R (R Z6628 u64 64) u128 128),Z2522,Z2522⟩,⟨Z3263,(R Z7388 u16 16),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3393,Z7442,(R u65 Z22 65)⟩,⟨Z776,Z4704,Z776,Z776⟩,⟨(R Z1780 u102 102),(R (R Z5285 u38 38) u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2558 113),(R Z6768 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z185,Z3656,Z7733,Z185⟩,⟨Z1114,(R Z4865 u96 96),Z1114,Z1114⟩,⟨Z2046,(R (R Z5629 u38 38) u102 102),Z2046,Z2046⟩,⟨Z2778,(R (R Z6945 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3878,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1325,Z4990,Z1325,Z1325⟩,⟨(R u107 Z2230 107),Z5812,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2968,(R Z7174 u16 16),Z2968,Z2968⟩⟩,⟨⟨(R u107 Z542 107),(R Z4429 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1504 93),(R (R Z5153 u78 78) u96 96),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2358 109),Z6194,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3139 109),(R Z7317 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3452,Z7475,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4736,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1847,Z5306,Z1847,Z1847⟩,⟨Z2645,(R (R Z6817 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z237 65),Z3724,Z7782,(R u65 Z237 65)⟩,⟨Z1139,Z4894,Z1139,Z1139⟩,⟨Z2081,Z5652,Z2081,Z2081⟩,⟨(R u23 Z2807 23),Z7002,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u88 Z399 88),Z4044,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1347,(R (R Z5033 u38 38) u102 102),Z1347,Z1347⟩,⟨(R u43 Z2247 43),(R (R Z5831 u38 38) u102 102),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2990,Z7200,Z2990,Z2990⟩⟩,⟨⟨Z597,(R Z4556 u96 96),Z597,Z597⟩,⟨Z1534,(R (R (R Z5169 u38 38) u78 78) u102 102),Z1534,Z1534⟩,⟨(R (R Z2460 u16 16) u64 64),Z6366,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3183,(R Z7349 u16 16),Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z87,Z3496,Z7584,Z87⟩,⟨(R u27 (R u23 Z954 23) 27),(R Z4764 u78 78),(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨Z1879,(R (R Z5482 u38 38) u102 102),Z1879,Z1879⟩,⟨(R u84 Z2673 84),(R (R Z6880 u64 64) u128 128),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z296 u102 102),Z3799,(R (R Z7826 u64 64) u128 128),(R Z296 u102 102)⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z4915 u78 78),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5769 u96 96),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2843,Z7032,Z2843,Z2843⟩⟩,⟨⟨Z470,(R (R Z4150 u78 78) u96 96),Z470,Z470⟩,⟨(R u27 Z1369 27),(R Z5060 u78 78),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u45 Z2298 45),Z5858,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u107 Z3028 107),Z7257,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4583 u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u27 Z1579 27),(R Z5187 u78 78),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2509 113),Z6562,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3232 u64 64),(R Z7367 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3613,(R (R Z7626 u64 64) u128 128),(R Z164 u20 20)⟩,⟨Z1042,Z4810,Z1042,Z1042⟩,⟨Z2017,(R (R (R Z5609 u38 38) u96 96) u102 102),Z2017,Z2017⟩,⟨(R u113 Z2720 113),(R Z6921 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z341,Z3849,Z341,Z341⟩,⟨Z1309,Z4936,Z1309,Z1309⟩,⟨Z2203,(R Z5785 u96 96),Z2203,Z2203⟩,⟨(R Z2887 u128 128),(R (R Z7106 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z500,Z4202,Z500,Z500⟩,⟨Z1432,(R Z5097 u78 78),Z1432,Z1432⟩,⟨(R u109 Z2321 109),Z6046,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3093,(R Z7298 u16 16),Z3093,Z3093⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4638 u38 38) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5243,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z6700 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3324,(R Z7393 u16 16),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3399,Z7449,(R u65 Z26 65)⟩,⟨Z821,Z4715,Z821,Z821⟩,⟨(R u43 Z1789 43),(R (R Z5289 u38 38) u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2591 49),(R Z6774 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z194,Z3684,(R (R Z7747 u64 64) u128 128),Z194⟩,⟨(R u88 Z1124 88),Z4873,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2054,Z5635,Z2054,Z2054⟩,⟨(R Z2784 u102 102),Z6961,(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u88 Z385 88),Z3882,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1333,(R Z5015 u96 96),Z1333,Z1333⟩,⟨(R u107 Z2235 107),(R (R Z5819 u38 38) u102 102),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2975,(R Z7179 u16 16),Z2975,Z2975⟩⟩,⟨⟨(R u107 Z556 107),Z4433,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1510 93),(R (R (R Z5157 u38 38) u78 78) u102 102),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6232 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7322 u16 16),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,(R (R Z7485 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R Z906 u20 20),Z4746,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1856,Z5310,Z1856,Z1856⟩,⟨(R Z2653 u20 20),Z6850,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z249,Z3758,Z7787,Z249⟩,⟨(R u23 Z1159 23),Z4899,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2085,(R Z5756 u96 96),Z2085,Z2085⟩,⟨Z2819,Z7006,Z2819,Z2819⟩⟩,⟨⟨(R u1 Z423 1),(R Z4082 u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1351,Z5040,Z1351,Z1351⟩,⟨(R u43 Z2251 43),(R (R Z5835 u38 38) u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2994,Z7238,Z2994,Z2994⟩⟩,⟨⟨Z607,(R (R (R Z4560 u38 38) u96 96) u102 102),Z607,Z607⟩,⟨Z1538,(R Z5173 u78 78),Z1538,Z1538⟩,⟨(R Z2482 u128 128),Z6498,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3193,(R Z7354 u16 16),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3540,Z7599,(R u1 Z101 1)⟩,⟨(R u84 Z1017 84),Z4771,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1885,(R (R Z5486 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u49 Z2686 49),Z6886,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z300,Z3816,Z7833,Z300⟩,⟨(R u88 (R u84 Z1246 84) 88),(R Z4919 u78 78),(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5773 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R Z2864 u24 24) u64 64),Z7045,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z475,(R (R (R Z4160 u38 38) u78 78) u102 102),Z475,Z475⟩,⟨(R u27 Z1384 27),(R Z5066 u78 78),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u45 Z2306 45),Z5866,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3042 107),(R (R Z7271 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4587 u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u27 (R u23 Z1589 23) 27),(R Z5191 u78 78),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u113 Z2513 113),Z6586,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3237,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z172,Z3617,(R (R Z7632 u64 64) u128 128),Z172⟩,⟨(R u93 Z1077 93),(R (R Z4830 u38 38) u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2022,(R Z5613 u96 96),Z2022,Z2022⟩,⟨Z2734,(R Z6926 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z349 u87 87),Z3860,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1313,Z4960,Z1313,Z1313⟩,⟨(R u43 Z2212 43),(R (R Z5789 u38 38) u102 102),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2934 113),Z7142,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4219,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1455,(R (R Z5117 u78 78) u96 96),Z1455,Z1455⟩,⟨(R u109 Z2325 109),Z6078,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3101 u128 128),(R Z7303 u16 16),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z751,(R (R Z4646 u38 38) u102 102),Z751,Z751⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5268 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6715 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3337,Z7402,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3417,Z7455,(R u65 Z30 65)⟩,⟨(R Z828 u96 96),Z4719,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u107 Z1818 107),Z5294,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2612 113),Z6784,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3707,(R (R Z7762 u64 64) u128 128),(R u1 Z211 1)⟩,⟨Z1128,(R (R Z4878 u38 38) u102 102),Z1128,Z1128⟩,⟨Z2058,Z5644,Z2058,Z2058⟩,⟨Z2789,Z6967,Z2789,Z2789⟩⟩,⟨⟨(R u88 Z389 88),Z3886,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1339,(R Z5019 u96 96),Z1339,Z1339⟩,⟨(R u107 Z2239 107),(R (R Z5823 u38 38) u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2982,(R Z7186 u16 16),Z2982,Z2982⟩⟩,⟨⟨(R Z586 u16 16),Z4455,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1516 93),(R Z5161 u78 78),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6306,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3163,(R Z7327 u16 16),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3464,Z7525,(R u65 Z64 65)⟩,⟨(R u84 Z922 84),Z4750,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1864,Z5437,Z1864,Z1864⟩,⟨(R u84 Z2663 84),(R (R Z6855 u64 64) u128 128),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R Z269 u38 38),Z3762,(R (R Z7793 u64 64) u128 128),(R Z269 u38 38)⟩,⟨(R u23 Z1163 23),Z4903,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2095,(R (R (R Z5761 u38 38) u96 96) u102 102),Z2095,Z2095⟩,⟨Z2834,Z7016,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z440 65),Z4100,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,Z5049,Z1355,Z1355⟩,⟨(R u107 Z2271 107),Z5845,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2998,Z7246,Z2998,Z2998⟩⟩,⟨⟨Z613,(R Z4570 u96 96),Z613,Z613⟩,⟨(R u93 Z1550 93),(R Z5178 u78 78),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R Z2486 u128 128),Z6518,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3204,(R Z7358 u16 16),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3564,(R (R Z7604 u64 64) u128 128),(R u65 Z125 65)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z4779,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1889,Z5493,Z1889,Z1889⟩,⟨(R u49 Z2693 49),(R (R Z6900 u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z309,Z3828,(R (R Z7842 u64 64) u128 128),Z309⟩,⟨(R u27 Z1258 27),(R Z4927 u96 96),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨Z2177,(R Z5777 u96 96),Z2177,Z2177⟩,⟨Z2869,(R Z7059 u16 16),Z2869,Z2869⟩⟩,⟨⟨Z481,(R Z4169 u78 78),Z481,Z481⟩,⟨(R u27 Z1416 27),(R Z5070 u78 78),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u45 Z2310 45),Z5871,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3061,(R (R Z7286 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨Z688,Z4616,Z688,Z688⟩,⟨(R u93 Z1614 93),Z5219,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2517 113),(R (R Z6598 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3258 u128 128),(R (R (R Z7382 u16 16) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3632,Z7695,(R u84 Z177 84)⟩,⟨Z1100,Z4836,Z1100,Z1100⟩,⟨Z2028,(R (R Z5617 u38 38) u102 102),Z2028,Z2028⟩,⟨Z2752,Z6933,Z2752,Z2752⟩⟩,⟨⟨Z353,Z3864,Z353,Z353⟩,⟨Z1317,(R Z4981 u96 96),Z1317,Z1317⟩,⟨(R u43 Z2222 43),(R (R Z5793 u38 38) u102 102),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2952,Z7152,Z2952,Z2952⟩⟩,⟨⟨(R Z511 u78 78),Z4233,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1494 93),(R Z5123 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,Z6094,Z2329,Z2329⟩,⟨Z3105,(R Z7307 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z756,Z4680,Z756,Z756⟩,⟨Z1755,(R Z5272 u96 96),Z1755,Z1755⟩,⟨(R u113 Z2550 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3353,Z7417,Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3375,Z7435,(R u65 Z19 65)⟩,⟨Z773,Z4701,Z773,Z773⟩,⟨Z1777,(R (R Z5277 u38 38) u102 102),Z1777,Z1777⟩,⟨(R u113 Z2555 113),(R Z6764 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z182,Z3641,Z7721,Z182⟩,⟨Z1105,(R Z4862 u96 96),Z1105,Z1105⟩,⟨Z2041,(R (R Z5626 u38 38) u102 102),Z2041,Z2041⟩,⟨Z2771,Z6940,Z2771,Z2771⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3875,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1322,Z4987,Z1322,Z1322⟩,⟨(R u107 Z2227 107),Z5806,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2962,(R (R Z7171 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4245,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u93 Z1500 93),(R (R Z5150 u78 78) u96 96),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2336 45),Z6174,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u45 Z3119 45),(R Z7314 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3437,(R (R Z7460 u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4732,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1833,Z5303,Z1833,Z1833⟩,⟨Z2626,Z6811,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z231 65),Z3716,Z7777,(R u65 Z231 65)⟩,⟨(R u88 Z1135 88),Z4886,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2069,Z5649,Z2069,Z2069⟩,⟨Z2804,Z6992,Z2804,Z2804⟩⟩,⟨⟨(R u88 Z396 88),(R Z4010 u96 96),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1344,(R (R Z5030 u38 38) u102 102),Z1344,Z1344⟩,⟨(R u43 Z2244 43),(R (R Z5828 u38 38) u102 102),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2987,Z7193,Z2987,Z2987⟩⟩,⟨⟨Z592,Z4466,Z592,Z592⟩,⟨Z1531,(R (R (R Z5166 u38 38) u78 78) u102 102),Z1531,Z1531⟩,⟨(R Z2457 u16 16),Z6338,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3180 u64 64),(R Z7344 u16 16),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,(R (R Z7563 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z934,(R (R (R Z4760 u38 38) u78 78) u102 102),Z934,Z934⟩,⟨Z1875,(R (R Z5473 u38 38) u102 102),Z1875,Z1875⟩,⟨(R u84 Z2670 84),Z6870,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z285,Z3773,(R (R Z7816 u64 64) u128 128),Z285⟩,⟨(R u23 Z1168 23),(R Z4912 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2100,(R (R (R Z5766 u38 38) u96 96) u102 102),Z2100,Z2100⟩,⟨(R Z2839 u87 87),(R (R Z7026 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z463,Z4120,Z463,Z463⟩,⟨(R u27 Z1362 27),Z5054,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2276 107),Z5853,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 (R u27 Z3009 27) 43),Z7253,(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨Z618,(R Z4576 u96 96),Z618,Z618⟩,⟨Z1572,(R Z5184 u78 78),Z1572,Z1572⟩,⟨(R u113 Z2506 113),Z6546,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3209,(R Z7364 u16 16),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z141,Z3585,Z7619,Z141⟩,⟨(R u88 (R u84 Z1033 84) 88),Z4800,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R Z1939 u102 102),Z5505,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2714 113),(R Z6917 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z330,Z3842,(R (R Z7851 u64 64) u128 128),Z330⟩,⟨(R Z1304 u91 91),Z4933,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2200,(R Z5782 u96 96),Z2200,Z2200⟩,⟨(R u88 Z2879 88),(R (R Z7081 u64 64) u128 128),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z489,(R Z4184 u78 78),Z489,Z489⟩,⟨Z1425,(R (R (R Z5094 u38 38) u78 78) u102 102),Z1425,Z1425⟩,⟨(R u109 Z2316 109),Z6034,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3077 u64 64),(R Z7294 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z697 u16 16),(R (R Z4632 u38 38) u102 102),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5240,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z6650 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3317,(R Z7389 u16 16),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3394,(R (R Z7443 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z808,Z4705,Z808,Z808⟩,⟨Z1781,(R (R Z5286 u38 38) u102 102),Z1781,Z1781⟩,⟨(R u49 Z2576 49),(R Z6769 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3680,Z7737,(R u84 Z186 84)⟩,⟨Z1115,(R Z4866 u96 96),Z1115,Z1115⟩,⟨Z2047,(R (R Z5630 u38 38) u102 102),Z2047,Z2047⟩,⟨(R Z2781 u102 102),Z6950,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z380,Z3879,Z380,Z380⟩,⟨Z1326,(R Z5012 u96 96),Z1326,Z1326⟩,⟨(R u107 Z2232 107),Z5814,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2970,(R Z7175 u16 16),Z2970,Z2970⟩⟩,⟨⟨(R u107 Z545 107),(R Z4430 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1506 93),(R (R Z5154 u78 78) u96 96),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2361 109),Z6198,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7318 u16 16),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3454,(R (R Z7478 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4738,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1849,Z5307,Z1849,Z1849⟩,⟨(R Z2650 u20 20),(R (R Z6838 u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u65 Z239 65),Z3733,Z7783,(R u65 Z239 65)⟩,⟨Z1140,Z4895,Z1140,Z1140⟩,⟨Z2082,(R (R (R Z5753 u38 38) u96 96) u102 102),Z2082,Z2082⟩,⟨Z2815,Z7003,Z2815,Z2815⟩⟩,⟨⟨Z401,Z4048,Z401,Z401⟩,⟨Z1348,(R (R Z5034 u38 38) u102 102),Z1348,Z1348⟩,⟨(R u43 Z2248 43),(R (R Z5832 u38 38) u102 102),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2991,(R (R Z7201 u64 64) u128 128),Z2991,Z2991⟩⟩,⟨⟨Z602,(R (R (R Z4557 u38 38) u96 96) u102 102),Z602,Z602⟩,⟨Z1535,(R (R (R Z5170 u38 38) u78 78) u102 102),Z1535,Z1535⟩,⟨Z2474,Z6386,Z2474,Z2474⟩,⟨(R Z3184 u64 64),(R Z7351 u16 16),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3517,Z7593,Z88⟩,⟨(R u84 Z972 84),(R Z4765 u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1880,(R (R Z5483 u38 38) u102 102),Z1880,Z1880⟩,⟨(R u84 Z2674 84),(R (R Z6882 u64 64) u128 128),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3800,(R (R Z7829 u64 64) u128 128),(R (R Z297 u78 78) u102 102)⟩,⟨(R u88 (R u84 Z1239 84) 88),(R Z4916 u78 78),(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5770 u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2846,(R (R Z7033 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z471,(R (R Z4152 u78 78) u96 96),Z471,Z471⟩,⟨(R u27 Z1381 27),(R (R Z5063 u78 78) u96 96),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u45 Z2299 45),Z5861,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3031 107),Z7261,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4584 u96 96),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u23 Z1580 23),(R Z5188 u78 78),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2510 113),(R (R Z6566 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3234 u64 64),(R Z7368 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3614,Z7628,(R Z165 u20 20)⟩,⟨(R u23 Z1045 23),Z4812,(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z2018,(R Z5610 u96 96),Z2018,Z2018⟩,⟨(R u113 Z2725 113),(R Z6922 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z344,Z3854,Z344,Z344⟩,⟨Z1310,Z4953,Z1310,Z1310⟩,⟨Z2204,(R Z5786 u96 96),Z2204,Z2204⟩,⟨(R u49 Z2902 49),Z7135,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z501,Z4204,Z501,Z501⟩,⟨(R Z1439 u20 20),(R Z5098 u78 78),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨(R u109 Z2322 109),Z6058,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3094,(R Z7300 u16 16),Z3094,Z3094⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4640 u38 38) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5244,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2527 49),(R (R Z6706 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3325,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3410,Z7451,(R u65 Z27 65)⟩,⟨(R (R Z824 u78 78) u96 96),Z4716,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u43 Z1793 43),(R (R Z5290 u38 38) u102 102),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2602 113),(R Z6775 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3686,(R (R Z7753 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R u88 Z1125 88),Z4874,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2055,Z5636,Z2055,Z2055⟩,⟨(R Z2785 u102 102),Z6962,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z386,Z3883,Z386,Z386⟩,⟨Z1334,(R Z5016 u96 96),Z1334,Z1334⟩,⟨(R u107 Z2236 107),(R (R Z5820 u38 38) u102 102),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2976,(R Z7181 u16 16),Z2976,Z2976⟩⟩,⟨⟨(R Z559 u91 91),Z4450,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1513 93),(R Z5158 u78 78),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7323 u16 16),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,(R (R Z7487 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R Z907 u20 20),Z4747,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1858,Z5311,Z1858,Z1858⟩,⟨(R Z2654 u20 20),Z6851,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z258,Z3759,Z7788,Z258⟩,⟨(R u23 Z1160 23),Z4900,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2092,(R Z5757 u96 96),Z2092,Z2092⟩,⟨Z2821,Z7007,Z2821,Z2821⟩⟩,⟨⟨Z429,(R Z4084 u96 96),Z429,Z429⟩,⟨Z1352,Z5044,Z1352,Z1352⟩,⟨(R u43 Z2252 43),(R (R Z5836 u38 38) u102 102),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2995,Z7239,Z2995,Z2995⟩⟩,⟨⟨Z608,(R Z4562 u96 96),Z608,Z608⟩,⟨Z1539,(R Z5174 u78 78),Z1539,Z1539⟩,⟨Z2483,Z6506,Z2483,Z2483⟩,⟨Z3201,(R Z7355 u16 16),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3553,Z7600,(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),(R Z4774 u96 96),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1886,(R (R Z5487 u38 38) u102 102),Z1886,Z1886⟩,⟨(R u49 Z2687 49),Z6888,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u23 Z303 23),Z3817,(R (R Z7836 u64 64) u128 128),(R u23 Z303 23)⟩,⟨(R (R u88 (R Z1251 u87 87) 88) u96 96),(R Z4920 u78 78),(R (R u88 (R Z1251 u87 87) 88) u96 96),(R (R u88 (R Z1251 u87 87) 88) u96 96)⟩,⟨Z2155,(R Z5774 u96 96),Z2155,Z2155⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7052 u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z477,(R Z4162 u78 78),Z477,Z477⟩,⟨(R u27 Z1385 27),(R Z5067 u78 78),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2307 45),Z5867,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3047 u91 91),(R (R Z7277 u64 64) u128 128),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4588 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R Z5192 u78 78),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u113 Z2514 113),Z6589,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3250,(R Z7378 u16 16),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3618,Z7688,(R u84 Z173 84)⟩,⟨(R u93 Z1088 93),Z4833,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2023,(R Z5614 u96 96),Z2023,Z2023⟩,⟨Z2736,(R Z6927 u16 16),Z2736,Z2736⟩⟩,⟨⟨(R Z350 u87 87),Z3861,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1314,Z4962,Z1314,Z1314⟩,⟨(R u43 Z2213 43),(R (R Z5790 u38 38) u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2937 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4222 u38 38) u102 102),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u84 Z1459 84),(R Z5118 u78 78),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u109 Z2326 109),Z6080,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3102,(R Z7304 u16 16),Z3102,Z3102⟩⟩,⟨⟨Z752,(R (R Z4648 u38 38) u102 102),Z752,Z752⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5269 u38 38) u96 96) u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2531 49),Z6722,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3339,Z7412,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3432,Z7456,(R u65 Z31 65)⟩,⟨(R (R Z829 u78 78) u96 96),Z4720,(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u107 Z1819 107),Z5295,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2613 113),Z6786,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3708,(R (R Z7765 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1131,(R (R Z4879 u38 38) u102 102),Z1131,Z1131⟩,⟨Z2059,Z5645,Z2059,Z2059⟩,⟨Z2795,Z6969,Z2795,Z2795⟩⟩,⟨⟨(R u88 Z391 88),Z3976,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1340,(R Z5020 u96 96),Z1340,Z1340⟩,⟨(R u107 Z2240 107),(R (R Z5824 u38 38) u102 102),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2983,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R Z587 u16 16),Z4458,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1517 93),(R Z5162 u78 78),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6314,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3165,(R Z7328 u16 16),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,Z7532,(R u65 Z65 65)⟩,⟨(R u84 Z923 84),(R Z4751 u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1866,Z5438,Z1866,Z1866⟩,⟨(R u84 Z2664 84),Z6857,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z270 u38 38),Z3763,(R (R Z7795 u64 64) u128 128),(R Z270 u38 38)⟩,⟨(R u23 Z1164 23),(R Z4904 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R Z2096 u102 102),(R (R (R Z5762 u38 38) u96 96) u102 102),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R Z2835 u87 87),(R (R Z7021 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u65 Z446 65),Z4105,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,Z5050,Z1356,Z1356⟩,⟨(R u107 Z2272 107),Z5848,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2999,(R (R Z7247 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z614,(R Z4572 u96 96),Z614,Z614⟩,⟨(R u93 Z1552 93),(R Z5180 u78 78),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u49 Z2490 49),(R (R Z6530 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3205 u128 128),(R Z7359 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,Z7612,(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z4780,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1890,Z5496,Z1890,Z1890⟩,⟨(R u49 Z2694 49),(R Z6901 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u23 Z310 23),Z3829,(R (R Z7845 u64 64) u128 128),(R u23 Z310 23)⟩,⟨(R u27 Z1270 27),Z4928,(R u27 Z1270 27),(R u27 Z1270 27)⟩,⟨Z2178,(R Z5778 u96 96),Z2178,Z2178⟩,⟨(R u88 Z2870 88),(R Z7060 u16 16),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z483,(R Z4170 u78 78),Z483,Z483⟩,⟨(R u27 Z1417 27),(R Z5071 u78 78),(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u45 Z2311 45),Z5872,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3067,(R (R Z7289 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R Z692 u16 16),Z4620,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R (R Z1623 u87 87) u91 91) u96 96),Z5221,(R (R (R Z1623 u87 87) u91 91) u96 96),(R (R (R Z1623 u87 87) u91 91) u96 96)⟩,⟨(R u113 Z2518 113),(R (R Z6599 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3260 u128 128),(R Z7384 u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z178,Z3633,(R (R Z7696 u64 64) u128 128),Z178⟩,⟨Z1101,Z4837,Z1101,Z1101⟩,⟨Z2029,Z5621,Z2029,Z2029⟩,⟨(R Z2757 u38 38),Z6935,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z354,Z3866,Z354,Z354⟩,⟨Z1318,Z4982,Z1318,Z1318⟩,⟨(R u43 Z2223 43),(R (R Z5794 u38 38) u102 102),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2953,Z7158,Z2953,Z2953⟩⟩,⟨⟨Z512,Z4234,Z512,Z512⟩,⟨(R u93 Z1495 93),(R Z5124 u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),(R (R Z6098 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3108 45),(R Z7309 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z758,Z4688,Z758,Z758⟩,⟨(R Z1756 u38 38),(R Z5273 u96 96),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2551 113),(R Z6732 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3357,Z7418,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3378,Z7438,(R u65 Z20 65)⟩,⟨Z774,Z4702,Z774,Z774⟩,⟨(R Z1778 u102 102),Z5281,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2556 113),(R Z6765 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3652,(R (R Z7729 u64 64) u128 128),(R u84 Z183 84)⟩,⟨Z1112,(R Z4863 u96 96),Z1112,Z1112⟩,⟨Z2043,(R (R Z5627 u38 38) u102 102),Z2043,Z2043⟩,⟨Z2773,Z6941,Z2773,Z2773⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3876,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1323,Z4988,Z1323,Z1323⟩,⟨(R u107 Z2228 107),Z5809,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2964,(R (R Z7172 u64 64) u128 128),Z2964,Z2964⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4247,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u93 Z1501 93),(R (R Z5151 u78 78) u96 96),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2339 45),Z6178,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 Z3134 109),(R Z7315 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3439,(R (R Z7467 u64 64) u128 128),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4733 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,Z5304,Z1837,Z1837⟩,⟨Z2628,Z6812,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),Z3719,Z7778,(R u65 Z232 65)⟩,⟨(R u88 Z1136 88),Z4887,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z2072 u38 38),Z5650,(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨(R u23 Z2805 23),Z6997,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z397,(R Z4012 u96 96),Z397,Z397⟩,⟨Z1345,(R (R Z5031 u38 38) u102 102),Z1345,Z1345⟩,⟨(R u43 Z2245 43),(R (R Z5829 u38 38) u102 102),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2988,Z7196,Z2988,Z2988⟩⟩,⟨⟨Z594,Z4468,Z594,Z594⟩,⟨Z1532,(R (R (R Z5167 u38 38) u78 78) u102 102),Z1532,Z1532⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6346 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3181 u64 64),(R Z7347 u16 16),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,(R (R Z7566 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z936,(R Z4761 u78 78),Z936,Z936⟩,⟨Z1876,Z5475,Z1876,Z1876⟩,⟨Z2671,(R (R Z6873 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R Z294 u78 78),Z3793,Z7819,(R Z294 u78 78)⟩,⟨(R (R u23 Z1169 23) u24 24),(R (R (R Z4913 u38 38) u78 78) u102 102),(R (R u23 Z1169 23) u24 24),(R (R u23 Z1169 23) u24 24)⟩,⟨(R Z2101 u102 102),(R (R (R Z5767 u38 38) u96 96) u102 102),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2840,Z7027,Z2840,Z2840⟩⟩,⟨⟨Z465,(R Z4140 u78 78),Z465,Z465⟩,⟨(R u27 Z1365 27),Z5055,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2277 107),Z5854,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),Z7255,(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4578 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u27 (R u23 Z1577 23) 27),(R Z5185 u78 78),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u113 Z2507 113),Z6550,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3210 u128 128),(R Z7365 u16 16),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨Z159,Z3601,(R (R Z7622 u64 64) u128 128),Z159⟩,⟨(R u88 (R u84 Z1034 84) 88),(R (R Z4805 u38 38) u102 102),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1996,Z5507,Z1996,Z1996⟩,⟨(R u113 Z2718 113),(R Z6918 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z331,Z3843,(R (R Z7852 u64 64) u128 128),Z331⟩,⟨Z1307,Z4934,Z1307,Z1307⟩,⟨Z2201,(R Z5783 u96 96),Z2201,Z2201⟩,⟨(R u88 Z2882 88),Z7086,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z495,(R Z4185 u78 78),Z495,Z495⟩,⟨Z1426,(R Z5095 u78 78),Z1426,Z1426⟩,⟨(R u109 Z2317 109),(R Z6038 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3078 u64 64),(R Z7296 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z724,(R (R Z4633 u38 38) u102 102),Z724,Z724⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5241,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2524 49),(R (R Z6670 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,(R Z7390 u16 16),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3395,Z7444,(R u65 Z24 65)⟩,⟨Z810,Z4713,Z810,Z810⟩,⟨(R Z1782 u102 102),(R (R Z5287 u38 38) u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2579 49),(R Z6770 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3682,Z7739,(R u84 Z187 84)⟩,⟨(R u88 Z1122 88),(R Z4867 u96 96),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2048,(R (R Z5631 u38 38) u102 102),Z2048,Z2048⟩,⟨Z2782,(R (R Z6958 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u88 Z382 88),Z3880,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1327,(R (R (R Z5013 u38 38) u96 96) u102 102),Z1327,Z1327⟩,⟨(R u107 Z2233 107),(R (R Z5817 u38 38) u102 102),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2971,(R Z7177 u16 16),Z2971,Z2971⟩⟩,⟨⟨(R u107 Z547 107),(R Z4431 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1507 93),(R (R Z5155 u78 78) u96 96),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R (R Z2381 u78 78) u102 102),Z6226,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R u109 Z3143 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3455,Z7479,(R u1 Z42 1)⟩,⟨Z883,(R Z4741 u96 96),Z883,Z883⟩,⟨Z1850,Z5308,Z1850,Z1850⟩,⟨(R Z2651 u20 20),(R (R Z6847 u64 64) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z244,Z3737,Z7784,Z244⟩,⟨Z1141,Z4896,Z1141,Z1141⟩,⟨Z2083,(R Z5754 u96 96),Z2083,Z2083⟩,⟨Z2816,Z7004,Z2816,Z2816⟩⟩,⟨⟨Z406,(R Z4052 u78 78),Z406,Z406⟩,⟨Z1349,(R (R Z5035 u38 38) u102 102),Z1349,Z1349⟩,⟨(R u43 Z2249 43),(R (R Z5833 u38 38) u102 102),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2992,Z7216,Z2992,Z2992⟩⟩,⟨⟨Z603,(R (R (R Z4558 u38 38) u96 96) u102 102),Z603,Z603⟩,⟨Z1536,(R (R (R Z5171 u38 38) u78 78) u102 102),Z1536,Z1536⟩,⟨Z2476,(R (R Z6446 u64 64) u128 128),Z2476,Z2476⟩,⟨Z3189,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3521,(R (R Z7596 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R (R Z988 u87 87) u91 91),(R Z4766 u78 78),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1882,(R (R Z5484 u38 38) u102 102),Z1882,Z1882⟩,⟨Z2675,(R (R Z6883 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3810,(R (R Z7831 u64 64) u128 128),(R (R Z298 u78 78) u102 102)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R Z4917 u78 78),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5771 u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,(R (R Z7035 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨Z472,(R (R (R Z4157 u38 38) u78 78) u102 102),Z472,Z472⟩,⟨(R u27 Z1382 27),(R Z5064 u78 78),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u45 Z2300 45),Z5864,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3033 107),Z7263,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4585 u96 96),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u23 Z1581 23),(R Z5189 u78 78),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2511 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3235 u64 64),(R (R (R Z7369 u16 16) u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3615,(R (R Z7629 u64 64) u128 128),(R Z166 u20 20)⟩,⟨(R Z1067 u29 29),(R Z4828 u96 96),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2020,(R Z5611 u96 96),Z2020,Z2020⟩,⟨(R u113 Z2726 113),(R Z6923 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3858,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1311,(R (R Z4958 u38 38) u102 102),Z1311,Z1311⟩,⟨Z2205,(R Z5787 u96 96),Z2205,Z2205⟩,⟨(R u113 Z2921 113),(R (R Z7136 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z505,(R Z4214 u96 96),Z505,Z505⟩,⟨(R u84 Z1453 84),(R Z5099 u78 78),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2323 109),Z6062,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3099 u128 128),(R Z7301 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4642 u38 38) u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5245,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z6710 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3327,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3412,(R (R Z7452 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R (R Z826 u78 78) u96 96),Z4717,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u43 Z1801 43),(R (R Z5291 u38 38) u102 102),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2603 113),(R Z6776 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3688,Z7757,(R u1 Z200 1)⟩,⟨Z1126,(R (R Z4876 u38 38) u102 102),Z1126,Z1126⟩,⟨Z2056,Z5642,Z2056,Z2056⟩,⟨(R Z2786 u102 102),Z6965,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u88 Z387 88),Z3884,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1336,(R Z5017 u96 96),Z1336,Z1336⟩,⟨(R u107 Z2237 107),(R (R Z5821 u38 38) u102 102),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2978,(R Z7183 u16 16),Z2978,Z2978⟩⟩,⟨⟨Z565,Z4452,Z565,Z565⟩,⟨(R u93 Z1514 93),(R Z5159 u78 78),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7325 u16 16),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,(R (R Z7488 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z908,Z4748,Z908,Z908⟩,⟨Z1859,Z5312,Z1859,Z1859⟩,⟨Z2659,Z6852,Z2659,Z2659⟩⟩,⟨⟨Z261,Z3760,(R (R Z7790 u64 64) u128 128),Z261⟩,⟨(R u23 Z1161 23),Z4901,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2093,(R Z5758 u96 96),Z2093,Z2093⟩,⟨Z2827,(R (R Z7008 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z434 65),Z4088,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,Z5047,Z1353,Z1353⟩,⟨(R u107 Z2269 107),(R (R Z5837 u38 38) u102 102),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2996,Z7242,Z2996,Z2996⟩⟩,⟨⟨Z610,(R Z4566 u96 96),Z610,Z610⟩,⟨(R Z1541 u29 29),(R Z5176 u78 78),(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R Z2484 u128 128),Z6510,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3202,(R Z7356 u16 16),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3559,Z7601,(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z4775,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1887,Z5490,Z1887,Z1887⟩,⟨(R u49 Z2688 49),Z6892,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u23 Z306 23),Z3823,(R (R Z7839 u64 64) u128 128),(R u23 Z306 23)⟩,⟨Z1254,Z4922,Z1254,Z1254⟩,⟨Z2175,(R Z5775 u96 96),Z2175,Z2175⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7053 u16 16),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z478,(R Z4166 u78 78),Z478,Z478⟩,⟨Z1413,(R Z5068 u78 78),Z1413,Z1413⟩,⟨(R u45 Z2308 45),Z5868,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3052,Z7281,Z3052,Z3052⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4592 u38 38) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u27 Z1591 27),(R (R Z5214 u38 38) u102 102),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2515 113),Z6594,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3252,(R Z7379 u16 16),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3619,Z7691,(R u84 Z175 84)⟩,⟨(R Z1091 u87 87),Z4834,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2025,(R Z5615 u96 96),Z2025,Z2025⟩,⟨Z2745,(R Z6928 u16 16),Z2745,Z2745⟩⟩,⟨⟨(R Z351 u87 87),Z3862,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1315,Z4963,Z1315,Z1315⟩,⟨(R u43 Z2214 43),(R (R Z5791 u38 38) u102 102),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2942,Z7149,Z2942,Z2942⟩⟩,⟨⟨Z509,(R (R Z4224 u38 38) u102 102),Z509,Z509⟩,⟨(R (R Z1462 u91 91) u96 96),(R (R (R Z5119 u38 38) u78 78) u102 102),(R (R Z1462 u91 91) u96 96),(R (R Z1462 u91 91) u96 96)⟩,⟨(R u109 Z2327 109),Z6086,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3103 u128 128),(R Z7305 u16 16),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z753,Z4654,Z753,Z753⟩,⟨Z1731,(R Z5270 u96 96),Z1731,Z1731⟩,⟨(R u49 Z2532 49),Z6724,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3351,Z7413,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3433,Z7457,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4722,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1827 107),Z5298,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2614 113),Z6788,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3710,(R (R Z7768 u64 64) u128 128),(R u65 Z225 65)⟩,⟨(R u88 Z1132 88),(R (R Z4880 u38 38) u102 102),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2066,Z5646,Z2066,Z2066⟩,⟨(R u23 Z2796 23),(R (R Z6970 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u88 Z393 88),(R Z3980 u78 78),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1341,(R (R Z5021 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u107 Z2241 107),(R (R Z5825 u38 38) u102 102),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2984,Z7189,Z2984,Z2984⟩⟩,⟨⟨(R Z588 u16 16),Z4461,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1518 93),(R Z5163 u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6326,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3167,(R Z7330 u16 16),Z3167,Z3167⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,Z7535,(R u65 Z66 65)⟩,⟨(R u84 Z924 84),(R Z4753 u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1869,Z5440,Z1869,Z1869⟩,⟨Z2665,(R (R Z6862 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R Z272 u38 38),Z3764,(R (R Z7796 u64 64) u128 128),(R Z272 u38 38)⟩,⟨(R u23 Z1165 23),(R Z4906 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R Z2097 u102 102),(R (R (R Z5763 u38 38) u96 96) u102 102),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R Z2836 u87 87),Z7022,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z455,Z4107,Z455,Z455⟩,⟨Z1358,Z5051,Z1358,Z1358⟩,⟨(R u107 Z2273 107),Z5849,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3002 43),Z7248,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z615,(R Z4573 u96 96),Z615,Z615⟩,⟨(R u93 Z1554 93),(R Z5181 u78 78),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u49 Z2492 49),(R (R Z6532 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3206 u128 128),(R Z7360 u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,Z7613,(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z4781,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u109 Z1930 109),Z5500,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2708 113),Z6902,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u23 Z317 23),Z3830,(R (R Z7847 u64 64) u128 128),(R u23 Z317 23)⟩,⟨(R Z1279 u29 29),(R (R Z4929 u38 38) u102 102),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2180,(R Z5779 u96 96),Z2180,Z2180⟩,⟨(R u88 Z2873 88),(R Z7064 u16 16),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z484,(R Z4171 u78 78),Z484,Z484⟩,⟨(R u27 Z1419 27),(R Z5072 u78 78),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 Z2312 45),Z5986,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3073 u64 64),(R (R Z7291 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4624 u38 38) u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1626,(R Z5237 u96 96),Z1626,Z1626⟩,⟨(R u113 Z2519 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3261 u128 128),(R Z7385 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3635,Z7703,(R u84 Z179 84)⟩,⟨Z1102,(R Z4859 u96 96),Z1102,Z1102⟩,⟨Z2032,Z5622,Z2032,Z2032⟩,⟨(R Z2760 u38 38),Z6936,(R Z2760 u38 38),(R Z2760 u38 38)⟩⟩,⟨⟨Z357,Z3868,Z357,Z357⟩,⟨Z1319,(R (R Z4983 u38 38) u102 102),Z1319,Z1319⟩,⟨(R u43 Z2224 43),(R (R Z5795 u38 38) u102 102),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2958,Z7160,Z2958,Z2958⟩⟩,⟨⟨(R u43 Z516 43),Z4236,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u93 Z1496 93),(R Z5126 u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2332 45),(R (R Z6100 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3111 45),(R Z7310 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z764,Z4692,Z764,Z764⟩,⟨Z1771,(R Z5274 u96 96),Z1771,Z1771⟩,⟨(R u113 Z2552 113),Z6739,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3359,Z7419,Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40139 ok40139)
